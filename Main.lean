import StatementReadingSet.Util
import StatementReadingSet
open Lean StatementReadingSet

structure Args where
  cmd : String := ""
  pos : Array String := #[]
  flags : Std.HashMap String String := {}
  switches : Std.HashSet String := {}

def boolFlags : List String := ["--no-notation", "--rebuild", "--no-color"]

def parseArgs : List String → Args → Args
  | [], a => a
  | f :: rest, a =>
    if boolFlags.contains f then parseArgs rest { a with switches := a.switches.insert f }
    else if f.startsWith "--" then
      match rest with
      | v :: rest' => parseArgs rest' { a with flags := a.flags.insert f v }
      | [] => { a with switches := a.switches.insert f }
    else if a.cmd.isEmpty then parseArgs rest { a with cmd := f }
    else parseArgs rest { a with pos := a.pos.push f }

def usage : String := "usage:
  srs read <Decl.Name>... [--config srs.toml] [--format term|md|html|json] [--out PATH]
                          [--no-notation] [--max-items N]
  srs diff <base.json> <head.json> [--format md|json] [--fail-over-lines N] [--fail-over-defs N]
  srs index-trusted [--rebuild]"

partial def oleansUnder (dir : System.FilePath) (pfx : List String := []) : IO (Array Name) := do
  if !(← dir.isDir) then return #[]
  let mut out := #[]
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if ← e.path.isDir then out := out ++ (← oleansUnder e.path (pfx ++ [e.fileName]))
    else if e.fileName.endsWith ".olean" then
      out := out.push ((pfx ++ [Str.dropRight e.fileName 6]).foldl Name.str .anonymous)
  return out

structure Loaded where
  env : Environment
  cfg : Config
  cfgSha : String
  repo : System.FilePath
  workspace : System.FilePath
  trust : TrustCtx
  src : SourceCtx

def load (a : Args) : IO Loaded := do
  let cwd ← IO.currentDir
  let repo : System.FilePath := (a.flags.get? "--repo").getD cwd.toString
  let ws : System.FilePath := (a.flags.get? "--workspace").getD cwd.toString
  let cfgPath : System.FilePath := (a.flags.get? "--config").map (System.FilePath.mk) |>.getD (repo / "srs.toml")
  let cfgPath := if cfgPath.isAbsolute then cfgPath else repo / cfgPath
  let (cfg, cfgSrc) ← if ← cfgPath.pathExists then do
      let s ← IO.FS.readFile cfgPath
      match Config.parse s with
      | .ok c => pure (c, s)
      | .error e => IO.eprintln s!"srs: bad config {cfgPath}: {e}"; IO.Process.exit 2
    else pure ({}, "")
  let mods ← match a.flags.get? "--import" with
    | some ms => pure ((ms.splitOn ",").filter (!·.isEmpty) |>.map String.toName |>.toArray)
    | none => oleansUnder (repo / ".lake" / "build" / "lib" / "lean")
  if mods.isEmpty then
    IO.eprintln s!"srs: no built modules found under {repo}/.lake/build/lib/lean (build the target first or pass --import)"
    IO.Process.exit 4
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let packagesDir := ws / ".lake" / "packages"
  let trust ← TrustCtx.build cfg packagesDir repo
  let src ← SourceCtx.build repo packagesDir
  return { env, cfg, cfgSha := Sha256.hex cfgSrc, repo, workspace := ws, trust, src }

def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<srs>", fileMap := default, maxHeartbeats := 0, options := {} }
  let (r, _) ← (x.run' {} {}).toIO ctx { env }
  return r

def manifestCommit (ws : System.FilePath) (pkg : String) : IO (Option String) := do
  let p := ws / "lake-manifest.json"
  if !(← p.pathExists) then return none
  let some j := (Json.parse (← IO.FS.readFile p)).toOption | return none
  let some pkgs := (j.getObjValD "packages").getArr?.toOption | return none
  for e in pkgs do
    if (e.getObjValAs? String "name").toOption.map (·.toLower) == some pkg.toLower then
      return (e.getObjValAs? String "rev").toOption
  return none

def indexKey (l : Loaded) : IO String := do
  let mp := l.workspace / "lake-manifest.json"
  let manifest ← if ← mp.pathExists then IO.FS.readFile mp else pure ""
  let mods := l.env.header.moduleNames.map toString |>.qsort (· < ·)
  let trustSpec := s!"{l.cfg.trustPackages}|{l.cfg.trustModules}|{l.cfg.sources.filter (·.enabled) |>.map (·.package)}|{mods}"
  return s!"{Lean.versionString}-{Str.take (Sha256.hex (manifest ++ trustSpec ++ hashVersion)) 16}"

def loadIndex (l : Loaded) (rebuild : Bool) : IO TrustedIndex := do
  let isT := fun n => (l.trust.label? l.env n).isSome
  -- user `names_file` entries are small: hash them on every run instead of caching
  let ix ← loadOrBuildIndex l.env (fun n => (l.trust.label? l.env n).any TrustCtx.isTrustedLabel ||
    ((l.trust.label? l.env n).isSome && l.trust.moduleRoots.any fun (r, lb) =>
      lb.startsWith "user:" && (moduleOf? l.env n).any r.isPrefixOf)) (← indexKey l) rebuild
  let extra := l.trust.userNames.toArray.map (·.1) |>.filter fun n =>
    l.env.contains n && indexableKind (declKind l.env n)
  return (extra.qsort Name.lt).foldl (init := ix) fun ix n => ix.insert n (trustedHash l.env isT n)

def levenshtein (a b : String) : Nat := Id.run do
  let a := a.toList.toArray; let b := b.toList.toArray
  let mut prev := Array.range (b.size + 1)
  for i in [1:a.size + 1] do
    let mut cur := #[i]
    for j in [1:b.size + 1] do
      let cost := if a[i-1]! == b[j-1]! then 0 else 1
      cur := cur.push (min (min (prev[j]! + 1) (cur[j-1]! + 1)) (prev[j-1]! + cost))
    prev := cur
  return prev[b.size]!

/-- Up to five suggestions: names that end with the input (a missing namespace) come first,
shortest first; then the closest names by edit distance. -/
def similarNames (env : Environment) (n : String) : Array String := Id.run do
  let suffix := "." ++ n
  let mut bySuffix : Array String := #[]
  let mut byDist : Array (Nat × String) := #[]
  for (c, _) in env.constants.toList do
    if isAuxName env c then continue
    let s := c.toString
    if s.endsWith suffix then bySuffix := bySuffix.push s
    else if (s.length : Int) - n.length ≤ 4 && (n.length : Int) - s.length ≤ 4 then
      byDist := byDist.push (levenshtein s n, s)
  let sfx := bySuffix.qsort fun a b => a.length < b.length || (a.length == b.length && a < b)
  let dst := (byDist.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)).map (·.2)
  return (sfx ++ dst).extract 0 5

def gitCommit (repo : System.FilePath) : IO String := do
  let o ← IO.Process.output { cmd := "git", args := #["-C", repo.toString, "rev-parse", "HEAD"] }
  return if o.exitCode == 0 then Str.trim o.stdout else "unknown"

def writeOut (a : Args) (s : String) : IO Unit := do
  match a.flags.get? "--out" with
  | some p => IO.FS.writeFile p s
  | none => IO.print s

def cmdRead (a : Args) : IO UInt32 := do
  if a.pos.isEmpty then IO.eprintln usage; return 2
  let l ← load a
  let names := a.pos.map String.toName
  -- check every name before the expensive steps, and report all unknown names at once
  let unknown := (a.pos.zip names).filter fun (_, n) => n.isAnonymous || !l.env.contains n
  if !unknown.isEmpty then
    for (raw, _) in unknown do
      IO.eprintln s!"srs: unknown declaration '{raw}'. Did you mean:"
      for s in similarNames l.env raw do IO.eprintln s!"  {s}"
    return 2
  let index ← loadIndex l (a.switches.contains "--rebuild")
  let maxItems := (a.flags.get? "--max-items").bind String.toNat?
  let ctx : Ctx := { trust := l.trust, index, src := l.src, maxItems, clashIndex := ← IO.mkRef none }
  let mut results := #[]
  for n in names do
    let mut r ← runMeta l.env (analyze ctx n)
    if !a.switches.contains "--no-notation" then
      let (kinds, w?) ← notationKinds l.env l.src l.trust n
      if let some w := w? then r := { r with warnings := r.warnings.push w }
      for k in kinds do
        let s ← declSource l.src l.env k
        let modName := ((moduleOf? l.env k).map toString).getD ""
        let srcText := s.text.getD s!"notation {k}"
        let doc ← findDocString? l.env k
        let item : ReadItem := {
          name := k.toString, kind := "notation", module := modName,
          file := s.file, range := s.range, lines := s.lines, source := srcText,
          docstring := doc, used_by := #[n.toString], struct_hash := "" }
        let sm := r.summary
        let rl := sm.read_lines + s.lines
        let cl := sm.closure_lines + s.lines
        let ratio := if cl == 0 then 0 else round5 (rl.toFloat / cl.toFloat)
        let sm' : Summary := {
          read_decls := sm.read_decls + 1, read_lines := rl,
          closure_decls := sm.closure_decls + 1, closure_lines := cl, ratio }
        r := { r with read := r.read.push item, summary := sm' }
    results := results.push r
  let rs : ReadingSet := {
    inputs := { repo := l.repo.toString, commit := (a.flags.get? "--commit").getD (← gitCommit l.repo),
                toolchain := Lean.versionString, mathlib_commit := ← manifestCommit l.workspace "mathlib",
                config_sha256 := l.cfgSha }
    results }
  let fmt := (a.flags.get? "--format").getD "term"
  match fmt with
  | "json" => writeOut a ((toJson rs).pretty ++ "\n")
  | "md" => writeOut a (renderMd results)
  | "html" => writeOut a (renderHtml rs)
  | "term" => writeOut a (renderTerm results (!a.switches.contains "--no-color" && !a.flags.contains "--out"))
  | f => IO.eprintln s!"srs: unknown format {f}"; return 2
  return 0

def readSet (p : String) : IO ReadingSet := do
  match Json.parse (← IO.FS.readFile p) >>= fromJson? with
  | .ok r => return r
  | .error e => throw (IO.userError s!"cannot read {p}: {e}")

def cmdDiff (a : Args) : IO UInt32 := do
  let #[b, h] := a.pos | IO.eprintln usage; return 2
  let d := diffResults (← readSet b) (← readSet h)
  match (a.flags.get? "--format").getD "md" with
  | "json" => writeOut a ((toJson d).pretty ++ "\n")
  | _ => writeOut a (renderDiffMd d)
  let lim := fun (f : String) => (a.flags.get? f).bind String.toNat?
  let over := d.theorems.any fun t =>
    (lim "--fail-over-lines" |>.any fun n => t.delta.read_lines > n) ||
    (lim "--fail-over-defs" |>.any fun n => t.delta.read_decls > n)
  return if over then 1 else 0

def cmdIndex (a : Args) : IO UInt32 := do
  let l ← load a
  let ix ← loadIndex l (a.switches.contains "--rebuild")
  IO.println s!"srs: trusted index has {ix.byName.size} declarations"
  return 0

unsafe def main (argv : List String) : IO UInt32 := do
  enableInitializersExecution
  let a := parseArgs argv {}
  try
    match a.cmd with
    | "read" => cmdRead a
    | "diff" => cmdDiff a
    | "index-trusted" => cmdIndex a
    | _ => IO.eprintln usage; return 2
  catch e =>
    IO.eprintln s!"srs: {e}"; return 2
