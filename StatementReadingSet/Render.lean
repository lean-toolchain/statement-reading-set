import StatementReadingSet.Util
import Lean
import StatementReadingSet.Types
/-! Human-facing renderers: terminal (ANSI), Markdown, single-file HTML. -/
namespace StatementReadingSet
open Lean

def fmtNat (n : Nat) : String :=
  let s := toString n
  let cs := s.toList.reverse
  let rec go : List Char → Nat → List Char
    | [], _ => []
    | c :: r, i => (if i > 0 && i % 3 == 0 then [',', c] else [c]) ++ go r (i + 1)
  String.ofList (go cs 0).reverse

def fmtPct (x : Float) : String :=
  let p := x * 100
  let s := toString ((p * 100).round / 100)
  -- trim trailing zeros like "0.120000" -> "0.12"
  let s := if s.contains '.' then Str.dropRightWhile (Str.dropRightWhile s (· == '0')) (· == '.') else s
  s ++ "%"

def sourceLabel (s : String) : String :=
  if s == "trusted:core" then "Lean core (unchanged)"
  else if s == "trusted:mathlib" then "Mathlib (unchanged)"
  else if s.startsWith "trusted:" then s!"{Str.drop s 8} (unchanged)"
  else if s.startsWith "user:" then s!"trusted source '{Str.drop s 5}'"
  else if s == "identical" then "structurally identical to trusted declarations"
  else s

def summaryLine (r : TheoremResult) : String :=
  let s := r.summary
  s!"Reading required: {fmtNat s.read_decls} custom declarations / {fmtNat s.read_lines} lines ({fmtPct s.ratio} of {fmtNat s.closure_lines} dependency lines)"

def foldedNames (f : Folded) : Array String :=
  match f.decls with
  | .arr xs => xs.map fun j => match j with
    | .str s => s
    | j => match j.getObjValAs? String "name", j.getObjValAs? String "identical_to" with
      | .ok a, .ok b => s!"{a} ≡ {b}"
      | _, _ => j.compress
  | _ => #[]

def itemHeader (i : ReadItem) : String :=
  let loc := match i.file, i.range with
    | some f, some r => s!"{f}:{r.start.line}"
    | _, _ => i.module
  s!"{i.name} ({i.kind}, {loc}, {i.lines} lines)"

/-! ### terminal -/
def ansi (code s : String) (color : Bool) : String := if color then s!"\x1b[{code}m{s}\x1b[0m" else s

def renderTerm (results : Array TheoremResult) (color : Bool) : String := Id.run do
  let mut out := ""
  for r in results do
    out := out ++ ansi "1" s!"■ {r.root}" color ++ "\n"
    out := out ++ ansi "1;36" (summaryLine r) color ++ "\n"
    for f in r.folded do
      if f.count > 0 then out := out ++ ansi "2" s!"  ▸ {sourceLabel f.source} {fmtNat f.count}" color ++ "\n"
    for w in r.warnings do out := out ++ ansi "33" s!"  ! {w.message}" color ++ "\n"
    out := out ++ "\n"
    let mut k := 0
    for i in r.read do
      k := k + 1
      out := out ++ ansi "1" s!"{k}. {itemHeader i}" color ++ "\n"
      for w in i.warnings do out := out ++ ansi "1;33" s!"   warning: {w.message}" color ++ "\n"
      for s in i.suggestions do
        out := out ++ ansi "32" s!"   suggestion: replace with {s.replace_with} to save {s.saves_lines} lines" color ++ "\n"
      if !i.used_by.isEmpty then out := out ++ ansi "2" s!"   used by: {", ".intercalate i.used_by.toList}" color ++ "\n"
      for l in i.source.splitOn "\n" do out := out ++ "   │ " ++ l ++ "\n"
      out := out ++ "\n"
  return out

/-! ### markdown -/
def renderMd (results : Array TheoremResult) : String := Id.run do
  let mut out := ""
  for r in results do
    out := out ++ s!"## `{r.root}`\n\n**{summaryLine r}**\n\n"
    for f in r.folded do
      if f.count == 0 then continue
      out := out ++ s!"<details><summary>▸ {sourceLabel f.source} {fmtNat f.count}</summary>\n\n"
      for n in foldedNames f do out := out ++ s!"- `{n}`\n"
      out := out ++ "\n</details>\n\n"
    for w in r.warnings do out := out ++ s!"> ⚠️ {w.message}\n\n"
    let mut k := 0
    for i in r.read do
      k := k + 1
      out := out ++ s!"### {k}. `{i.name}`\n\n{i.kind} · `{(i.file.getD i.module)}" ++
        (match i.range with | some rg => s!":{rg.start.line}" | none => "") ++ s!"` · {i.lines} lines"
      if !i.used_by.isEmpty then
        out := out ++ " · used by: " ++ ", ".intercalate (i.used_by.toList.map (s!"`{·}`"))
      out := out ++ "\n\n"
      for w in i.warnings do out := out ++ s!"> ⚠️ **Warning**: {w.message}\n\n"
      for s in i.suggestions do out := out ++ s!"> 💡 Replace with `{s.replace_with}` to read {s.saves_lines} fewer lines\n\n"
      out := out ++ s!"```lean\n{i.source}\n```\n\n"
  return out

/-! ### html -/
def htmlEscape (s : String) : String :=
  s.foldl (init := "") fun acc c => acc ++ match c with
    | '<' => "&lt;" | '>' => "&gt;" | '&' => "&amp;" | '"' => "&quot;" | c => c.toString

def anchor (n : String) : String := "d-" ++ (n.map fun c => if c.isAlphanum then c else '_')

def renderHtml (rs : ReadingSet) : String := Id.run do
  let mut body := ""
  for r in rs.results do
    let names : Std.HashSet String := Std.HashSet.ofArray (r.read.map (·.name))
    body := body ++ s!"<section><h2><code>{htmlEscape r.root}</code></h2>\n<p class=\"sum\">{htmlEscape (summaryLine r)}</p>\n"
    body := body ++ s!"<pre class=\"stmt\">{htmlEscape r.root_statement.type_pp}</pre>\n"
    for f in r.folded do
      if f.count == 0 then continue
      body := body ++ s!"<details class=\"fold\"><summary>▸ {htmlEscape (sourceLabel f.source)} {fmtNat f.count}</summary><ul>"
      for n in foldedNames f do body := body ++ s!"<li><code>{htmlEscape n}</code></li>"
      body := body ++ "</ul></details>\n"
    for w in r.warnings do body := body ++ s!"<p class=\"warn\">⚠ {htmlEscape w.message}</p>\n"
    body := body ++ "<ol class=\"items\">\n"
    for i in r.read do
      let id := anchor (r.root ++ "/" ++ i.name)
      body := body ++ s!"<li id=\"{id}\"><div class=\"hd\"><label><input type=\"checkbox\" data-k=\"{htmlEscape (r.root ++ "/" ++ i.name ++ "@" ++ i.struct_hash)}\"> read</label> <code class=\"nm\">{htmlEscape i.name}</code> <span class=\"meta\">{i.kind} · {htmlEscape (i.file.getD i.module)} · {i.lines} lines</span></div>"
      for w in i.warnings do body := body ++ s!"<p class=\"warn\">⚠ {htmlEscape w.message}</p>"
      for s in i.suggestions do body := body ++ s!"<p class=\"sugg\">💡 Replace with <code>{htmlEscape s.replace_with}</code> to read {s.saves_lines} fewer lines</p>"
      if let some d := i.docstring then body := body ++ s!"<p class=\"doc\">{htmlEscape d}</p>"
      body := body ++ s!"<pre>{htmlEscape i.source}</pre>"
      if !i.used_by.isEmpty then
        body := body ++ "<p class=\"meta\">used by: " ++ ", ".intercalate (i.used_by.toList.map fun u =>
          if names.contains u then s!"<a href=\"#{anchor (r.root ++ "/" ++ u)}\"><code>{htmlEscape u}</code></a>"
          else s!"<code>{htmlEscape u}</code>") ++ "</p>"
      body := body ++ "</li>\n"
    body := body ++ "</ol></section>\n"
  let data := (toJson rs).compress.replace "</" "<\\/"
  return s!"<!doctype html>
<html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">
<title>Statement Reading Set</title>
<style>
:root\{--bg:#fbfbf9;--fg:#1d1d1b;--mute:#6b6b66;--line:#e2e1dc;--code:#f2f1ec;--warn:#9a5b00;--ok:#2f6b3a;--acc:#2a5db0}
@media (prefers-color-scheme: dark)\{:root\{--bg:#161615;--fg:#e8e7e2;--mute:#9a9992;--line:#33332f;--code:#21211f;--warn:#e0a24a;--ok:#7cc48a;--acc:#8fb2ec}}
body\{background:var(--bg);color:var(--fg);font:15px/1.55 system-ui,sans-serif;max-width:920px;margin:0 auto;padding:24px 16px}
code,pre\{font-family:ui-monospace,Menlo,monospace;font-size:13px}
pre\{background:var(--code);border:1px solid var(--line);border-radius:6px;padding:10px 12px;overflow-x:auto}
.sum\{font-weight:600;font-size:17px}.meta\{color:var(--mute);font-size:13px}
.warn\{color:var(--warn);font-weight:600}.sugg\{color:var(--ok)}.doc\{color:var(--mute);font-style:italic}
.items>li\{border-top:1px solid var(--line);padding:12px 0}.items>li.done pre\{opacity:.45}
.fold\{margin:4px 0;color:var(--mute)}a\{color:var(--acc)}.nm\{font-weight:600}
</style></head><body>
<h1>Statement Reading Set</h1>
{body}
<script type=\"application/json\" id=\"srs-data\">{data}</script>
<script>
document.querySelectorAll('input[data-k]').forEach(function(cb)\{
  var k='srs:'+cb.dataset.k, li=cb.closest('li');
  try\{cb.checked=localStorage.getItem(k)==='1'}catch(e)\{}
  li.classList.toggle('done',cb.checked);
  cb.addEventListener('change',function()\{li.classList.toggle('done',cb.checked);try\{localStorage.setItem(k,cb.checked?'1':'0')}catch(e)\{}});
});
</script></body></html>
"

end StatementReadingSet
