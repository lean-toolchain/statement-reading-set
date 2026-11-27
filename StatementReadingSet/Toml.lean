import StatementReadingSet.Util
/-!
Minimal TOML subset reader for `srs.toml`: `[table]`, `[[array.of.tables]]`, `key = value` with
string (basic/literal), integer, boolean, and (possibly multi-line) arrays of those. Comments with `#`.
-/
namespace StatementReadingSet.Toml

inductive Val where
  | str (s : String) | int (i : Int) | bool (b : Bool) | arr (xs : Array Val)
  deriving Inhabited, Repr

/-- Flat representation: `(tablePath, entries)`. Array-of-table elements appear once per element. -/
structure Table where
  path : String
  isArrayElem : Bool
  entries : Array (String × Val)
  deriving Inhabited

def Table.get? (t : Table) (k : String) : Option Val := (t.entries.find? (·.1 == k)).map (·.2)

private def stripComment (line : String) : String := Id.run do
  let mut out := ""
  let mut inStr : Option Char := none
  for c in line.toList do
    match inStr with
    | some q => out := out.push c; if c == q then inStr := none
    | none =>
      if c == '#' then return out
      if c == '"' || c == '\'' then inStr := some c
      out := out.push c
  return out

private partial def parseVal (cs : List Char) : Except String (Val × List Char) := do
  let cs := cs.dropWhile (fun c => c.isWhitespace || c == '\n')
  match cs with
  | '"' :: rest =>
    let rec go (acc : String) : List Char → Except String (Val × List Char)
      | '\\' :: 'n' :: r => go (acc.push '\n') r
      | '\\' :: c :: r => go (acc.push c) r
      | '"' :: r => .ok (.str acc, r)
      | c :: r => go (acc.push c) r
      | [] => .error "unterminated string"
    go "" rest
  | '\'' :: rest =>
    let s := rest.takeWhile (· != '\'')
    pure (.str (String.ofList s), (rest.dropWhile (· != '\'')).drop 1)
  | '[' :: rest =>
    let mut r := rest
    let mut xs : Array Val := #[]
    repeat
      r := r.dropWhile (fun c => c.isWhitespace || c == ',')
      match r with
      | ']' :: r' => return (.arr xs, r')
      | [] => throw "unterminated array"
      | _ =>
        let (v, r') ← parseVal r
        xs := xs.push v; r := r'
    throw "unreachable"
  | _ =>
    let tok := cs.takeWhile (fun c => !(c.isWhitespace || c == ',' || c == ']'))
    let rest := cs.drop tok.length
    let s := String.ofList tok
    if s == "true" then pure (.bool true, rest)
    else if s == "false" then pure (.bool false, rest)
    else match s.replace "_" "" |>.toInt? with
      | some i => pure (.int i, rest)
      | none => throw s!"cannot parse value '{s}'"

def parse (src : String) : Except String (Array Table) := do
  -- join lines (comments stripped) then scan statements; arrays may span lines
  let lines := (src.splitOn "\n").map stripComment
  let text := "\n".intercalate lines
  let mut cs := text.toList
  let mut tables : Array Table := #[{ path := "", isArrayElem := false, entries := #[] }]
  repeat
    cs := cs.dropWhile Char.isWhitespace
    match cs with
    | [] => return tables
    | '[' :: '[' :: rest =>
      let name := String.ofList (rest.takeWhile (· != ']')) |> Str.trim
      cs := (rest.dropWhile (· != ']')).drop 2
      tables := tables.push { path := name, isArrayElem := true, entries := #[] }
    | '[' :: rest =>
      let name := String.ofList (rest.takeWhile (· != ']')) |> Str.trim
      cs := (rest.dropWhile (· != ']')).drop 1
      tables := tables.push { path := name, isArrayElem := false, entries := #[] }
    | _ =>
      let keyCs := cs.takeWhile (· != '=')
      if keyCs.length == cs.length then throw s!"expected key = value near '{String.ofList (cs.take 20)}'"
      let key := Str.trim (String.ofList keyCs)
      let key := if key.startsWith "\"" then Str.dropRight (Str.drop key 1) 1 else key
      let (v, rest) ← parseVal (cs.drop (keyCs.length + 1))
      cs := rest
      let last := tables.back!
      tables := tables.pop.push { last with entries := last.entries.push (key, v) }
  return tables

end StatementReadingSet.Toml
