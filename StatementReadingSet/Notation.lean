import Lean
import StatementReadingSet.Types
import StatementReadingSet.Source
import StatementReadingSet.Trust
/-!
Custom notation used in the root's signature. The root's module is re-run with
`Lean.Elab.Frontend` (on top of the analysis environment); the command containing the root declaration is located and every syntax node
kind inside its signature that is declared (as a parser constant) in a non-trusted module is
reported as a `notation` item.
-/
namespace StatementReadingSet
open Lean Elab

partial def syntaxKinds (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  match stx with
  | .node _ k args => args.foldl (fun a s => syntaxKinds s a) (acc.push k)
  | _ => acc

partial def findSig? (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``Parser.Command.declSig || stx.getKind == ``Parser.Command.optDeclSig then some stx
  else stx.getArgs.findSome? findSig?

/-- Returns (notation parser constants, warning?) for the root declaration. -/
def notationKinds (env : Environment) (src : SourceCtx) (trust : TrustCtx) (root : Name) :
    IO (Array Name × Option Warning) := do
  let fail := fun (why : String) => pure (#[], some { code := "notation-unresolved", message := why : Warning })
  let some mod := moduleOf? env root | fail "cannot find the root module"
  let some path ← src.fileOf? mod | fail s!"cannot find the source file of {mod}"
  let some range ← declRange? env root | fail "cannot find the declaration range of the root"
  try
    let input ← IO.FS.readFile path
    let inputCtx := Parser.mkInputContext input path.toString
    -- The analysis environment already contains every target module (and therefore all
    -- notation/macros); only the syntax of the root command is needed, so we re-run the
    -- commands on top of it (redeclaration errors are irrelevant here).
    let (_, parserState, messages) ← Parser.parseHeader inputCtx
    let cmdState := Command.mkState env messages {}
    let s ← IO.processCommands inputCtx parserState cmdState
    let fm := inputCtx.fileMap
    let target := fm.ofPosition range.pos
    let cmds := s.commands
    let some cmd := cmds.find? fun c =>
        match c.getPos?, c.getTailPos? with
        | some a, some b => a ≤ target && target < b
        | _, _ => false
      | fail s!"cannot locate the root declaration command ({cmds.size} commands)"
    let some sig := findSig? cmd | fail "cannot find the signature syntax"
    let kinds := (syntaxKinds sig).foldl (init := (#[] : Array Name)) fun a k => if a.contains k then a else a.push k
    let custom := kinds.filter fun k => env.contains k && (trust.label? env k).isNone
    return (custom.qsort fun a b => a.toString < b.toString, none)
  catch e => fail s!"re-elaboration failed: {e}"

end StatementReadingSet
