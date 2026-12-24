import Lean
import Isa.Text
import Isa.Source
/-!
# Including assembler files

`x86_program name "a.S" "b.S"` reads the files (paths relative to this source file) while Lean
elaborates and defines `name : Program` as a literal term, in pieces of 256 instructions; a final `seen_by o` names another observer than the standard one.
`x86_text name "a.S" "b.S"` defines `name` as `Program.ofText` of the texts instead, which is
cheaper to compile; it fails if the text is refused.
-/
namespace Isa.Core
open X86
deriving instance Lean.ToExpr for A64.Shift
deriving instance Lean.ToExpr for A64.Extend
deriving instance Lean.ToExpr for A64.Src
deriving instance Lean.ToExpr for A64.Cond
deriving instance Lean.ToExpr for A64.Addr
deriving instance Lean.ToExpr for A64.Logic
deriving instance Lean.ToExpr for A64.Bfm
deriving instance Lean.ToExpr for A64.CselOp
deriving instance Lean.ToExpr for A64.Unary
deriving instance Lean.ToExpr for A64.MovW
deriving instance Lean.ToExpr for A64.SysReg
deriving instance Lean.ToExpr for A64.Barrier
deriving instance Lean.ToExpr for A64.Arr
deriving instance Lean.ToExpr for A64.V3
deriving instance Lean.ToExpr for A64.VLong
deriving instance Lean.ToExpr for A64.VShift
deriving instance Lean.ToExpr for A64.VUnary
deriving instance Lean.ToExpr for A64.VAcross
deriving instance Lean.ToExpr for A64.Sha3
deriving instance Lean.ToExpr for A64.Sha512
deriving instance Lean.ToExpr for A64.Z3
deriving instance Lean.ToExpr for A64.ZP
deriving instance Lean.ToExpr for A64.ZShift
deriving instance Lean.ToExpr for A64.ZLoad
deriving instance Lean.ToExpr for A64.PLogic
deriving instance Lean.ToExpr for A64.Ins
deriving instance Lean.ToExpr for Sym
deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for Src
deriving instance Lean.ToExpr for E
deriving instance Lean.ToExpr for Access
deriving instance Lean.ToExpr for Next
deriving instance Lean.ToExpr for Micro
deriving instance Lean.ToExpr for MemOp
deriving instance Lean.ToExpr for Operand
deriving instance Lean.ToExpr for CC
deriving instance Lean.ToExpr for SMn
deriving instance Lean.ToExpr for VMn
deriving instance Lean.ToExpr for Mn
deriving instance Lean.ToExpr for LeakRule
instance : Lean.ToExpr Observer :=
  { (inferInstance : Lean.ToExpr (List LeakRule)) with
    toExpr o := if o = .standard then Lean.mkConst ``Observer.standard else Lean.toExpr (α := List LeakRule) o }
deriving instance Lean.ToExpr for Instr

open Lean Elab Command

def chunks {α : Type} (n : Nat) (l : List α) : List (List α) :=
  (List.range ((l.length + n - 1) / n)).map fun k => (l.drop (k * n)).take n

def addDef (name : Name) (type value : Expr) : CoreM Unit := do
  let d := Declaration.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addAndCompile d

/-- Define a long list as the concatenation of short ones. -/
def addList {α : Type} [ToExpr α] (name : Name) (l : List α) : CoreM Expr := do
  let ty := toTypeExpr α
  let lty := mkApp (mkConst ``List [0]) ty
  let mut parts : List Expr := []
  let mut k := 0
  for c in chunks 256 l do
    let n := name ++ Name.mkSimple s!"part{k}"
    addDef n lty (toExpr c)
    parts := mkConst n :: parts
    k := k + 1
  let v := parts.foldl (fun acc p => mkApp3 (mkConst ``List.append [0]) ty p acc) (mkApp (mkConst ``List.nil [0]) ty)
  addDef name lty v
  pure (mkConst name)

def readRelative (files : Array StrLit) : CommandElabM (List String) :=
  files.toList.mapM fun f => readSource f.getString

def addProgram (name : Name) (p : Program) : CoreM Unit :=
    withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let code ← addList (name ++ `code) p.code
  let mut ds : List Expr := []
  let mut j := 0
  for d in p.data do
    let ws ← if d.words.length ≤ 256 then pure (toExpr d.words) else addList (name ++ Name.mkSimple s!"words{j}") d.words
    ds := mkApp3 (mkConst ``Data.mk) (toExpr d.align) (toExpr d.size) ws :: ds
    j := j + 1
  let dty := mkConst ``Data
  let data := ds.foldl (fun acc d => mkApp3 (mkConst ``List.cons [0]) dty d acc) (mkApp (mkConst ``List.nil [0]) dty)
  let labels ← addList (name ++ `labels) p.labels
  addDef name (mkConst ``Program) (mkApp3 (mkConst ``Program.mk) code data labels)

/-- The program as the named observer sees it. -/
def Program.watched (o : Option Ident) (p : Program) : CommandElabM Program := do
  let some o := o | return p
  return p.seenBy (← liftCoreM do unsafe evalConst Observer (← realizeGlobalConstNoOverloadWithInfo o))

syntax seenBy := " seen_by " ident

elab "x86_program " n:ident files:str+ o:(seenBy)? : command => do
  let texts ← readRelative files
  match parseFiles (texts.map (true, ·)) with
  | .error e => throwError e
  | .ok r => do let p ← Program.watched (o.map (⟨·.raw[1]⟩)) r.prog; liftCoreM <| addProgram ((← getCurrNamespace) ++ n.getId) p

elab "x86_text " n:ident files:str+ : command => do
  let texts ← readRelative files
  match parseFiles (texts.map (true, ·)) with
  | .error e => throwError e
  | .ok _ =>
    liftCoreM <| addDef ((← getCurrNamespace) ++ n.getId) (mkConst ``Program)
      (mkApp (mkConst ``Program.ofText) (toExpr texts))

/-- The same for AArch64 files (each includes fastp_asm_a64.h); x86_program and x86_text refuse them. -/
elab "a64_program " n:ident files:str+ o:(seenBy)? : command => do
  let texts ← readRelative files
  match parseFiles (texts.map (true, ·)) (a64 := true) with
  | .error e => throwError e
  | .ok r => do let p ← Program.watched (o.map (⟨·.raw[1]⟩)) r.prog; liftCoreM <| addProgram ((← getCurrNamespace) ++ n.getId) p

elab "a64_text " n:ident files:str+ : command => do
  let texts ← readRelative files
  match parseFiles (texts.map (true, ·)) (a64 := true) with
  | .error e => throwError e
  | .ok _ =>
    liftCoreM <| addDef ((← getCurrNamespace) ++ n.getId) (mkConst ``Program)
      (mkApp (mkConst ``Program.ofA64Text) (toExpr texts))

/-- For experiments on other files: either syntax, unknown symbols allowed. -/
elab "x86_explore " n:ident files:str+ : command => do
  let texts ← readRelative files
  match parseFiles (texts.map fun t => (looksAtt t, t)) true with
  | .error e => throwError e
  | .ok r => liftCoreM <| addProgram ((← getCurrNamespace) ++ n.getId) r.prog

end Isa.Core
