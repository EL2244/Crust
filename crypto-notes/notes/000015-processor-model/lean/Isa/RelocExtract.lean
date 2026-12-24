import Isa.RelocSound
import Isa.Sym.Extract
import Isa.RelocFind
/-!
# Certificates of imported contracts

After `sym_extract N prog "file"`, the command `sym_link N prog small [A := c, ..]`, for segments `A` that the job
file imports and their contracts `c` in the program `small`, defines `N.A.link`:
`Loaded env prog → Extern small c k F N.A.id → Use.Valid env prog F N.A.use`.
-/
namespace Isa
open Core X86 Sym Lean Elab Command Meta

deriving instance ToExpr for Reloc

unsafe def evalProgramImpl (n : Name) : CoreM Program := evalConstCheck Program ``Program n
@[implemented_by evalProgramImpl] opaque evalProgram (n : Name) : CoreM Program

syntax (name := symLink) "sym_link " ident ppSpace ident ppSpace ident " [" (ident " := " ident),* "]" : command

@[command_elab symLink] def elabSymLink : CommandElab := fun stx => do
  let base := (← getCurrNamespace) ++ stx[1].getId
  let (prog, small) : Ident × Ident := (⟨stx[2]⟩, ⟨stx[3]⟩)
  let smallName ← liftCoreM (realizeGlobalConstNoOverload small)
  let rel := base ++ `reloc ++ smallName
  let (relI, okI) : Ident × Ident := (mkIdent (`_root_ ++ rel), mkIdent (`_root_ ++ rel ++ `ok))
  if !(← getEnv).contains rel then
    liftCoreM do
      let L ← ofExcept (findReloc (← evalProgram smallName) (← evalProgram (← realizeGlobalConstNoOverload prog)))
      addDef rel (mkConst ``Reloc) (toExpr L)
    elabCommand (← `(command| theorem $okI:ident : Reloc.ok $relI $small $prog = true := by cert_decide))
  for a in stx[5].getSepArgs do
    let id (s : String) : Ident := mkIdent (`_root_ ++ base ++ a[0].getId ++ Name.mkSimple s)
    let c : Ident := ⟨a[2]⟩
    let (th, use, fid) := (id "link", id "use", id "id")
    elabCommand (← `(command| theorem $th:ident {env : Env} {F : Calls} (hl : Loaded env $prog)
      (h : Extern $small $c (Use.nArg $use) F $fid) : Use.Valid env $prog F $use :=
      Extern.use hl $okI (by cert_decide) h))

end Isa
