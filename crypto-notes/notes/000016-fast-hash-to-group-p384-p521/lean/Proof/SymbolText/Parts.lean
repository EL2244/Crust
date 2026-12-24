import Proof.SymbolTwin
import NistP.Kernel.For.Paths
namespace Symbol.Twin
open NistP.Edge NistP.Edge.Sym NistP.Kernel Isa.Kernel
set_option maxRecDepth 100000
set_option Elab.async false

theorem agree_step : agree text [] once (block · stepE) = true := by kernel_eval

def small (P : Program) : Bool :=
  agree P [] uFold (block · [E.v 0 ^^^ E.v 1]) && agree P [] uBegin (block · beginE) && agree P [] uEnd (block · endE)
def exact (P : Program) : Bool := (List.range' 2 8).all fun n => agree P [uFold] (uExact n) (updateAll false 4)
def modulo (P : Program) : Bool := [7, 9].all fun n => agree P [uFold] (uModulo n) (updateAll true 18)

theorem agree_text : small text = true ∧ exact text = true ∧ modulo text = true :=
  ⟨by kernel_eval, by kernel_eval, by kernel_eval⟩
theorem agree_frame : small frame = true ∧ exact frame = true ∧ modulo frame = true :=
  ⟨by kernel_eval, by kernel_eval, by kernel_eval⟩

end Symbol.Twin
