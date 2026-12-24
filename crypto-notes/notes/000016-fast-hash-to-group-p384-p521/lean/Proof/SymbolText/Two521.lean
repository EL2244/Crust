import Proof.SymbolTwin
import NistP.Kernel.For.Paths
namespace Symbol.Twin.Two521
open NistP.Edge.Sym NistP.Kernel Isa.Kernel
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def env : Env := value% (pathEnv text [] parts (two "p521_is_square2" 9) [])
noncomputable def env' : Env := value% (pathEnv frame [] parts (two "p521_is_square2" 9) [])
theorem env_eq : pathEnv text [] parts (two "p521_is_square2" 9) [] = env := by kernel_eval
path_runs x env (two "p521_is_square2" 9) [[]]

theorem agrees : Agrees text parts (two "p521_is_square2" 9)
    (fun x => do pure [← isSquare P521 (x.take 9), ← isSquare P521 (x.drop 9)]) :=
  let ⟨n, h⟩ := x.runs_0
  ⟨n, x.ins, x.outs_0, x.s_0, pathEnv_along env_eq [] ▸ h, by kernel_eval⟩

theorem env_eq' : pathEnv frame [] parts (two "p521_is_square2" 9) [] = env' := by kernel_eval
path_runs y env' (two "p521_is_square2" 9) [[]]

theorem agrees' : Agrees frame parts (two "p521_is_square2" 9)
    (fun x => do pure [← isSquare P521 (x.take 9), ← isSquare P521 (x.drop 9)]) :=
  let ⟨n, h⟩ := y.runs_0
  ⟨n, y.ins, y.outs_0, y.s_0, pathEnv_along env_eq' [] ▸ h, by kernel_eval⟩

end Symbol.Twin.Two521
