import Proof.SymbolTwin
import NistP.Kernel.For.Paths
namespace Symbol.Twin.One384
open NistP.Edge.Sym NistP.Kernel Isa.Kernel
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def env : Env := value% (pathEnv text [] parts (one "p384_is_square" 6) [])
noncomputable def env' : Env := value% (pathEnv frame [] parts (one "p384_is_square" 6) [])
theorem env_eq : pathEnv text [] parts (one "p384_is_square" 6) [] = env := by kernel_eval
path_runs x env (one "p384_is_square" 6) [[]]

theorem agrees : Agrees text parts (one "p384_is_square" 6) (fun x => do pure [← isSquare P384 x]) :=
  let ⟨n, h⟩ := x.runs_0
  ⟨n, x.ins, x.outs_0, x.s_0, pathEnv_along env_eq [] ▸ h, by kernel_eval⟩

theorem env_eq' : pathEnv frame [] parts (one "p384_is_square" 6) [] = env' := by kernel_eval
path_runs y env' (one "p384_is_square" 6) [[]]

theorem agrees' : Agrees frame parts (one "p384_is_square" 6) (fun x => do pure [← isSquare P384 x]) :=
  let ⟨n, h⟩ := y.runs_0
  ⟨n, y.ins, y.outs_0, y.s_0, pathEnv_along env_eq' [] ▸ h, by kernel_eval⟩

end Symbol.Twin.One384
