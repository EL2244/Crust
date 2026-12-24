import Proof.SymbolTwin
import NistP.Kernel.For.Paths
namespace Symbol.Twin.Two384
open NistP.Edge.Sym NistP.Kernel Isa.Kernel
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def env : Env := value% (pathEnv text [] parts (two "p384_is_square2" 6) [])
noncomputable def env' : Env := value% (pathEnv frame [] parts (two "p384_is_square2" 6) [])
theorem env_eq : pathEnv text [] parts (two "p384_is_square2" 6) [] = env := by kernel_eval
path_runs x env (two "p384_is_square2" 6) [[]]

theorem agrees : Agrees text parts (two "p384_is_square2" 6)
    (fun x => do pure [← isSquare P384 (x.take 6), ← isSquare P384 (x.drop 6)]) :=
  let ⟨n, h⟩ := x.runs_0
  ⟨n, x.ins, x.outs_0, x.s_0, pathEnv_along env_eq [] ▸ h, by kernel_eval⟩

theorem env_eq' : pathEnv frame [] parts (two "p384_is_square2" 6) [] = env' := by kernel_eval
path_runs y env' (two "p384_is_square2" 6) [[]]

theorem agrees' : Agrees frame parts (two "p384_is_square2" 6)
    (fun x => do pure [← isSquare P384 (x.take 6), ← isSquare P384 (x.drop 6)]) :=
  let ⟨n, h⟩ := y.runs_0
  ⟨n, y.ins, y.outs_0, y.s_0, pathEnv_along env_eq' [] ▸ h, by kernel_eval⟩

end Symbol.Twin.Two384
