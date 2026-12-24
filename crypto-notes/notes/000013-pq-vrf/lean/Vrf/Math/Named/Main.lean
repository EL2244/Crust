import Vrf.Math.Named.Proof
import Vrf.Math.Named.Witness
/-! # LWE with many secrets: the theorems -/
namespace Vrf.Named
open Classical Common

theorem claim : Single := single_holds
theorem small : Small := by
  have pr (p : Prog Empty (fun _ => Unit) Prop) : Env.closed.Pr p = (mean (fixed (fun _ => ()) p) ind).toReal := by
    rw [Env.Pr, Env.closed, Env.law_fixed, mean_ind_true]
  have c (n n' a) : Law.Calls Sum.isRight (both n n' a) 2 := ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have two : lwe .closed (pure ()) (fun _ _ : Unit => true) (pure ()) (both false true) = 3 / 4 := by
    simp [lwe, pr, both, aside, keeps, Prog.serve, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind, call, sample, fixed, mean_unif, ind]
    norm_num
  refine ⟨c, fun h => absurd (h.2 true).1 (by simp), two, ?_, ?_, ?_⟩
  · simp [lwe, pr, both, aside, keeps, Prog.serve, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind, call, sample, fixed, mean_unif, ind]
    norm_num
  · have := (claim _ _ _ _ _ _ .closed (pure ()) (fun _ _ : Unit => true) (pure ()) _ 1 (c false true)).1
    rw [two] at this; push_cast at this; linarith
  · have ne (I : DecidableEq Bool) : @BEq.beq _ (@instBEqOfDecidableEq _ I) true false = false := @decide_eq_false _ (I _ _) (by simp)
    simp [ne, Common.lwe, single, hybrid, pr, both, Prog.serve, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind, call, sample, fixed,
      mean_unif, ind, List.lookup]
    norm_num
end Vrf.Named
