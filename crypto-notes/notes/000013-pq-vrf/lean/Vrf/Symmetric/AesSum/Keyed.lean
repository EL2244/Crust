import Vrf.Symmetric.AesSum.Main
import Vrf.Symmetric.AesSum.Proof.ProbeTop
/-! # Theorem 4 and the quantum bound in the games of the common frame -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Setting

theorem inFrame : InFrame := by
  refine fun C x B => ⟨?_, fun h n g a b c => ⟨fun pk => calls_map (a pk) _, fun pk => calls_map (b pk) _,
    fun pk => calls_map (c pk) _, fun pk => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => le_rfl⟩⟩
  have e (G) : fixed G ((C.keyed.values.guessing.game C.keyed.lists).run B ()) =
      fixed G ((C.Sys.game C.lists).run (C.padded x B) ()) := by
    refine (Hop.fixed_bind _ _ _).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (Hop.fixed_bind _ _ _).symm)
    rw [padded, Prog.map_eq, Prog.serve_bind]
    refine (Hop.fixed_bind _ _ _).trans (Eq.symm ((congrArg (fixed G) (Prog.bind_assoc _ _ _)).trans
      ((Hop.fixed_bind _ _ _).trans (congrArg _ (funext fun r => ?_)))))
    refine (Hop.fixed_bind _ (C.value call (C.aes r.2.2.1) r.2.1 x) _).trans ?_
    rw [fixed_value (fun _ => rfl) (C.fixed_aes G _), PMF.pure_bind]
    exact congrArg PMF.pure (propext (or_congr_right (or_iff_right fun h => nomatch h.2)))
  refine congrArg ENNReal.toReal (le_antisymm ?_ ?_) <;> rw [← mean_ind_true, ← mean_ind_true] <;>
    exact (transfer_one _ _ _ _ _ _ _ 0 fun ω g => by rw [e, add_zero]).trans (add_zero _).le
theorem telling : Telling ∧ Telling128 ∧ ProberLifts := ⟨(telling_of pseudorandom).1, (telling_of pseudorandom).2, proberLifts⟩
end Vrf.Symmetric.AesSum
