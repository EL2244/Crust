import VrfRefine.AsconRing.Proof.GamesSecret
import VrfRefine.AsconRing.Proof.GamesOwner
import VrfRefine.AsconRing.Proof.Verify
import VrfRefine.AsconRing.Proof.Prove
import Vrf.Ring.Proof.FiguresCode
/-! # The games, played with the crate -/
namespace VrfRefine.AsconRing
theorem single : Single := fun _ => ⟨parses, fun _ _ => ⟨verifies, proves, evaluates, loads⟩⟩
theorem plays : Plays := plays_of single
theorem accepts : Accepts := accepts_of single Vrf.Ring.Code.small
theorem anyKey : AnyKey := anyKey_of single
theorem unbiased : Unbiased := unbiased_of single
theorem honest : Honest := honest_of single
theorem secrecy : Secret := secret_of single
open Vrf.Ring in
theorem figures : Figures := ⟨nv_eq.symm, fun h n => by
  intro h' any forge
  have z := n.cast_nonneg (α := ℝ)
  have y := h.cast_nonneg (α := ℝ)
  have v : (nv : ℝ) = 90752 := Nat.cast_ofNat
  have k {x : ℝ} {m : ℕ} (p : 0 ≤ x) (b : x + 2 * n * nv ≤ (2 * h : ℕ) + 2 ^ 19 * m) : zk x n ≤ figure 5 6 (2 * h) m := by
    rw [zk, div_eq_mul_one_div (n : ℝ)]
    exact (Vrf.Ring.zk_le (by positivity) b (by rw [v] at b; linarith) le_rfl).2
  have a : any ≤ figure 3 8 (2 * h) n := (ext_le (by positivity) (by push_cast; rw [v]; linarith)).2
  have b : forge ≤ figure 8 14 (2 * h) (n + 1) := (add_le_add (k (by positivity) (by simp only [h', v]; push_cast; linarith))
    (ext_le (by positivity) (by simp only [h', v]; push_cast; linarith)).2).trans_eq (figure_add 5 6 3 8 ..).symm
  have c : zk h' n ≤ figure 5 6 (2 * h) n := k (by positivity) (by simp only [h', v]; push_cast; linarith)
  refine ⟨a, b, c, fun p q => ?_, fun p q => ?_⟩ <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨a.trans ((figuresSmall 3 (by omega) 8 (by omega) ..).1 (by omega) (by omega)),
      b.trans ((figuresSmall 8 (by omega) 14 (by omega) ..).1 (by omega) (by omega)),
      c.trans ((figuresSmall 5 (by omega) 6 (by omega) ..).1 (by omega) (by omega))⟩
  · exact ⟨a.trans ((figuresSmall 3 (by omega) 8 (by omega) ..).2 (by omega) (by omega)),
      b.trans ((figuresSmall 8 (by omega) 14 (by omega) ..).2 (by omega) (by omega)),
      c.trans ((figuresSmall 5 (by omega) 6 (by omega) ..).2 (by omega) (by omega))⟩⟩
end VrfRefine.AsconRing
