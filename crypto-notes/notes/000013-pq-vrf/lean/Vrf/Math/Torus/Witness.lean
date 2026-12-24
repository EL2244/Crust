import Vrf.Math.Torus.Main
/-! # The premises of Lemma 1 hold together, and the one on x is needed -/
noncomputable section
namespace Vrf.Torus
open Digest

/-- The vector (1) meets the premises with a bound below 1 at q = 1000, and the vector (0) gives the event for each row. -/
def Controls : Prop := let x : Fin 1 → Poly 256 ℤ := fun _ => 1
  x ≠ 0 ∧ (∀ l v, |(x l v : ℝ)| ≤ 1) ∧ (2 * ((2 * 100 + 35 * 1) / (1000 : ℕ)) ^ 256 : ℝ) ^ 1 < 1 ∧
  chance {A : Fin 1 → Fin 1 → Poly 256 (ZMod 1000) | ∀ r, Small 100 (dot (A r) 0)} = 1
theorem controls : Controls := by
  refine ⟨fun h => absurd (congrFun (congrFun h 0) 0) (by decide), fun _ v => ?_, by norm_num, ?_⟩
  · simp only [Digest.Poly.one_apply]; split_ifs <;> simp
  · rw [chance, (PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun A _ r u => by simp [dot], ENNReal.toReal_one]
end Vrf.Torus
