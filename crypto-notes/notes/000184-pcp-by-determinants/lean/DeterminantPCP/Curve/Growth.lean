import DeterminantPCP.Curve.Eisenstein
import DeterminantPCP.Curve.Rate

/-!
# Levels of all sizes

The number of points tends to infinity with the level, and grows by at most a constant factor at each step. So there is a
level of about any size.
-/

noncomputable section

namespace DeterminantPCP.Curve

variable (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (ℓ : ℕ) [Admissible ℓ]

theorem pow_le_card_point (n : ℕ) : ℓ ^ n ≤ Fintype.card (Point k ℓ (n + 1)) := by
  obtain ⟨x, hx⟩ := exists_coordinate k ℓ
  exact (hx.pow_le_card_stabilizer n).trans ((Subgroup.card_le_card_group _).trans_eq Nat.card_eq_fintype_card)

/-- **Some level has about as many points as we wish.** -/
theorem exists_level {m : ℕ} (pos : 1 ≤ m) :
    ∃ n, m ≤ Fintype.card (Point k ℓ (n + 1)) ∧ Fintype.card (Point k ℓ (n + 1)) ≤ m * (ℓ ^ 2 * ℓ ^ 2) := by
  classical
  have ex : ∃ n, m ≤ Fintype.card (Point k ℓ (n + 1)) := ⟨m, (Nat.lt_pow_self (by have := ell_bounds ℓ; omega)).le.trans (pow_le_card_point k ℓ m)⟩
  obtain ⟨n, enough, least⟩ : ∃ n, m ≤ Fintype.card (Point k ℓ (n + 1)) ∧ ∀ i < n, ¬ m ≤ Fintype.card (Point k ℓ (i + 1)) :=
    ⟨_, Nat.find_spec ex, fun _ => Nat.find_min ex⟩
  refine ⟨n, enough, ?_⟩
  obtain _ | n := n
  · refine (card_point_one_le k ℓ).trans (le_trans ?_ (Nat.le_mul_of_pos_left _ pos))
    exact Nat.mul_le_mul (ell_bounds ℓ).2.le ((Nat.sub_le ℓ 1).trans (ell_bounds ℓ).2.le)
  · exact (card_point_succ_le k ℓ n).trans (Nat.mul_le_mul_right _ (not_le.1 (least n n.lt_succ_self)).le)

end DeterminantPCP.Curve
