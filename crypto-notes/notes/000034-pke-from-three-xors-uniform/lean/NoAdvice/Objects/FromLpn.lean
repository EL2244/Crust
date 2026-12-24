import NoAdvice.General.PublicKeys
import NoAdvice.Lpn.Hint
import NoAdvice.Lpn.TwoObjects

/-! # Standard LPN gives the three objects

Here the advantage is negligible from the start, so nothing has to be amplified. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif

/-- **Standard LPN gives the three objects** (Proposition 14.3). -/
theorem lpn_givesThreeObjects {q : ℕ} (pos : 0 < q) (E : ℕ) :
    ∃ x g, 2 ≤ g ∧ ∀ j, ∃ C, ∀ a b, LowNoise a b → GivesThreeObjects E x j g (LpnHard q C a b) := by
  obtain ⟨Q, ⟨teams⟩⟩ : ∃ Q, Nonempty (Teams Unit Q) := ⟨1, Teams.nonempty (by simp)⟩
  obtain ⟨F, C₀, Fpos, hint⟩ := Lpn.exists_hint pos
  obtain ⟨g, terms, windows, cost⟩ : ∃ g, q + 2 ≤ g ∧ 32 * (Q + 1) ^ 3 ≤ g ∧ 2 ^ (256 * (Q + 1) ^ 3) ≤ g :=
    ⟨_, le_max_left .., le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  have power {i} (h : i ≠ 0) : g ≤ g ^ i := Nat.le_self_pow h g
  refine ⟨(q + 2) * (E + 10), g, by omega, fun j => ⟨C₀ + 7 * 2 ^ (E * j), fun a b low => ?_⟩⟩
  have deep : (q + 2) * (E * j + 4 + 6) ≤ (q + 2) * (E + 10) * (j + 1) :=
    (Nat.mul_le_mul_left _ (by simp only [add_mul, mul_add]; omega)).trans (mul_assoc ..).ge
  refine ⟨E * j + 4 + 6, (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans deep,
    fun Y Ypos => ⟨F, 2 * F + 2 * 2 ^ (E * j + 4) + teams.terms + 5, Fpos, ?_⟩⟩
  intro T hT hard α _ e z hz long budget
  replace hz := LogSize.of_two_pow hz
  have secure := LpnHard.lpnSecure low hT hard
  have more (i v : ℕ) : v ≤ 2 ^ i * v := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
  have within {v : α → ℕ} (le : ∀ a, z a ≤ v a) : WithinBudget T v :=
    budget.mono hT fun a => (Nat.div_le_self ..).trans (le a)
  have samples {a v} (le : z a ≤ v) : 7 * (2 ^ (E * j) * z a) ≤ q * v * (C₀ + 7 * 2 ^ (E * j)) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul (le.trans (Nat.le_mul_of_pos_left _ pos)) (Nat.le_add_left ..))
  refine ⟨NodesHavePads.hasSecurePads (HasTwoParts.nodesHavePads
    (secure.hasTwoParts hT (within fun _ => more ..) (hz.const_mul _) (hz.const_mul _) fun a => ?_) teams
    (hz.const_mul _) (by omega) (terms.trans (power (by omega))) (windows.trans (power two_ne_zero))
    (cost.trans (power (by omega))) (fun a => le_trans (by have := long a; rw [Fintype.card_unit]; omega) (more ..))
    ((within fun _ => more ..).negligible hT e)),
    secure.hasFunction hT (within fun _ => le_rfl) (hz.const_mul _) hz fun a => ?_, hint (Nat.le_add_right ..) secure hT
    (hz.const_mul Y) (fun a => le_trans (by have := long a; omega) (Nat.le_mul_of_pos_left _ Ypos))
    (budget.mono hT fun _ => Nat.div_le_div_right (Nat.le_mul_of_pos_left _ Ypos))⟩
  all_goals
    have := long a
    have := more (E * j) (z a)
  · have := samples (more j (z a))
    have := more j (z a)
    omega
  · have := samples (le_refl (z a))
    refine ⟨by omega, by omega, ?_, (mul_right_comm ..).le.trans (Nat.mul_le_mul_right _ deep)⟩
    have := Nat.mul_le_mul_left (2 ^ (E * j)) (show z a ≤ 2 * (z a - 2) by omega)
    rw [show (z a - 2) * 2 ^ (E * j + 4) = 8 * (2 ^ (E * j) * (2 * (z a - 2))) by ring]
    omega

end NoAdvice
