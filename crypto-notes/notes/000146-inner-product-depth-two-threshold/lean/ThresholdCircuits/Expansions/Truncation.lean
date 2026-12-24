import ThresholdCircuits.Expansions.Counters

/-!
# Discarding the integers and the small terms

Modulo 1, and up to a small error, only the accepted terms of an expansion contribute to `a / 2 ^ X`. We go through the
rounds in order. The digits in front of the binary point are integers, and the terms of large weight are small. This is
where an expansion becomes a congruence like the one that defines the paper's schemes.
-/

noncomputable section

namespace ThresholdCircuits.Expands

open Finset Counters Classical

variable {O : Type} [Fintype O] {n : ℕ} {a : ℤ} {κ : O → Counters} {val : O → ℤ} {μ : ℝ}

theorem accepted_congr {r : ℕ} {X P : ℤ} {k k' : Counters} (h : ∀ i < r, k i = k' i) :
    Accepted r X P k ↔ Accepted r X P k' :=
  forall₂_congr fun i hi => by rw [h i hi, exponent_congr fun j hj => h j (by omega)]

/-- The sum of the terms of `a / 2 ^ X` that are accepted in the first `r` of the `n` rounds. -/
def acceptedSum (n r : ℕ) (X P : ℤ) (κ : O → Counters) (val : O → ℤ) : ℝ :=
  ∑ o, if Accepted r X P (κ o) then 2 ^ (exponent 0 n (κ o) - X) * (val o : ℝ) else 0

/-- The terms that one more round rejects add up to an integer and a small error. -/
theorem truncate_round (h : Expands n a κ val μ) (X P : ℤ) {r : ℕ} (hr : r < n) :
    ∃ z : ℤ, |acceptedSum n r X P κ val - acceptedSum n (r + 1) X P κ val - z| ≤ 2 ^ (-P) * μ := by
  -- The position of a digit relative to the binary point, and the two reasons to reject a term.
  let position (k : Counters) : ℤ := k r .place + exponent 0 r k - X
  let whole (k : Counters) : ℤ := if Accepted r X P k ∧ 0 ≤ position k then 2 ^ (position k).toNat else 0
  let tiny (k : Counters) : ℝ := if Accepted r X P k ∧ position k < 0 ∧ P < k r .weight then 2 ^ position k else 0
  obtain ⟨z, integer⟩ := h.integral r hr whole fun k k' h₁ h₂ => by
    simp only [whole, position, accepted_congr h₁, exponent_congr h₁, h₂ .place (by simp)]
  have small : |digitSum n r κ val tiny| ≤ 2 ^ (-P) * μ := by
    refine h.small r hr tiny (fun k k' h₁ h₂ => ?_) _ fun k => ?_
    · simp only [tiny, position, accepted_congr h₁, exponent_congr h₁, h₂ .place (by simp), h₂ .weight (by simp)]
    · simp only [tiny, ← zpow_add₀ (two_ne_zero (α := ℝ))]
      split_ifs with hk
      · rw [abs_of_pos (by positivity)]
        exact zpow_le_zpow_right₀ one_le_two (by omega)
      · rw [abs_zero]
        positivity
  suffices split : acceptedSum n r X P κ val = acceptedSum n (r + 1) X P κ val + z + digitSum n r κ val tiny from
    ⟨z, le_of_eq_of_le (congrArg _ (by rw [split]; ring)) small⟩
  simp only [acceptedSum, ← integer, digitSum, ← sum_add_distrib]
  refine sum_congr rfl fun o _ => ?_
  have next : Accepted (r + 1) X P (κ o) ↔ Accepted r X P (κ o) ∧ position (κ o) < 0 ∧ κ o r .weight ≤ P := by
    simp only [Accepted, Nat.forall_lt_succ_right, position, sub_neg]
  have power : exponent 0 n (κ o) - X = position (κ o) + (exponent r n (κ o) - κ o r .place) := by
    simp only [position, exponent_split hr.le]
    ring
  simp only [whole, tiny, next, power, zpow_add₀ (two_ne_zero (α := ℝ))]
  generalize position (κ o) = p
  by_cases accepted : Accepted r X P (κ o)
  · obtain behind | front := lt_or_ge p 0
    · obtain heavy | light := lt_or_ge P (κ o r .weight)
      · simp [accepted, behind, heavy, not_le.2 behind, not_le.2 heavy]
      · simp [accepted, behind, light, not_le.2 behind, not_lt.2 light]
    · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le front
      simp [accepted, not_lt.2 front]
  · simp [accepted]

/-- **Truncation.** Modulo 1, `a / 2 ^ X` is the sum of the accepted terms, up to `2 ^ (-P)` times the mass for each
round. -/
theorem truncate (h : Expands n a κ val μ) (X P : ℤ) :
    ∃ z : ℤ, |2 ^ (-X) * (a : ℝ) -
      (∑ o, if Accepted n X P (κ o) then 2 ^ (exponent 0 n (κ o) - X) * (val o : ℝ) else 0) - z| ≤
        n * (2 ^ (-P) * μ) := by
  suffices ∀ r ≤ n, ∃ z : ℤ, |2 ^ (-X) * (a : ℝ) - acceptedSum n r X P κ val - z| ≤ r * (2 ^ (-P) * μ) from
    this n le_rfl
  intro r hr
  induction r with
  | zero =>
    have all : acceptedSum n 0 X P κ val = 2 ^ (-X) * a := by
      rw [← h.sum_eq, mul_sum]
      refine sum_congr rfl fun o _ => ?_
      rw [ite_eq_left (by simp [Accepted]), sub_eq_add_neg, zpow_add₀ two_ne_zero]
      ring
    exact ⟨0, by simp [all]⟩
  | succ r ih =>
    obtain ⟨z, before⟩ := ih (by omega)
    obtain ⟨z', round⟩ := h.truncate_round X P hr
    refine ⟨z + z', ?_⟩
    rw [abs_le] at before round ⊢
    push_cast
    constructor <;> linarith only [before.1, before.2, round.1, round.2]

end ThresholdCircuits.Expands
