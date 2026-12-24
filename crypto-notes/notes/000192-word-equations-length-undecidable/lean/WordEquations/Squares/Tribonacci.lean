import WordEquations.ThreeBorders

/-!
# How fast the powers of S grow

The Tribonacci numbers bound the entries of Sᵏe from above, and the first entry of S⁻ᵏQ from below.
-/

namespace WordEquations

/-- The vector e. -/
def e : Triple := ![0, 0, 1]

/-- The Tribonacci numbers 0, 0, 1, 1, 2, 4, 7, … The paper's tₖ is `tribonacci (k + 2)`. -/
def tribonacci : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 1
  | k + 3 => tribonacci (k + 2) + tribonacci (k + 1) + tribonacci k

/-- From t₀ on, each number is positive and at least the sum of the two before it. So tₖ₊₁ ≤ 2tₖ. -/
theorem tribonacci_growth (k : ℕ) :
    1 ≤ tribonacci (k + 2) ∧ tribonacci k + tribonacci (k + 1) ≤ tribonacci (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [Nat.add_assoc, Nat.reduceAdd, tribonacci]
    omega

/-- Some tₖ lies between `u` and `2u`. -/
theorem exists_tribonacci_between {u : ℕ} (hu : 1 ≤ u) : ∃ k, u ≤ tribonacci (k + 3) ∧ tribonacci (k + 3) ≤ 2 * u := by
  induction u, hu using Nat.le_induction with
  | base => exact ⟨0, by decide⟩
  | succ u _ ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases enough : u + 1 ≤ tribonacci (k + 3)
    · exact ⟨k, by omega⟩
    · have := tribonacci_growth k
      exact ⟨k + 1, by simp only [Nat.add_assoc, Nat.reduceAdd, tribonacci] at *; omega⟩

/-- The entries of Sᵏe are at most tₖ₋₂, tₖ₋₁ and tₖ in absolute value. -/
theorem abs_iterate_e_le (k : ℕ) :
    |(S^[k] e) 0| ≤ tribonacci k ∧ |(S^[k] e) 1| ≤ tribonacci (k + 1) ∧ |(S^[k] e) 2| ≤ tribonacci (k + 2) := by
  induction k with
  | zero => simp [e, tribonacci]
  | succ k ih =>
    rw [Function.iterate_succ_apply', S_apply]
    simp [abs_le, tribonacci, Nat.add_assoc] at ih ⊢
    omega

/-- If `Q` has no negative entries, then the entries of S⁻ᵏQ are at least tₖ, tₖ₋₁ and tₖ₋₂ times its first entry. -/
theorem le_iterate_symm {Q : Triple} (h₁ : 0 ≤ Q 1) (h₂ : 0 ≤ Q 2) (k : ℕ) :
    tribonacci (k + 2) * Q 0 ≤ (S.symm^[k] Q) 0 ∧ tribonacci (k + 1) * Q 0 ≤ (S.symm^[k] Q) 1 ∧
      tribonacci k * Q 0 ≤ (S.symm^[k] Q) 2 := by
  induction k with
  | zero => simp [tribonacci, h₁, h₂]
  | succ k ih =>
    rw [Function.iterate_succ_apply', S_symm_apply]
    simp [tribonacci, Nat.add_assoc, add_mul]
    omega

/-- For a suitable number `k` of steps, S⁻ᵏ stretches by at least `u`, while Sᵏe is still at most `2u`. -/
theorem exists_number_of_steps {u : ℤ} (hu : 1 ≤ u) :
    ∃ k, (∀ i, |(S^[k] e) i| ≤ 2 * u) ∧ ∀ Q : Triple, (∀ i, 0 ≤ Q i) → u * Q 0 ≤ (S.symm^[k] Q) 0 := by
  obtain ⟨k, lower, upper⟩ : ∃ k, u.toNat ≤ tribonacci (k + 2) ∧ tribonacci (k + 2) ≤ 2 * u.toNat :=
    (exists_tribonacci_between (by omega)).elim fun k hk => ⟨k + 1, hk⟩
  refine ⟨k, fun i => ?_, fun Q hQ => le_trans ?_ (le_iterate_symm (hQ 1) (hQ 2) k).1⟩
  · have := abs_iterate_e_le k
    have := tribonacci_growth k
    match i with
    | 0 | 1 | 2 => omega
  · exact mul_le_mul_of_nonneg_right (by omega) (hQ 0)

end WordEquations
