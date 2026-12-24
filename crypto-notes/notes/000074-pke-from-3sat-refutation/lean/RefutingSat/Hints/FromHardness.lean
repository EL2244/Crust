import RefutingSat.Hints.Problem
import RefutingSat.Hints.StructuredSeed
import RefutingSat.Hints.Witnesses
import RefutingSat.Statements.PartTwo
import ShallowCiphers.CircularSecurity.Isolation
import ShallowCiphers.CircularSecurity.Sums

/-!
# Hints from more hardness (Section 5.1 and Proposition 11.19)

Given generators with very short keys, an instance of the hint problem with `2 ^ u` secret bits hides the answer to any
instance of SAT with nearly `u ^ 2` variables. Hardness of refutation supplies both the generators and hard instances.
-/

noncomputable section
namespace RefutingSat
open Filter
open ShallowCiphers (HintProblemIsHardAt shallow_verifiers_are_programs sums_from_witnesses universal_hints_from_sums)

variable {k : ℕ} {σ γ : ℝ}

/-- The paper on shallow ciphers (note 000023) rules out solvers with any distribution, and so in particular ours. -/
theorem hintIsHard_of_universal {u L : ℕ} (hard : HintProblemIsHardAt u L) : HintIsHard u L := by
  rintro ⟨r, A, size, finds⟩
  simp only [hints_eq, Nat.cast_pow, Nat.cast_ofNat] at finds
  exact hard ⟨law A, by simpa using size, fun p => finds p.1 p.2⟩

/-- **Proposition 11.19.** -/
theorem Stretches.hints (refutation : Stretches k) (sat : SatIsHard k σ) (half : 1 / 2 < σ) (lt : γ < 2 * σ) :
    HintsAreHardAtExponent γ := by
  obtain ⟨τ, above, below⟩ := exists_between (max_lt half (by linarith : γ / 2 < σ))
  obtain ⟨half, lt⟩ := max_lt_iff.1 above
  have sums := sums_from_witnesses σ τ (by linarith) below (shallow_verifiers_are_programs σ sat.shortWitnesses)
  filter_upwards [universal_hints_from_sums refutation.generatorsExist τ half sums γ (by linarith)]
    with _ using hintIsHard_of_universal

/-- Hardness `2 ^ n ^ σ` makes the hint problem hard, if there are more clauses per variable than any power of
`log n`. -/
theorem HardInSomeModel.hints {clauses : ℝ → ℝ} (hard : HardInSomeModel k clauses fun n => 2 ^ n ^ σ)
    (many : ∀ c : ℕ, ∀ᶠ v : ℕ in atTop, (v ^ c * 2 ^ v : ℕ) ≤ clauses (2 ^ v)) (half : 1 / 2 < σ) (lt : γ < 2 * σ) :
    HintsAreHardAtExponent γ := by
  obtain ⟨τ, above, below⟩ := exists_between (max_lt half (by linarith : γ / 2 < σ))
  rw [max_lt_iff] at above
  refine Stretches.hints (k := k) (fun c => ?_) (satIsHard_of_hard (by linarith [above.1]) below ?_) above.1
    (by linarith [above.2])
  · have size : ∀ᶠ v : ℕ in atTop, (2 ^ v ^ c : ℕ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ v) ^ σ := by growth
    filter_upwards [hard.hard, many c, size] with v hard many size using hard _ _ many size
  · filter_upwards [hard.hard, many 1, eventually_ge_atTop (2 ^ (k + 1) * (k + 1))] with v hard many large S
    refine hard _ S ((Nat.cast_le.2 ?_).trans many)
    linarith [Nat.mul_le_mul_right (2 ^ v) large, Nat.le_mul_of_pos_right (2 ^ (k + 1)) (Nat.two_pow_pos v)]

/-- The case of `n ^ (1 + ε)` clauses, for Theorem 9.1(c). -/
theorem hints_from_any_width {ε : ℝ} (pos : 0 < ε) (half : 1 / 2 < σ)
    (hard : HardInSomeModel k (· ^ (1 + ε)) fun n => 2 ^ n ^ σ) (lt : γ < 2 * σ) : HintsAreHardAtExponent γ :=
  hard.hints (fun c => by growth) half lt

/-- The case of sparse formulas. -/
theorem hints_from_sparse_formulas : HintsFromSparseFormulas := by
  intro model a _ σ half hard γ lt
  refine hard.inSomeModel.hints (fun c => ?_) half lt
  have many : ∀ᶠ v : ℕ in atTop, (v : ℝ) ^ c ≤ 2 ^ (v : ℝ) ^ a := by growth
  filter_upwards [many] with v many
  rw [sparse, Real.logb_two_two_pow, mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_left many (by positivity)

end RefutingSat
