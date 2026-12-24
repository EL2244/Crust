import ShallowCiphers.CircularSecurity.Isolation
import ShallowCiphers.CircularSecurity.KeyDependentMessages
import ShallowCiphers.CircularSecurity.PlainHints
import ShallowCiphers.CircularSecurity.Sums
import ShallowCiphers.CircularSecurity.Verifiers
import ShallowCiphers.Statements

/-! # Part 3: enough hardness gives circular security

A solver for the hint problem would be too good at search.

1. A shallow verifier is a branching program, and so a polynomial of low degree (`Verifiers`).
2. By isolation, deciding whether a witness exists comes down to adding up such a polynomial over v bits (`Isolation`).
3. A solver for 2^u hidden bits computes such sums for v almost u². As in the sum-check protocol, the reduction removes the
   variables about u at a time, with the solver in place of the prover, and it has room for almost u such steps.

The third step is the long one (`Sums`). It ends with a universal map, which reads a public description of a circuit. The
hint problem of a map with such a parameter is called *generalized*, and `PlainHints` returns from there to Definition 3.1.
Both use pseudorandom formulas as a source of ordinary secret-key cryptography. -/

namespace ShallowCiphers
open Filter

/-- It is enough to prove hardness of the generalized hint problem, and only at exponents above 1. -/
theorem hints_of_generalized_hints (formulas : PseudorandomFormulasExist) {γ₀ : ℝ} (one_lt : 1 < γ₀)
    (hard : ∀ γ, 1 < γ → γ < γ₀ → GeneralizedHintProblemIsHard γ) : ∀ γ < γ₀, HintProblemIsHard γ := fun γ lt => by
  obtain ⟨γ₁, above, below⟩ := exists_between (max_lt lt one_lt)
  obtain ⟨γ_lt, one_lt_γ₁⟩ := max_lt_iff.1 above
  obtain ⟨γ₂, gap, below⟩ := exists_between below
  exact ((hard γ₂ (one_lt_γ₁.trans gap) below).plain formulas one_lt_γ₁ gap).mono γ_lt.le

/-! ## The square -/

theorem hints_from_sums : Statements.HintsFromSums := fun formulas σ half_lt sums =>
  hints_of_generalized_hints formulas (by linarith) fun γ one_lt lt =>
    have universal : UniversalHintProblemIsHard γ :=
      universal_hints_from_sums (formulas_give_generators formulas) σ half_lt sums γ lt
    universal.generalized (by linarith)

/-- Isolation loses a little in the exponent, which the open range of γ absorbs. -/
theorem circular_security_from_program_witnesses (formulas : PseudorandomFormulasExist) {σ : ℝ} (half_lt : 1 / 2 < σ)
    (witnesses : ProgramWitnessesAreHard σ) : ∀ γ < 2 * σ, HintProblemIsHard γ := fun γ lt => by
  obtain ⟨σ', above, below⟩ := exists_between (max_lt (show γ / 2 < σ by linarith) half_lt)
  obtain ⟨γ_lt, half_lt'⟩ := max_lt_iff.1 above
  have sums : SumsAreHard σ' := sums_from_witnesses σ σ' (by linarith) below witnesses
  exact hints_from_sums formulas σ' half_lt' sums γ (by linarith)

theorem circular_security_from_hardness : Statements.CircularSecurityFromHardness := fun formulas σ half_lt witnesses =>
  circular_security_from_program_witnesses formulas half_lt (shallow_verifiers_are_programs σ witnesses)

/-! ## Circular security in its familiar sense -/

theorem circular_security_from_kdm (formulas : PseudorandomFormulasExist) {γ : ℝ} (one_lt : 1 < γ)
    (secure : ∀ᶠ m in atTop, ∃ S : SecretKeyScheme m, S.AffineKDM (expSize γ m.log2)) :
    ∀ γ' < γ, HintProblemIsHard γ' :=
  hints_of_generalized_hints formulas one_lt fun _ one_lt' gap => generalized_of_affineKDM one_lt' gap secure

end ShallowCiphers
