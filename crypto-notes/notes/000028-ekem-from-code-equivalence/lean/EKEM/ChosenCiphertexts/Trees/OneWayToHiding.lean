import EKEM.ChosenCiphertexts.Trees.Process

/-! # One-way to hiding (Step 4)

An attacker can tell two worlds apart only if it has some chance `η` of being caught at a question on which they differ.
With `q` queries in superposition the difference is at most `η + 2 √(q η)`. We prove this in the form
`η + q l + η / l` for every `l > 0`, which is linear and so passes through the branches of the tree and through
averages. -/

noncomputable section
namespace EKEM.Process
open Matrix Shared.Quantum

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Process ι) {W W' : World} {Z : Marks} (s : Record) {l : ℝ}

theorem accepts_le (ψ : Ket ι) : P.accepts W Z s ψ ≤ normSq ψ :=
  (le_add_of_nonneg_right (P.weight_nonneg s ψ)).trans (P.accepts_add_weight_le s ψ)

/-- The probability of accepting is a quadratic form in the state. -/
theorem accepts_add_smul (φ ψ : Ket ι) (t : ℝ) : P.accepts W Z s (φ + (t : ℂ) • ψ) =
    (1 - t) * P.accepts W Z s φ + t * P.accepts W Z s (φ + ψ) + (t ^ 2 - t) * P.accepts W Z s ψ := by
  induction P generalizing s φ ψ with
  | halt b =>
    cases b
    · simp [accepts]
    · have : (braket φ ((t : ℂ) • ψ)).re = t * (braket φ ψ).re := by
        rw [← Complex.re_ofReal_mul]
        simp only [braket_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      simp only [accepts, ite_true, normSq_add, normSq_smul, this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
  | branch K _ next ih => simp only [accepts, mulVec_add, mulVec_smul, ih, Finset.sum_add_distrib, Finset.mul_sum]
  | ask kind x next ih => simp only [accepts]; cases W.pass Z s kind x; exacts [by simp, ih ..]
  | superposed q next ih => simp only [accepts, mulVec_add, mulVec_smul, ih]

/-- Two orthogonal parts of a state interfere little if one of them is short. -/
theorem interference_le (hl : 0 < l) (E : ι → Prop) (ψ : Ket ι) :
    2 * |P.accepts W Z s ψ - P.accepts W Z s (proj (¬ E ·) *ᵥ ψ) - P.accepts W Z s (proj E *ᵥ ψ)| ≤
      l * normSq ψ + outcomeProb ψ E / l := by
  classical
  have bounds (t : ℝ) : P.accepts W Z s (proj E *ᵥ ψ + (t : ℂ) • proj (¬ E ·) *ᵥ ψ) ∈
      Set.Icc 0 (outcomeProb ψ E + t ^ 2 * normSq ψ) := by
    refine ⟨P.accepts_nonneg .., (P.accepts_le ..).trans ?_⟩
    simp only [normSq, outcomeProb, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases h : E z
    · simpa [proj_mulVec, h] using mul_nonneg (sq_nonneg t) (sq_nonneg ‖ψ z‖)
    · simp [proj_mulVec, h, mul_pow]
  simp only [accepts_add_smul, proj_mulVec_add_not] at bounds
  obtain ⟨h₁, h₂⟩ := bounds l
  obtain ⟨h₃, h₄⟩ := bounds (-l)
  refine le_of_mul_le_mul_right ?_ hl
  rw [add_mul, div_mul_cancel₀ _ hl.ne']
  rcases abs_cases (P.accepts W Z s ψ - P.accepts W Z s (proj (¬ E ·) *ᵥ ψ) - P.accepts W Z s (proj E *ᵥ ψ)) with
    h | h <;> rw [h.1] <;> linarith

/-- Measuring the marks changes the probability of accepting by little more than the chance of an interruption. -/
theorem accepts_sub_accepts_le (hl : 0 < l) {q : ℕ} (asks : P.Asks 0 q) (ψ : Ket ι) :
    |2 * (P.accepts W noMarks s ψ - P.accepts W Z s ψ) - P.weight W Z Z s ψ| ≤
      P.weight W Z Z s ψ + q * l * normSq ψ + P.weight W Z Z s ψ / l := by
  induction P generalizing s ψ q with
  | halt b =>
    have := normSq_nonneg ψ
    simp only [accepts, weight, sub_self, mul_zero, abs_zero]
    positivity
  | branch K total next ih =>
    simp only [accepts, weight, ← total ψ, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun b _ => ih b s (asks b) _)
  | ask kind x next ih =>
    obtain ⟨q, rfl, asks⟩ := asks
    have := normSq_nonneg ψ
    have h₁ : 0 ≤ q * l * normSq ψ := by positivity
    rw [Nat.zero_add]
    by_cases marked : Z s kind x
    · have h₂ : 0 ≤ normSq ψ / l := by positivity
      rw [show (ask kind x next).accepts W Z s ψ = 0 by simp [accepts, World.pass, marked],
        show (ask kind x next).weight W Z Z s ψ = normSq ψ by simp [weight, World.pass, marked], abs_le]
      constructor <;> linarith [(ask kind x next).accepts_nonneg (W := W) (Z := noMarks) s ψ,
        (ask kind x next).accepts_le (W := W) (Z := noMarks) s ψ]
    · simp only [accepts, weight, World.pass, ite_eq_right marked, ite_eq_right (show ¬ noMarks s kind x from id), zero_add]
      cases W.response s kind x
      exacts [by simpa using h₁, ih _ _ (asks _) ψ]
  | superposed p next ih =>
    obtain ⟨q, rfl, asks⟩ := asks
    let E (z : ι) := Z s none (p.question z)
    have cross := (superposed p next).interference_le (W := W) (Z := noMarks) s hl E ψ
    have lower := (superposed p next).accepts_nonneg (W := W) (Z := noMarks) s (proj E *ᵥ ψ)
    have upper := (superposed p next).accepts_le (W := W) (Z := noMarks) s (proj E *ᵥ ψ)
    have rest := ih s asks (p.pass W Z s *ᵥ ψ)
    have unmarked : next.accepts W noMarks s (p.pass W Z s *ᵥ ψ) =
        (superposed p next).accepts W noMarks s (proj (¬ E ·) *ᵥ ψ) := by
      simp only [accepts, Superposed.pass, mulVec_mulVec, Matrix.mul_assoc, proj_mul_proj, noMarks, not_false_eq_true,
        true_and, E]
    have lost : 0 ≤ q * l * outcomeProb ψ E := mul_nonneg (by positivity) (outcomeProb_nonneg ψ E)
    rw [← outcomeProb_eq_normSq] at upper
    rw [unmarked, p.normSq_pass, abs_le] at rest
    rw [← le_div_iff₀' two_pos, abs_le] at cross
    rw [weight, show (superposed p next).accepts W Z s ψ = next.accepts W Z s (p.pass W Z s *ᵥ ψ) from rfl, add_div,
      abs_le]
    push_cast
    constructor <;> linarith [rest.1, rest.2, cross.1, cross.2]

/-- **One-way to hiding.** -/
theorem oneWayToHiding (agree : W'.AgreeOff W Z) (hl : 0 < l) {q : ℕ} (asks : P.Asks 0 q) (ψ : Ket ι) :
    |P.accepts W noMarks s ψ - P.accepts W' noMarks s ψ| ≤
      P.weight W Z Z s ψ + q * l * normSq ψ + P.weight W Z Z s ψ / l := by
  have h := abs_le.1 (P.accepts_sub_accepts_le (W := W) (Z := Z) s hl asks ψ)
  have h' := abs_le.1 (P.accepts_sub_accepts_le (W := W') (Z := Z) s hl asks ψ)
  obtain ⟨same, same'⟩ := P.run_congr (Y := Z) agree
  rw [same, same'] at h'
  exact abs_le.2 ⟨by linarith [h.1, h'.2], by linarith [h.2, h'.1]⟩

end EKEM.Process
