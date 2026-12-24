import TwoWeak.Examples.Signs

/-!
# Fourier sampling

This is the attack of Proposition 5.1. One standard query prepares `∑ χ_d(π x) |x⟩`, which is measured in the Hadamard basis. If
the parity `d·π(x)` depends only on `t` linear forms in `x`, then the outcome lies in their span, so `t + 1` outcomes are linearly
dependent. For a uniform permutation every outcome is unlikely, so they are almost always independent.
-/

noncomputable section
namespace TwoWeak.Examples
open Equiv Finset Function Matrix Shared.Quantum
open scoped Kronecker
variable {n t : ℕ} {d : Block n}

/-! ## One query samples the spectrum -/

/-- The Fourier coefficient at `c` of the parity `d` of the output. -/
def coefficient (d : Block n) (π : Perm (Block n)) (c : Block n) : ℝ := (unif (Block n)).ex fun x => χ c x * χ d (π x)

/-- One standard query reads a parity of the answer as a phase. -/
theorem implements_phase (d : Block n) :
    QueryImplements (forwardOracle (n := n)) (fun π => diagonal fun x => (χ d (π x) : ℂ)) 1 := by
  have basis : IsUnitary ((1 : Op (Block n)) ⊗ₖ hadamard n) := IsIsometry.kronecker isUnitary_one isUnitary_hadamardTransform
  have choose := isIsometry_basisMap (Prod.mk_left_injective (α := Block n) d)
  refine ((QueryImplements.oracle forwardOracle).of_ancillas basis basis fun π => standardOracle_mul_hadamard π).of_ancillas
    choose choose fun π => ?_
  ext q x
  by_cases h : q = (x, d) <;> simp [basisMap_apply, h]

/-- The query, between two Hadamard transforms. -/
def sampler (d : Block n) (π : Perm (Block n)) : Op (Block n) := hadamard n * (diagonal fun x => (χ d (π x) : ℂ)) * hadamard n

theorem implements_sampler (d : Block n) : QueryImplements forwardOracle (sampler d) 1 :=
  ((implements_phase d).const_mul isUnitary_hadamardTransform).mul_const isUnitary_hadamardTransform

theorem isState_sampler (d : Block n) (π : Perm (Block n)) : IsState (sampler d π *ᵥ ket 0) :=
  ((implements_sampler d).isIsometry (isUnitary_standardOracle _)).isState_mulVec (isState_ket 0)

/-- The distribution of the outcome. -/
def spectrum (d : Block n) (π : Perm (Block n)) : Law (Block n) := (isState_sampler d π).law

theorem samples_spectrum (d : Block n) : HasQueryAlgorithm forwardOracle (spectrum d) 1 :=
  ((implements_sampler d).converts _).hasQueryAlgorithm (isState_ket 0) (isState_sampler d) id

theorem mass_spectrum (π : Perm (Block n)) (c : Block n) : (spectrum d π).mass c = coefficient d π c ^ 2 := by
  have amplitude : sampler d π c 0 = coefficient d π c := by
    rw [sampler, Matrix.mul_apply]
    simpa [coefficient] using sum_hadamard_mul_hadamard id (fun x => χ d (π x)) c 0
  simp [Law.mass_def, spectrum, outcomeProb_single, amplitude]

/-! ## Linear dependence -/

/-- The parity `d` of the output is a function of `t` linear forms in the input. -/
def DependsOnForms (t : ℕ) (d : Block n) (π : Perm (Block n)) : Prop :=
  ∃ (Λ : Matrix (Fin t) (Fin n) Bool) (g : Block t → Bool), ∀ x, d ⬝ᵥ π x = g (Λ *ᵥ x)

/-- The spectrum of a function of some linear forms lies in their span. -/
theorem ex_χ_mul_eq_zero (Λ : Matrix (Fin t) (Fin n) Bool) (g : Block t → ℝ) {c : Block n} (outside : ∀ r, c ≠ r ᵥ* Λ) :
    ((unif (Block n)).ex fun x => χ c x * g (Λ *ᵥ x)) = 0 := by
  have inversion (x) : χ c x * g (Λ *ᵥ x) = ∑ b, (unif (Block t)).ex fun r => g b * χ b r * (χ c x * χ (r ᵥ* Λ) x) := by
    have forms (r) : χ (r ᵥ* Λ) x = χ (Λ *ᵥ x) r := by rw [χ_comm _ r, χ, χ, dotProduct_mulVec]
    simp only [forms, mul_mul_mul_comm _ (χ _ _) (χ c x), Law.ex_const_mul, ex_χ_mul_χ]
    simp [mul_comm]
  simp only [inversion, Law.ex_sum]
  refine sum_eq_zero fun b _ => ?_
  rw [Law.ex_comm]
  simp only [Law.ex_const_mul _ (g b * _), ex_χ_mul_χ, ite_eq_right (outside _), mul_zero, Law.ex_const]

/-- So `t + 1` samples are dependent. -/
theorem DependsOnForms.pr_dependent {π : Perm (Block n)} (few : DependsOnForms t d π) :
    ((spectrum d π).iid (Fin (t + 1))).pr (¬LinearIndependent Bool ·) = 1 := Law.pr_eq_one_iff.2 fun c possible => by
  obtain ⟨Λ, g, forms⟩ := few
  have span (j) : ∃ r, c j = r ᵥ* Λ := by_contra fun outside => Law.mem_support.1 (Law.mem_support_pi.1 possible j) <| by
    have parity (x) : χ d (π x) = bitSign (g (Λ *ᵥ x)) := congrArg bitSign (forms x)
    simp [mass_spectrum, coefficient, parity, ex_χ_mul_eq_zero Λ (fun b => bitSign (g b)) (not_exists.1 outside)]
  choose R span using span
  obtain rfl : c = Λ.vecMulLinear ∘ R := funext span
  exact fun independent => by simpa using independent.of_comp.fintype_card_le_finrank

/-- If every outcome is unlikely, so is each of the linear relations among the samples. -/
theorem pr_dependent_le {μ : Law (Block n)} {ε : ℝ} (flat : ∀ c, μ.mass c ≤ ε) :
    (μ.iid (Fin t)).pr (¬LinearIndependent Bool ·) ≤ 2 ^ t * ε := by
  simp only [← card_block, Fintype.not_linearIndependent_iff]
  refine Law.pr_exists_le_card_mul_const _ fun r => ?_
  obtain rfl | nonzero := eq_or_ne r 0
  · simpa using (μ.mass_nonneg 0).trans (flat 0)
  obtain ⟨j, used⟩ := ne_iff.1 nonzero
  have linear (c : Fin t → Block n) (y) : ∑ i, r i • update c j y i = y + ∑ i ∈ univ \ {j}, r i • c i := by
    simp only [apply_update fun i (x : Block n) => r i • x, sum_update_of_mem (mem_univ j),
      show r j = 1 from Bool.eq_true_of_not_eq_false used, one_smul]
  rw [Law.pr_pi_update _ j]
  exact Law.ex_le_const _ fun c => (μ.pr_mono fun y h => eq_neg_of_add_eq_zero_left ((linear c y).symm.trans h.1)).trans (flat _)

/-! ## The spectrum of a uniform permutation is flat -/

/-- Since the parity is balanced, a Fourier coefficient is determined by its sum over half of the points. -/
theorem coefficient_eq (nonzero : d ≠ 0) (π : Perm (Block n)) (c : Block n) :
    coefficient d π c = 2 / 2 ^ n * ∑ x ∈ univ.filter (c ⬝ᵥ · = false), χ d (π x) := by
  have balanced : ∑ x, χ d (π x) = 0 := (Equiv.sum_comp π (χ d)).trans (sum_χ nonzero)
  have half (x) : χ c x * χ d (π x) = 2 * (if c ⬝ᵥ x = false then χ d (π x) else 0) - χ d (π x) := by
    rw [χ]
    cases c ⬝ᵥ x <;> simp [two_mul]
  simp only [coefficient, ex_unif, card_block, half, sum_sub_distrib, balanced, ← mul_sum, sum_filter]
  ring

/-- On `L⁴` points, every outcome has probability `O(1/L²)`, except for a fraction `2/L` of the permutations. -/
theorem pr_not_flat_le (nonzero : d ≠ 0) {L : ℝ} (one : 1 ≤ L) (size : 2 ^ n = L ^ 4) :
    ((unif (Perm (Block n))).pr fun π => ∃ c, (8 / L) ^ 2 < (spectrum d π).mass c) ≤ 2 / L := by
  have pos : 0 < L := by linarith
  have each (c) : ((unif (Perm (Block n))).pr fun π => (8 / L) ^ 2 < (spectrum d π).mass c) ≤ 2 * (1 / L ^ 8) := by
    refine (Law.pr_mono _ fun π large => ?_).trans <| (pr_le_abs_sum_χ (θ := 4 * L ^ 3) (m := L ^ 4) nonzero
      (univ.filter (c ⬝ᵥ · = false)) ?_ (by positivity)).trans (mul_le_mul_of_nonneg_left (exp_neg_le pos ?_) zero_le_two)
    · rw [mass_spectrum, coefficient_eq nonzero, size, show 8 / L = 2 / L ^ 4 * (4 * L ^ 3) by field_simp; ring,
        mul_pow (2 / L ^ 4), mul_pow (2 / L ^ 4)] at large
      exact (le_abs_self _).trans (sq_le_sq.1 (lt_of_mul_lt_mul_left large (sq_nonneg _)).le)
    · rw [← size, ← card_block]
      exact Nat.cast_le.2 (card_le_univ _)
    · calc 8 * L ≤ 8 * L ^ 2 := by linarith [le_self_pow₀ one two_ne_zero]
        _ = _ := by field_simp; ring
  calc _ ≤ Fintype.card (Block n) * (2 * (1 / L ^ 8)) := Law.pr_exists_le_card_mul_const _ each
    _ = 2 / L ^ 4 := by rw [card_block, size]; field_simp
    _ ≤ 2 / L := div_le_div_of_nonneg_left zero_le_two pos (le_self_pow₀ one four_ne_zero)

/-- **The attack.** On `4 t` bits, take `t + 1` samples, and accept if they are linearly dependent. -/
theorem distinguishable_of_dependsOnForms (size : n = 4 * t) (nonzero : d ≠ 0) {μ : Law (Perm (Block n))}
    (few : ∀ π ∈ μ.support, DependsOnForms t d π) : Distinguishable forwardOracle (t + 1) (1 - 130 / 2 ^ t) μ := by
  have attack := ((samples_spectrum d).iid (fun _ => isUnitary_standardOracle _) (t + 1)).mono (mul_one _).le
  refine distinguishable_of_attack attack (¬LinearIndependent Bool ·) (fun π member => (few π member).pr_dependent) ?_
  calc _ ≤ 2 ^ (t + 1) * (8 / 2 ^ t) ^ 2 + (unif _).pr fun π => ∃ c, (8 / 2 ^ t) ^ 2 < (spectrum d π).mass c :=
        Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun π flat => pr_dependent_le (by simpa using flat)
    _ ≤ 2 ^ (t + 1) * (8 / 2 ^ t) ^ 2 + 2 / 2 ^ t :=
        add_le_add le_rfl (pr_not_flat_le nonzero (one_le_pow₀ one_le_two) (by rw [size, pow_mul']))
    _ = 130 / 2 ^ t := by rw [pow_succ]; field_simp; ring

end TwoWeak.Examples
