import AndGates.Monomial.CubeRoot
import AndGates.Monomial.Isolation
import AndGates.Monomial.OddLength
import AndGates.Monomial.Outputs
import AndGates.Monomial.PrimeLength
import AndGates.TwoInputs

/-!
# A single monomial (Section 3)

The function `Tr(α x ^ (2 ^ (r + 1) - 1))` is a directional disperser, and so it needs many AND gates.

1. `Moore`: if one of its derivatives is constant on a subspace, then a form `M_(r,β)` vanishes on a subspace that has at
   most one dimension fewer.
2. `Conjugates` and `Isolation`: this form is a sum of `n` determinants, one for each window of `r` conjugates. It does not
   vanish if, after extending the scalars, all windows but one can be killed by runs of zeros.
3. `Windows`, `OddLength` and `PrimeLength`: such runs exist when `n` is odd and `r` is 3 or 4, and when `n` is prime.
4. Theorem 1.2 counts the gates for one output, and `Outputs` extends the count to all of them.
-/

namespace AndGates

open Module
open scoped fwdDiff

namespace Monomial

variable {n r k : ℕ}

/-! ## The form does not vanish on a large subspace -/

/-- In the field with `2 ^ n` elements, no form `M_(r,β)` with `β ≠ 0` is identically zero on a subspace of
dimension `k` or more. -/
def FormsNonzero (n r k : ℕ) : Prop :=
  ∀ (L : BinaryField n) (V : Submodule 𝔽₂ L), k ≤ finrank 𝔽₂ V →
    ∀ β ≠ 0, ∃ a : Fin r → L, (∀ i, a i ∈ V) ∧ mooreForm β a ≠ 0

/-- **Theorem 3.3(i).** -/
theorem formsNonzero_three (odd : Odd n) (large : 2 * n + 13 ≤ 5 * k) : FormsNonzero n 3 k :=
  fun _ _ dim _ => ((isGabidulin_extension dim).isolable_three odd large).exists_mooreForm_ne_zero

/-- **Theorem 3.3(ii).** -/
theorem formsNonzero_four (odd : Odd n) (large : n + 11 ≤ 3 * k) (proper : k < n) : FormsNonzero n 4 k :=
  fun _ _ dim _ => ((isGabidulin_extension dim).isolable_four odd large proper).exists_mooreForm_ne_zero

/-- **Theorem 3.3(iii).** The last two hypotheses say that `k ≥ r + 2n/r` and `k ≥ 2 √(n (r - 1))`. -/
theorem formsNonzero_of_prime (prime : n.Prime) (hr : 2 ≤ r) (proper : k < n) (long : r ^ 2 + 2 * n ≤ r * k)
    (wide : 4 * n * (r - 1) ≤ k ^ 2) : FormsNonzero n r k :=
  fun _ _ dim _ => ((isGabidulin_extension dim).isolable_of_prime prime hr proper long wide).exists_mooreForm_ne_zero

/-! ## Counting the gates -/

/-- If the forms of degree `r` are nonzero in dimension `k`, the monomials of degree `r + 1` are directional dispersers
for dimension `k + 1`. -/
theorem FormsNonzero.disperser (h : FormsNonzero n r k) (hr : r ≠ 0) {L : BinaryField n} {α : L} (hα : α ≠ 0) :
    IsDirectionalDisperser (k + 1) (L.traceMonomial α (2 ^ (r + 1) - 1)) := by
  refine .of_not_constant fun d hd x U dim constant => ?_
  -- The substitution `a ↦ a ^ 2 + d a` is linear, and its kernel is `{0, d}`.
  let φ : Vec n →ₗ[𝔽₂] L := (σ.toLinearMap + .mulLeft 𝔽₂ (L.ofBits d)) ∘ₗ L.ofBits.toLinearMap
  have kernel (a : Vec n) (zero : L.ofBits a ^ 2 + L.ofBits d * L.ofBits a = 0) : a = 0 ∨ a = d := by
    rw [sq, ← add_mul, ← CharTwo.sub_eq_add] at zero
    simpa [sub_eq_zero, or_comm] using zero
  obtain ⟨a', mem, nonzero⟩ := h L (U.map φ) (by have := finrank_le_of_two_to_one φ d kernel U; omega)
    (α * L.ofBits d) (by simp [hα, hd])
  choose a mem eq using mem
  obtain rfl : (fun i => L.ofBits (a i) ^ 2 + L.ofBits d * L.ofBits (a i)) = a' := funext eq
  -- The value of the form is a sum of the constant derivative over a cube, which has an even number of points.
  rw [← iteratedDifference_fwdDiff_monomial α _ _ (L.ofBits x), iteratedDifference_eq_sum] at nonzero
  refine nonzero (.trans (Finset.sum_congr (g := fun _ => Δ_[d] (L.traceMonomial α (2 ^ (r + 1) - 1)) x) rfl fun s _ => ?_)
    (by simp [CharTwo.two_eq_zero, hr]))
  rw [← constant _ (U.sum_mem (t := .univ) fun i _ => U.smul_mem (s i) (mem i))]
  simp only [fwdDiff, BinaryField.traceMonomial, map_add, map_sum, map_smul]

/-- If the forms are nonzero in dimension `k`, Theorem 1.2 counts the gates, for one output and for all of them. -/
theorem FormsNonzero.gates (h : FormsNonzero n r k) (hr : r ≠ 0) (odd : Odd n) (proper : k < n) {A : ℝ}
    (hA : A ≤ (3 * n - 1) / 2 - k) : PowerNeeds n (2 ^ (r + 1) - 1) A := by
  have ⟨trace, bit, map⟩ : PowerNeeds n (2 ^ (r + 1) - 1) ((3 * n - 1) / 2 - k) := by
    refine powerNeeds_of_trace ?_ fun L α hα => ?_
    · have : (2 * k + 2 : ℝ) ≤ 3 * n := by norm_cast; omega
      linarith
    · have count := (h.disperser hr hα).gates proper
      have := Nat.odd_iff.1 odd
      have : (3 * n : ℝ) ≤ 2 * (MC (L.traceMonomial α (2 ^ (r + 1) - 1)) + k) + 1 := by norm_cast; omega
      linarith
  exact ⟨fun L α hα => hA.trans (trace L α hα), fun L i => hA.trans (bit L i), fun L => by linarith [map L]⟩

/-- The three cases together. -/
theorem formsNonzero_of_largeEnough (h : LargeEnough n r k) : FormsNonzero n r k ∧ r ≠ 0 ∧ Odd n := by
  obtain ⟨proper, ⟨odd, rfl, large⟩ | ⟨odd, rfl, large⟩ | ⟨prime, hr, long, wide⟩⟩ := h
  · exact ⟨formsNonzero_three odd large, by decide, odd⟩
  · exact ⟨formsNonzero_four odd large proper, by decide, odd⟩
  have two : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have long : r ^ 2 + 2 * n ≤ r * k := by
    have := mul_le_mul_of_nonneg_left long (show (0 : ℝ) ≤ r by linarith)
    rw [mul_add, mul_div_cancel₀ _ (show (r : ℝ) ≠ 0 by linarith), ← sq] at this
    exact_mod_cast this
  have wide : 4 * n * (r - 1) ≤ k ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) wide 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg n.cast_nonneg (by linarith))] at this
    rw [← Nat.cast_le (α := ℝ)]
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
    linarith
  refine ⟨formsNonzero_of_prime prime hr proper long wide, by omega, prime.odd_of_ne_two ?_⟩
  rintro rfl
  nlinarith

end Monomial

open Monomial

/-- **Theorem 3.3.** -/
theorem moore_form_nonzero : MooreFormNonzero :=
  fun _ _ _ h L V dim β hβ => (formsNonzero_of_largeEnough h).1 L V dim.ge β hβ

/-- **Corollary 3.4.** -/
theorem monomial_count : MonomialCount := fun _ _ _ h =>
  have ⟨forms, hr, odd⟩ := formsNonzero_of_largeEnough h
  forms.gates hr odd h.1 le_rfl

/-! ## The three bounds -/

/-- **Theorem 3.1(i).** -/
theorem degree_four : DegreeFour := by
  intro n odd large
  obtain ⟨k, low, high⟩ : ∃ k, 2 * n + 13 ≤ 5 * k ∧ 5 * k ≤ 2 * n + 17 := ⟨(2 * n + 17) / 5, by omega⟩
  have : (5 * k : ℝ) ≤ 2 * n + 17 := by exact_mod_cast high
  exact (formsNonzero_three odd low).gates (by decide) odd (by omega) (by linarith)

/-- **Theorem 3.1(ii).** -/
theorem degree_five : DegreeFive := by
  intro n odd large
  obtain ⟨k, low, high⟩ : ∃ k, n + 11 ≤ 3 * k ∧ 3 * k ≤ n + 13 := ⟨(n + 13) / 3, by omega⟩
  have : (3 * k : ℝ) ≤ n + 13 := by exact_mod_cast high
  exact (formsNonzero_four odd low (by omega)).gates (by decide) odd (by omega) (by linarith)

/-- **Theorem 3.1(iii).** -/
theorem growing_degree : GrowingDegree := by
  intro n prime large
  obtain ⟨hr, k, proper, long, wide, small⟩ := exists_dimension large rfl
  exact (formsNonzero_of_prime prime hr proper long wide).gates (by omega) (prime.odd_of_ne_two (by omega)) proper
    (by linarith)

/-- The two examples of Section 3. -/
theorem monomial_examples : MonomialExamples :=
  have first : FormsNonzero 31 4 14 := formsNonzero_four (by decide) (by decide) (by decide)
  have second : FormsNonzero 1009 11 201 :=
    formsNonzero_of_prime (by norm_num) (by decide) (by decide) (by decide) (by decide)
  ⟨first.gates (by decide) (by decide) (by decide) (by norm_num),
    second.gates (by decide) (by decide) (by decide) (by norm_num)⟩

end AndGates
