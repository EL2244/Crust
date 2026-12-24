import AdviceCollisions.Mean.ExpSeries
import CollisionMemory.Surroundings.TinySettings

/-!
# Tiny settings `α` and `β` are as good as zero (Lemma 6.10, Steps 3 and 4)

The squared norm of a Poisson product is a sum of exponentials `exp Φ`, one for every four characters. When the settings `β` and `α`
are tiny, `Φ` is close to its limit `Φ₀`. We measure the difference as a `Multiplier`, which plays the part of the paper's `ℓ¹`
norm: it bounds the factor by which multiplying by a function can raise the largest pairing with a member of `tests`.

The memory paper has one size of cluster. For a very large cluster no setting is tiny, so we repeat its estimate and keep the
exponential factors: a cluster of size `m` contributes at most `exp (m / 5)`. In place of Schwarz's lemma we expand to second order.
-/

noncomputable section
namespace AdviceCollisions
open Finset ComplexConjugate CollisionMemory CollisionMemory.Surroundings
variable {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] {tests : Set (Q → ℂ)} {θ θ' β α β' α' : ℂ} {ε ρ τ K : ℝ}

theorem multiplier_exp_tail {φ : Q → ℂ} {c : ℝ} (h : Multiplier tests φ c) (n : ℕ) :
    Multiplier tests (fun a => Complex.exp (φ a) - ∑ m ∈ range n, φ a ^ m / m.factorial) (c ^ n * Real.exp c) := by
  have tail := Complex.norm_exp_sub_sum_le_norm_mul_exp c n
  rw [Complex.norm_of_nonneg h.nonneg] at tail
  refine (h.exp_tail n).mono ((le_abs_self _).trans (Eq.trans_le ?_ tail))
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rfl

/-- The exponent `Φ` is a combination of sixteen values of `exp (q + r)`, with coefficients as large as `ε⁻⁴`. Here `q` has order
`ε²` and `r` has order `ε³`. The first terms of the exponential series give `Φ₀`, and the rest has a spare factor `ε`. -/
theorem multiplier_remainder {q r : Q → ℂ → ℂ → ℂ → ℂ → ℂ} (pos : 0 < ε) (ε_le : ε ≤ ρ) (K_nonneg : 0 ≤ K) (hθ : ‖θ‖ = ρ)
    (hθ' : ‖θ'‖ = ρ) (hβ : ‖β‖ = ε) (hα : ‖α‖ = ε) (hβ' : ‖β'‖ = ε) (hα' : ‖α'‖ = ε)
    (terms : ∀ {x₁ x₂ x₃ x₄ : ℂ}, ‖x₁‖ ≤ ε → ‖x₂‖ ≤ ε → ‖x₃‖ ≤ ε → ‖x₄‖ ≤ ε →
      Multiplier tests (fun a => q a x₁ x₂ x₃ x₄) (10 * (ε * ε * K)) ∧
      Multiplier tests (fun a => r a x₁ x₂ x₃ x₄) (5 * (ε * ε / ρ * ε * K))) :
    Multiplier tests (fun a =>
      (combine θ θ' β α β' α' fun x₁ x₂ x₃ x₄ => Complex.exp (q a x₁ x₂ x₃ x₄ + r a x₁ x₂ x₃ x₄)) -
        ((combine θ θ' β α β' α' fun x₁ x₂ x₃ x₄ => q a x₁ x₂ x₃ x₄ + r a x₁ x₂ x₃ x₄) +
          θ * θ' * mixedDifference β α fun x₁ x₂ => mixedDifference β' α' fun x₃ x₄ => q a x₁ x₂ x₃ x₄ ^ 2 / 2))
      ((7200 * ε + 8400 * ρ + 54000 * ρ ^ 2 * (ε * K)) * (ε * K ^ 2) * Real.exp (15 * (ε * ε * K))) := by
  have ρ_pos := pos.trans_le ε_le
  have ratio : ε * ε / ρ * ε * K ≤ ε * ε * K := by
    have : ε * ε / ρ ≤ ε := (div_le_iff₀ ρ_pos).2 (mul_le_mul_of_nonneg_left ε_le pos.le)
    gcongr
  obtain ⟨R, hR⟩ : ∃ R : Q → ℂ → ℂ → ℂ → ℂ → ℂ, ∀ a x₁ x₂ x₃ x₄, Complex.exp (q a x₁ x₂ x₃ x₄ + r a x₁ x₂ x₃ x₄) =
      R a x₁ x₂ x₃ x₄ + (1 + (q a x₁ x₂ x₃ x₄ + r a x₁ x₂ x₃ x₄)) := ⟨_, fun _ _ _ _ _ => (sub_add_cancel _ _).symm⟩
  -- The remainder `R` has order `ε⁴`, and `R - q² / 2` has order `ε⁵`.
  have orders (x₁ x₂ : ℂ) (n₁ : ‖x₁‖ ≤ ε) (n₂ : ‖x₂‖ ≤ ε) (x₃ x₄ : ℂ) (n₃ : ‖x₃‖ ≤ ε) (n₄ : ‖x₄‖ ≤ ε) :
      Multiplier tests (fun a => R a x₁ x₂ x₃ x₄) ((15 * (ε * ε * K)) ^ 2 * Real.exp (15 * (ε * ε * K))) ∧
      Multiplier tests (fun a => R a x₁ x₂ x₃ x₄ - q a x₁ x₂ x₃ x₄ ^ 2 / 2)
        (((15 * (ε * ε * K)) ^ 3 + 5 * (ε * ε / ρ * ε * K) * (15 * (ε * ε * K))) * Real.exp (15 * (ε * ε * K))) := by
    obtain ⟨hq, hr⟩ := terms n₁ n₂ n₃ n₄
    have whole := (hq.add hr).mono (c' := 15 * (ε * ε * K)) (by linarith)
    have cross := hr.mul <|
      (hq.add (hr.const_mul (z := 2⁻¹) (c' := 1) (by norm_num))).mono (c' := 15 * (ε * ε * K)) (by linarith)
    rw [add_mul]
    refine ⟨(multiplier_exp_tail whole 2).congr fun a => ?_, ((multiplier_exp_tail whole 3).add
      (cross.mono (le_mul_of_one_le_right cross.nonneg (Real.one_le_exp whole.nonneg)))).congr fun a => ?_⟩
    all_goals
      simp only [hR, sum_range_succ, sum_range_zero, Nat.factorial]
      push_cast
      ring
  have second x₁ x₂ n₁ n₂ := multiplier_corners pos hβ' hα' fun x₃ x₄ n₃ n₄ => (orders x₁ x₂ n₁ n₂ x₃ x₄ n₃ n₄).1
  have third x₁ x₂ n₁ n₂ := multiplier_corners pos hβ' hα' fun x₃ x₄ n₃ n₄ => (orders x₁ x₂ n₁ n₂ x₃ x₄ n₃ n₄).2
  have zero : ‖(0 : ℂ)‖ ≤ ε := by simpa using pos.le
  have scalars := (multiplier_corners pos hβ hα fun x₁ x₂ n₁ n₂ => (orders x₁ x₂ n₁ n₂ 0 0 zero zero).1).2.2.add
    (second 0 0 zero zero).2.2
  have first := (multiplier_corners pos hβ hα fun x₁ x₂ n₁ n₂ =>
    (second x₁ x₂ n₁ n₂).1.add ((second x₁ x₂ n₁ n₂).2.1.const_mul hθ'.le)).1
  have mixed := (multiplier_corners pos hβ hα fun x₁ x₂ n₁ n₂ =>
    (second x₁ x₂ n₁ n₂).1.add ((third x₁ x₂ n₁ n₂).2.1.const_mul hθ'.le)).2.1.const_mul hθ.le
  refine (((scalars.add first).add mixed).congr fun a => ?_).mono (le_of_eq ?_)
  · simp only [hR, combine, scalarPart, vectorPart, firstDifferences, mixedDifference]
    ring
  · generalize Real.exp (15 * (ε * ε * K)) = growth
    field_simp
    ring

/-- That bound, when all settings are multiplied by `τ`. -/
theorem remainder_le_exp (pos : 0 < ε) (ε_le : ε ≤ ρ) (ρ_le : ρ ≤ 1) {K : ℕ} (tiny : ε * K ^ 2 ≤ 1 / 10 ^ 5) (τ : ℝ) :
    (7200 * (τ * ε) + 8400 * (τ * ρ) + 54000 * (τ * ρ) ^ 2 * (τ * ε * K)) * (τ * ε * K ^ 2) *
      Real.exp (15 * (τ * ε * (τ * ε) * K)) ≤ Real.exp (τ ^ 2 / 5) := by
  have ρ_pos := pos.trans_le ε_le
  have ε_le_one := ε_le.trans ρ_le
  have K_le : (K : ℝ) ≤ K ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero K
  calc _ = (7200 * ε + 8400 * ρ + 54000 * ρ ^ 2 * (τ ^ 2 * ε * K)) * (τ ^ 2 * ε * K ^ 2) *
          Real.exp (15 * ε * (τ ^ 2 * ε * K)) := congrArg₂ (· * Real.exp ·) (by ring) (by ring)
    _ ≤ (7200 * 1 + 8400 * 1 + 54000 * 1 ^ 2 * (τ ^ 2 * ε * K ^ 2)) * (τ ^ 2 * ε * K ^ 2) *
          Real.exp (15 * 1 * (τ ^ 2 * ε * K ^ 2)) := by gcongr
    _ ≤ Real.exp (15600 * (τ ^ 2 * ε * K ^ 2)) * Real.exp (15 * 1 * (τ ^ 2 * ε * K ^ 2)) :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [sq_nonneg (τ ^ 2 * ε * K ^ 2)])
          (Real.quadratic_le_exp_of_nonneg (by positivity))) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left tiny (sq_nonneg τ), sq_nonneg τ]

/-- **The clusters of size `τ²` contribute at most `exp (τ² / 5)` to `Φ - Φ₀`.** The sets `Aᵢ` are the positions at which the four
characters are exposed to the value of these clusters. -/
theorem multiplier_cluster {A₁ A₂ A₃ A₄ : Q → Finset X} (h₁ : Indicators tests A₁ 2) (h₂ : Indicators tests A₂ 2)
    (h₃ : Indicators tests A₃ 2) (h₄ : Indicators tests A₄ 2) (τ_pos : 0 < τ) (ε_pos : 0 < ε) (hβ : ‖β‖ = ε) (hα : ‖α‖ = ε)
    (ε_le : ε ≤ ‖θ‖) (θ_le : ‖θ‖ ≤ 1) (tiny : ε * (10 ^ 8 * Fintype.card X ^ 2) ≤ 1) :
    Multiplier tests (fun a =>
      productExponent (τ * θ) (conj (τ * θ)) (τ * β) (τ * α) (conj (τ * β)) (conj (τ * α)) (A₁ a) (A₂ a) (A₃ a) (A₄ a) -
        (-((A₁ a ∪ A₂ a ∪ A₃ a ∪ A₄ a).card : ℂ) + τ * θ * conj (τ * θ) * pairings (A₁ a) (A₂ a) (A₃ a) (A₄ a)))
      (Real.exp (τ ^ 2 / 5)) := by
  have scaled {x : ℂ} {r : ℝ} (hx : ‖x‖ = r) : ‖τ * x‖ = τ * r := by rw [norm_mul, Complex.norm_of_nonneg τ_pos.le, hx]
  have scaled' {x : ℂ} {r : ℝ} (hx : ‖x‖ = r) : ‖conj (τ * x)‖ = τ * r := (Complex.norm_conj _).trans (scaled hx)
  have ne {x : ℂ} (hx : ε ≤ ‖x‖) : τ * x ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 τ_pos.ne') (norm_pos_iff.1 (ε_pos.trans_le hx))
  have ne' {x : ℂ} (hx : ε ≤ ‖x‖) : conj (τ * x) ≠ 0 := (map_ne_zero _).2 (ne hx)
  have pos := mul_pos τ_pos ε_pos
  have le := mul_le_mul_of_nonneg_left ε_le τ_pos.le
  refine ((multiplier_remainder (q := fun a => quadratic (A₁ a) (A₂ a) (A₃ a) (A₄ a))
    (r := fun a => higher (τ * θ) (conj (τ * θ)) (A₁ a) (A₂ a) (A₃ a) (A₄ a)) pos le (Nat.cast_nonneg (Fintype.card X * 16))
    (scaled rfl) (scaled' rfl) (scaled hβ) (scaled hα) (scaled' hβ) (scaled' hα)
    (multiplier_terms h₁ h₂ h₃ h₄ one_le_two (by norm_num) pos le (scaled rfl) (scaled' rfl))).congr fun a => ?_).mono
    (remainder_le_exp ε_pos ε_le θ_le (by push_cast; linarith) τ)
  rw [combine_linear (ne ε_le) (ne' ε_le) (ne hβ.ge) (ne hα.ge) (ne' hβ.ge) (ne' hα.ge),
    mixedDifference_square (ne hβ.ge) (ne hα.ge) (ne' hβ.ge) (ne' hα.ge), productExponent]

end AdviceCollisions
