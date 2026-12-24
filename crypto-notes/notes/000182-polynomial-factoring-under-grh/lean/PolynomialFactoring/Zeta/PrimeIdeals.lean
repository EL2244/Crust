import PolynomialFactoring.Definitions
import PolynomialFactoring.Zeta.Continuation
import PolynomialFactoring.Zeta.Mangoldt

/-!
# The prime ideal theorem from a zero-free half-plane

Let `Z` be the continuation of `(s - 1) ζ(s)`, so that `-ζ'/ζ = 1/(s - 1) - Z'/Z`. By hypothesis `Z` has no zero
in a disc about `2` whose radius exceeds `1` by a fixed amount. The Taylor coefficients of `Z'/Z` at `2` therefore
decay geometrically, while those of `1/(s - 1)` are `±1`. The `k`th coefficient of `-ζ'/ζ` is a smooth count of the
prime ideals of norm about `eᵏ`.
-/

noncomputable section

namespace PolynomialFactoring

open Complex Metric NumberField Topology
open scoped Nat

/-- As a function of `n`, this is roughly a probability density that is concentrated around `eᵏ`. -/
def taylorWeight (k n : ℕ) : ℝ := Real.log n ^ k / k ! / n ^ 2

/-- The Taylor coefficients of a Dirichlet series at `2`. -/
theorem hasSum_mul_taylorWeight {f : ℕ → ℂ} (converges : LSeries.abscissaOfAbsConv f < (2 : ℂ).re) (k : ℕ) :
    HasSum (fun n => f n * taylorWeight k n) (iteratedDeriv k (LSeries f) 2 / ((-1) ^ k * k !)) := by
  have iterate (n : ℕ) : LSeries.logMul^[k] f n = log n ^ k * f n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ', mul_assoc]
  have summable : LSeriesSummable (LSeries.logMul^[k] f) 2 :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [LSeries.absicssaOfAbsConv_logPowMul])
  rw [LSeries_iteratedDeriv k converges, mul_div_mul_left _ _ (by simp)]
  refine (summable.hasSum.div_const (k ! : ℂ)).congr_fun fun n => ?_
  obtain rfl | ne := eq_or_ne n 0
  · simp [taylorWeight]
  · rw [LSeries.term_of_ne_zero ne, iterate, taylorWeight, cpow_two]
    push_cast
    ring

variable {Z : ℂ → ℂ} {B R ε δ : ℝ}

/-- A function with no zero in a disc has a logarithm there, and by the Borel–Carathéodory theorem an upper bound on the
function is enough to bound it. -/
theorem exists_bounded_log (hB : 0 < B) (hR : 0 < R) (hZ : DifferentiableOn ℂ Z (ball 0 R))
    (ne : ∀ s ∈ ball 0 R, Z s ≠ 0) (le : ∀ s ∈ ball 0 R, ‖Z s‖ ≤ Real.exp B * ‖Z 0‖) :
    ∃ g : ℂ → ℂ, ∀ s ∈ ball 0 R, HasDerivAt g (logDeriv Z s) s ∧ ‖g s‖ ≤ 2 * B * ‖s‖ / (R - ‖s‖) := by
  obtain ⟨g, zero, hg⟩ : ∃ g : ℂ → ℂ, g 0 = 0 ∧ ∀ s ∈ ball 0 R, HasDerivAt g (logDeriv Z s) s :=
    ((hZ.deriv isOpen_ball).div hZ ne).isExactOn_ball.with_val_at 0 0
  have smooth : DifferentiableOn ℂ g (ball 0 R) := fun s hs => (hg s hs).differentiableAt.differentiableWithinAt
  obtain ⟨a, ha, eq⟩ := (logDeriv_eqOn_iff hZ smooth.cexp isOpen_ball (convex_ball 0 R).isPreconnected
    (fun _ _ => exp_ne_zero _) ne).1 fun s hs => by simp [logDeriv_apply, (hg s hs).cexp.deriv]
  refine ⟨g, fun s hs => ⟨hg s hs, borelCaratheodory_zero hB smooth (fun t ht => ?_) hR hs zero⟩⟩
  simpa [eq ht, eq (mem_ball_self hR), zero, norm_exp, mul_comm, ha] using le t ht

/-- Cauchy's estimate for that logarithm, on the circle of radius `1 + 2ε`. -/
theorem norm_iteratedDeriv_logDeriv_le (hB : 0 < B) (hε : 0 < ε) (small : ε ≤ 1)
    (hZ : DifferentiableOn ℂ Z (ball 0 (1 + 3 * ε))) (ne : ∀ s ∈ ball 0 (1 + 3 * ε), Z s ≠ 0)
    (le : ∀ s ∈ ball 0 (1 + 3 * ε), ‖Z s‖ ≤ Real.exp B * ‖Z 0‖) (k : ℕ) :
    ‖iteratedDeriv k (logDeriv Z) 0‖ ≤ 2 / ε ^ 2 * B * ((1 + ε) / (1 + 2 * ε)) ^ k * k ! := by
  obtain ⟨g, hg⟩ := exists_bounded_log hB (by positivity) hZ ne le
  have inside : closedBall (0 : ℂ) (1 + 2 * ε) ⊆ ball 0 (1 + 3 * ε) := closedBall_subset_ball (by linarith)
  have near : deriv g =ᶠ[𝓝 0] logDeriv Z :=
    Filter.eventually_of_mem (ball_mem_nhds 0 (by positivity)) fun s hs => (hg s hs).1.deriv
  have bernoulli := one_add_mul_le_pow (a := ε) (by linarith) k
  rw [← near.iteratedDeriv_eq, ← iteratedDeriv_succ']
  calc _ ≤ (k + 1)! * (2 * B * (1 + 2 * ε) / ε) / (1 + 2 * ε) ^ (k + 1) :=
        norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (by positivity)
          (DifferentiableOn.diffContOnCl_ball (fun s hs => (hg s hs).1.differentiableAt.differentiableWithinAt) inside)
          fun s hs => (hg s (inside (sphere_subset_closedBall hs))).2.trans_eq
            (by rw [mem_sphere_zero_iff_norm.1 hs]; congr 1; ring)
    _ = 2 / ε ^ 2 * B * ((k + 1) * ε / (1 + 2 * ε) ^ k) * k ! := by
        rw [Nat.factorial_succ, pow_succ _ k]
        push_cast
        field_simp
    _ ≤ 2 / ε ^ 2 * B * ((1 + ε) ^ k / (1 + 2 * ε) ^ k) * k ! := by
        gcongr
        linarith
    _ = _ := by rw [← div_pow]

variable {K : Type} [Field K] [NumberField K] {s : ℂ}

theorem GRH.zeroFreeHalfPlane (grh : GRH) : ZeroFreeHalfPlane :=
  ⟨1 / 2, one_half_pos, fun K _ _ ζ hζ agrees s pos ne zero => (grh K ζ hζ agrees s pos ne zero).trans_le (by norm_num)⟩

/-- The hypothesis, in terms of `Z`. At `s = 1` the class number formula takes its place. -/
theorem continuation_ne_zero (free : ∀ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ {s | 0 < s.re ∧ s ≠ 1} →
      (∀ s, 1 < s.re → ζ s = dedekindZeta K s) → ∀ s, 0 < s.re → s ≠ 1 → ζ s = 0 → s.re ≤ 1 - δ)
    (hZ : DifferentiableOn ℂ Z {s | 0 < s.re}) (agrees : ∀ s, 1 < s.re → Z s = (s - 1) * dedekindZeta K s)
    (pos : 0 < s.re) (right : 1 - δ < s.re) : Z s ≠ 0 := fun zero => by
  obtain rfl | ne := eq_or_ne s 1
  · have continuous : ContinuousAt (fun x : ℝ => Z x) 1 :=
      (hZ.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))).comp
        continuous_ofReal.continuousAt
    have := tendsto_nhds_unique_of_eventuallyEq continuous.continuousWithinAt.tendsto
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) (eventually_nhdsWithin_of_forall fun x hx => agrees x hx)
    exact dedekindZeta_residue_ne_zero K (by simpa [zero] using this.symm)
  · refine right.not_ge (free (fun s => Z s / (s - 1)) ?_ (fun s hs => ?_) s pos ne (by simp [zero]))
    · exact (hZ.mono fun _ h => h.1).div (by fun_prop) fun _ h => sub_ne_zero.2 h.2
    · rw [agrees s hs, mul_div_cancel_left₀ _ (sub_ne_zero.2 (by rintro rfl; simp at hs))]

theorem logDeriv_continuation (agrees : ∀ s, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) (hs : 1 < s.re)
    (ne : Z s ≠ 0) : logDeriv Z s = (s - 1)⁻¹ - LSeries (fun n => mangoldt K n) s := by
  have near : Z =ᶠ[𝓝 s] fun s => (s - 1) * dedekindZeta K s :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs) agrees
  obtain ⟨pole, zeta⟩ := mul_ne_zero_iff.1 (agrees s hs ▸ ne)
  rw [logDeriv_apply, near.deriv_eq, (((hasDerivAt_id' s).sub_const 1).fun_mul (hasDerivAt_dedekindZeta hs)).deriv,
    agrees s hs]
  field_simp
  ring

/-- **The prime ideal theorem,** in a smooth form, with an error that is polynomial in the size of the field. -/
theorem ZeroFreeHalfPlane.prime_ideal_theorem (free : ZeroFreeHalfPlane) :
    ∃ (c : ℕ) (A θ : ℝ), 0 ≤ A ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ (K : Type) [Field K] [NumberField K] (k : ℕ), ∃ total : ℝ,
      HasSum (fun n => mangoldt K n * taylorWeight k n) total ∧ |total - 1| ≤ A * fieldSize K ^ c * θ ^ k := by
  obtain ⟨δ, hδ, free⟩ := free
  obtain ⟨ε, hε, le_δ, le_half⟩ : ∃ ε > (0 : ℝ), 3 * ε ≤ δ ∧ 3 * ε ≤ 1 / 2 :=
    ⟨min δ (1 / 2) / 3, by positivity, by linarith [min_le_left δ (1 / 2)], by linarith [min_le_right δ (1 / 2)]⟩
  obtain ⟨c, continuation⟩ := exists_continuation
  refine ⟨c, 2 / ε ^ 2, (1 + ε) / (1 + 2 * ε), by positivity, by positivity,
    (div_lt_one (by positivity)).2 (by linarith), fun K _ _ k => ?_⟩
  obtain ⟨Z, hZ, agrees, le⟩ := continuation K
  have ne {s : ℂ} (hs : 1 - 3 * ε < s.re) : Z s ≠ 0 :=
    continuation_ne_zero (free K) hZ agrees (by linarith) (by linarith)
  have right (s : ℂ) (hs : s ∈ ball 0 (1 + 3 * ε)) : 1 - 3 * ε < (2 + s).re := by
    rw [add_re, re_ofNat]
    linarith [neg_abs_le s.re, abs_re_le_norm s, mem_ball_zero_iff.1 hs]
  -- The Taylor coefficients of `Z'/Z` are small,
  have small : ‖iteratedDeriv k (logDeriv Z) 2‖ ≤
      2 / ε ^ 2 * fieldSize K ^ c * ((1 + ε) / (1 + 2 * ε)) ^ k * k ! := by
    have shift : (logDeriv fun s => Z (2 + s)) = fun s => logDeriv Z (2 + s) := by
      ext s
      rw [logDeriv_apply, logDeriv_apply, deriv_comp_const_add]
    simpa only [shift, iteratedDeriv_comp_const_add, add_zero] using
      norm_iteratedDeriv_logDeriv_le (Z := fun s => Z (2 + s)) (pow_pos (two_pos.trans_le (two_le_fieldSize K)) c)
        hε (by linarith) (hZ.comp (by fun_prop) fun s hs => lt_trans (by linarith) (right s hs))
        (fun s hs => ne (right s hs))
        (fun s hs => by simpa using le (2 + s) (by simpa using ball_subset_ball (by linarith) hs)) k
  generalize 2 / ε ^ 2 * fieldSize K ^ c * ((1 + ε) / (1 + 2 * ε)) ^ k = error at small ⊢
  -- and they are the differences between those of `1/(s - 1)` and `-ζ'/ζ`.
  have converges := abscissa_mangoldt_lt (K := K) (s := 2) (by simp)
  have near : logDeriv Z =ᶠ[𝓝 2] (fun s => (1 * s - 1)⁻¹) - LSeries fun n => mangoldt K n :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))
      fun s (hs : 1 < s.re) => by simpa using logDeriv_continuation agrees hs (ne (by linarith))
  rw [near.iteratedDeriv_eq, iteratedDeriv_sub (by fun_prop (disch := norm_num))
    (LSeries_analyticOnNhd _ 2 converges).contDiffAt, iteratedDeriv_eq_iterate, iter_deriv_inv_linear_sub] at small
  have sum := hasSum_re (hasSum_mul_taylorWeight converges k)
  simp only [← ofReal_mul, ofReal_re] at sum
  refine ⟨_, sum, ?_⟩
  rw [← one_re, ← sub_re, div_sub_one (by simp [Nat.factorial_ne_zero])]
  grw [abs_re_le_norm]
  norm_num at small
  simpa [div_le_iff₀, Nat.factorial_pos, norm_sub_rev] using small

end PolynomialFactoring
