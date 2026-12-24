import Mathlib

/-! # The series of the zeta function converges for `1 < s.re` -/

namespace PolynomialFactoring

open Filter Ideal NumberField

variable (K : Type) [Field K] [NumberField K] {s : ℂ} {σ τ : ℝ}

/-- The number of ideals of norm `n`. -/
noncomputable def idealCount (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

theorem lseriesSummable_idealCount (hs : 1 < s.re) : LSeriesSummable (fun n => idealCount K n) s := by
  -- A divergent series has the sum `0` by convention, which the class number formula rules out just above `1`.
  obtain ⟨σ, ne, -, lt⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and (Ioo_mem_nhdsGT hs)).exists
  refine LSeriesSummable.of_re_le_re (s := σ) lt.le ?_
  exact by_contra fun h => right_ne_zero_of_mul ne (LSeries.eq_zero_of_not_LSeriesSummable _ _ h)

theorem abscissa_idealCount_lt (hs : 1 < s.re) : LSeries.abscissaOfAbsConv (fun n => idealCount K n) < s.re :=
  (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy =>
    lseriesSummable_idealCount K (s := y) hy).trans_lt (mod_cast hs)

theorem differentiableOn_dedekindZeta : DifferentiableOn ℂ (dedekindZeta K) {s | 1 < s.re} :=
  (LSeries_differentiableOn _).mono fun _ => abscissa_idealCount_lt K

/-- On the real axis the series has positive terms. -/
theorem hasSum_dedekindZeta_ofReal (hσ : 1 < σ) :
    HasSum (fun n : ℕ => idealCount K n / (n : ℝ) ^ σ) ‖dedekindZeta K σ‖ ∧ ‖dedekindZeta K σ‖ = dedekindZeta K σ := by
  have sum : HasSum (fun n : ℕ => ((idealCount K n / (n : ℝ) ^ σ : ℝ) : ℂ)) (dedekindZeta K σ) :=
    (lseriesSummable_idealCount K (s := σ) hσ).hasSum.congr_fun fun n => by
      simp [LSeries.term_of_ne_zero' (Complex.ofReal_ne_zero.2 (one_pos.trans hσ).ne'), Complex.ofReal_cpow]
  have real := (Complex.summable_ofReal.1 sum.summable).hasSum
  rw [sum.unique (Complex.hasSum_ofReal.2 real), Complex.norm_of_nonneg (tsum_nonneg fun _ => by positivity)]
  exact ⟨real, rfl⟩

theorem norm_dedekindZeta_anti (hσ : 1 < σ) (le : σ ≤ τ) : ‖dedekindZeta K τ‖ ≤ ‖dedekindZeta K σ‖ := by
  refine hasSum_le (fun n => ?_) (hasSum_dedekindZeta_ofReal K (hσ.trans_le le)).1 (hasSum_dedekindZeta_ofReal K hσ).1
  obtain rfl | pos := n.eq_zero_or_pos
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  · gcongr
    exact Nat.one_le_cast.2 pos

/-- The series as a sum over ideals. -/
theorem tsum_inv_absNorm_rpow (hσ : 1 < σ) :
    ∑' I : Ideal (𝓞 K), ENNReal.ofReal ((absNorm I : ℝ) ^ σ)⁻¹ = .ofReal ‖dedekindZeta K σ‖ := by
  have sum := (hasSum_dedekindZeta_ofReal K hσ).1
  rw [← sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) sum.summable,
    ← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => absNorm I).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := finite_setOfPred_absNorm_eq n
  have norm (I : {I : Ideal (𝓞 K) // absNorm I = n}) := I.2
  simp only [Equiv.sigmaFiberEquiv_apply, norm]
  rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp [idealCount]

end PolynomialFactoring
