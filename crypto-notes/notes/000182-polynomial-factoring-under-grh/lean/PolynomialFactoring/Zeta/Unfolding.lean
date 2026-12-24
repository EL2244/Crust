import PolynomialFactoring.Zeta.Cone
import PolynomialFactoring.Zeta.GammaFactor
import PolynomialFactoring.Zeta.Series

/-!
# Hecke's integral

The completed zeta function is a sum, over the ideal classes, of Mellin transforms of theta series. Integrate the theta
series of `J` term by term over the fundamental cone. The terms of the generators of one principal ideal `I * J` join
into an integral over all of Minkowski space, which is the Gamma factor times the term of `I` in the zeta function.

Only real exponents are considered, so that all terms are positive and may be summed in any order.
-/

noncomputable section

namespace PolynomialFactoring

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.Units
open Ideal (absNorm span)
open scoped Classical ENNReal nonZeroDivisors Real

variable {K : Type} [Field K] [NumberField K] {I J : Ideal (𝓞 K)} {x : mixedSpace K} {σ : ℝ}

/-- An ideal in a given class. -/
def idealOfClass (C : ClassGroup (𝓞 K)) : Ideal (𝓞 K) := (Function.surjInv ClassGroup.mk0_surjective C).1

theorem idealOfClass_ne_bot (C : ClassGroup (𝓞 K)) : idealOfClass C ≠ ⊥ := nonZeroDivisors.coe_ne_zero _

theorem existsUnique_class (hI : I ≠ ⊥) : ∃! C : ClassGroup (𝓞 K), (I * idealOfClass C).IsPrincipal := by
  let I' : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  have (C : ClassGroup (𝓞 K)) : (I * idealOfClass C).IsPrincipal ↔ C = (ClassGroup.mk0 I')⁻¹ := by
    refine (ClassGroup.mk0_eq_one_iff (I' * Function.surjInv ClassGroup.mk0_surjective C).2).symm.trans ?_
    rw [Subtype.coe_eta, map_mul, Function.surjInv_eq ClassGroup.mk0_surjective, mul_eq_one_iff_eq_inv']
  simp only [this, existsUnique_eq]

/-- The nonzero elements of the ideals `J = idealOfClass C`, up to units, correspond to the nonzero ideals `I`. The
elements that go with `I` are the generators of `I * J`. -/
theorem sum_classes_eq_tsum_ideals {F : Ideal (𝓞 K) → 𝓞 K → ℝ≥0∞} {G : Ideal (𝓞 K) → ℝ≥0∞} (hF : ∀ J, F J 0 = 0)
    (hG : G ⊥ = 0) (generators : ∀ I J a, a ≠ 0 → I * J = span {a} → ∑' u : (𝓞 K)ˣ, F J (a * u) = G I) :
    ∑ C : ClassGroup (𝓞 K), ∑' a : idealOfClass C, F (idealOfClass C) a = ∑' I, G I := by
  choose C principal unique using fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => existsUnique_class I.2
  have (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) : ∃ a, I.1 * idealOfClass (C I) = span {a} := (principal I).principal
  choose a ha using this
  have nonzero (I) : a I ≠ 0 := fun zero => mul_ne_zero I.2 (idealOfClass_ne_bot (C I)) (by simp [ha I, zero])
  have spans (I) (u : (𝓞 K)ˣ) : I.1 * idealOfClass (C I) = span {a I * u} :=
    (ha I).trans (Ideal.span_singleton_mul_right_unit u.isUnit _).symm
  let ι (p : {I : Ideal (𝓞 K) // I ≠ ⊥} × (𝓞 K)ˣ) : ClassGroup (𝓞 K) × 𝓞 K := (C p.1, a p.1 * p.2)
  let f (p : ClassGroup (𝓞 K) × 𝓞 K) := (idealOfClass p.1 : Set (𝓞 K)).indicator (F (idealOfClass p.1)) p.2
  have injective : ι.Injective := fun ⟨I, u⟩ ⟨I', u'⟩ eq => by
    obtain ⟨same, eq⟩ : C I = C I' ∧ a I * u = a I' * u' := Prod.mk.inj eq
    obtain rfl : I = I' :=
      Subtype.ext (mul_right_cancel₀ (idealOfClass_ne_bot (C I)) (by rw [spans I u, same, spans I' u', eq]))
    rw [Units.ext (mul_left_cancel₀ (nonzero I) eq)]
  have onto : f.support ⊆ Set.range ι := fun ⟨D, b⟩ h => by
    obtain ⟨mem, ne⟩ : b ∈ idealOfClass D ∧ F (idealOfClass D) b ≠ 0 := Set.indicator_apply_ne_zero.1 h
    obtain ⟨I, eq⟩ := exists_eq_mul_left_of_dvd (Ideal.dvd_span_singleton.2 mem)
    have hI : I ≠ ⊥ := fun zero => ne (by rw [show b = 0 by simpa [zero] using eq, hF])
    obtain rfl := unique ⟨I, hI⟩ D ⟨b, eq.symm⟩
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 (eq.trans (ha ⟨I, hI⟩)).symm
    exact ⟨(⟨I, hI⟩, u), Prod.ext rfl hu⟩
  calc _ = ∑' p, f p := by simp only [ENNReal.tsum_prod', tsum_fintype, f, ← tsum_subtype, SetLike.coe_sort_coe]
    _ = ∑' I, ∑' u, f (ι (I, u)) := by rw [← injective.tsum_eq onto, ENNReal.tsum_prod']
    _ = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, G I := tsum_congr fun I => by
      rw [← generators _ _ _ (nonzero I) (ha I)]
      exact tsum_congr fun u => Set.indicator_of_mem (Ideal.dvd_span_singleton.1 (Dvd.intro_left _ (spans I u))) _
    _ = _ := tsum_subtype_eq_of_support_subset (s := {I | I ≠ ⊥}) fun I ne zero => ne (zero ▸ hG)

@[fun_prop] theorem measurable_gaussian : Measurable (gaussian (K := K)) :=
  Continuous.measurable (by unfold gaussian; fun_prop)

@[fun_prop] theorem measurable_theta (J : Ideal (𝓞 K)) : Measurable (theta J) :=
  Measurable.tsum fun _ => by fun_prop

theorem hasSum_theta_sub_one (hJ : J ≠ ⊥) (hx : mixedEmbedding.norm x ≠ 0) :
    HasSum (fun a : J => if a = 0 then 0 else gaussian (mixedEmbedding K (a : 𝓞 K) * x)) (theta J x - 1) := by
  have one : gaussian (0 : mixedSpace K) = 1 := by simp [gaussian]
  simpa [one] using hasSum_ite_sub_hasSum (hasSum_theta hJ hx) 0

theorem one_le_theta (hJ : J ≠ ⊥) (hx : mixedEmbedding.norm x ≠ 0) : 1 ≤ theta J x :=
  sub_nonneg.1 ((hasSum_theta_sub_one hJ hx).nonneg fun _ => by unfold gaussian; positivity)

/-- Hecke's formula, before anything is known to converge. -/
theorem sum_lintegral_theta (hσ : 1 < σ) :
    ∑ C : ClassGroup (𝓞 K), ENNReal.ofReal ((absNorm (idealOfClass C) : ℝ) ^ σ) *
        ∫⁻ x in fundamentalCone K, .ofReal ((theta (idealOfClass C) x - 1) * mixedEmbedding.norm x ^ (σ - 1)) =
      .ofReal (torsionOrder K * (∫ x : mixedSpace K, gaussian x * mixedEmbedding.norm x ^ (σ - 1)) *
        ‖dedekindZeta K σ‖) := by
  have h₀ := one_pos.trans hσ
  have vanishes := Real.zero_rpow (sub_pos.2 hσ).ne'
  have nonneg (x : mixedSpace K) : 0 ≤ gaussian x * mixedEmbedding.norm x ^ (σ - 1) :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (mixedEmbedding.norm_nonneg x) _)
  let φ (x : mixedSpace K) := ENNReal.ofReal (gaussian x * mixedEmbedding.norm x ^ (σ - 1))
  have hφ : Measurable φ := by fun_prop
  let N (a : 𝓞 K) : ℝ := absNorm (span {a})
  have norm (a : 𝓞 K) : mixedEmbedding.norm (mixedEmbedding K a) = N a := by
    simp [N, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  have pos {a : 𝓞 K} (ne : a ≠ 0) : 0 < N a := by simpa [N] using ne
  let F (J : Ideal (𝓞 K)) (a : 𝓞 K) := ENNReal.ofReal ((absNorm J : ℝ) ^ σ) *
    ∫⁻ x in fundamentalCone K, .ofReal (N a ^ (σ - 1))⁻¹ * φ (mixedEmbedding K a * x)
  -- The theta series, term by term.
  have terms {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (x) (hx : x ∈ fundamentalCone K) :
      ENNReal.ofReal ((theta J x - 1) * mixedEmbedding.norm x ^ (σ - 1)) =
        ∑' a : J, .ofReal (N a ^ (σ - 1))⁻¹ * φ (mixedEmbedding K (a : 𝓞 K) * x) := by
    have hx := fundamentalCone.norm_pos_of_mem hx
    have sum := (hasSum_theta_sub_one hJ hx.ne').mul_right (mixedEmbedding.norm x ^ (σ - 1))
    rw [← sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold gaussian; positivity) sum.summable]
    refine tsum_congr fun a => ?_
    split_ifs with zero
    · simp [zero, N, vanishes]
    have pos := pos (a := a) (by simpa using zero)
    rw [← ENNReal.ofReal_mul (by positivity), map_mul, norm, Real.mul_rpow pos.le hx.le, mul_left_comm (gaussian _),
      inv_mul_cancel_left₀ (by positivity)]
  -- The terms of the generators of one ideal.
  have generators (I J : Ideal (𝓞 K)) (a : 𝓞 K) (ne : a ≠ 0) (eq : I * J = span {a}) :
      ∑' u : (𝓞 K)ˣ, F J (a * u) = torsionOrder K * (∫⁻ x, φ x) * .ofReal ((absNorm I : ℝ) ^ σ)⁻¹ := by
    have pos := pos ne
    have product : N a = absNorm I * absNorm J := by simp only [N, ← eq, map_mul, Nat.cast_mul]
    have factor : ((absNorm I : ℝ) ^ σ)⁻¹ = (absNorm J : ℝ) ^ σ * ((N a ^ (σ - 1))⁻¹ * (N a)⁻¹) := by
      have := pos_of_mul_pos_right (product ▸ pos) (Nat.cast_nonneg _)
      rw [← mul_inv, ← Real.rpow_add_one pos.ne', sub_add_cancel, product, Real.mul_rpow (Nat.cast_nonneg _) this.le,
        mul_inv_rev, mul_inv_cancel_left₀ (by positivity)]
    have join := tsum_lintegral_cone (φ := fun x => φ (mixedEmbedding K a * x)) (by fun_prop)
      fun x zero => by simp [φ, zero, vanishes]
    rw [lintegral_comp_mul ((norm a).trans_ne pos.ne') hφ, norm] at join
    have acts (u : (𝓞 K)ˣ) (x) : mixedEmbedding K (a * u : 𝓞 K) * x = mixedEmbedding K a * u • x := by
      simp [mul_assoc]
    have same (u : (𝓞 K)ˣ) : N (a * u) = N a := by simp only [N, Ideal.span_singleton_mul_right_unit u.isUnit]
    simp only [F, acts, same, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.tsum_mul_left]
    rw [join, factor, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  calc _ = ∑ C : ClassGroup (𝓞 K), ∑' a : idealOfClass C, F (idealOfClass C) a := Finset.sum_congr rfl fun C _ => by
        rw [setLIntegral_congr_fun (measurableSet_fundamentalCone K) (terms (idealOfClass_ne_bot C)),
          lintegral_tsum fun _ => by fun_prop, ENNReal.tsum_mul_left]
    _ = _ := sum_classes_eq_tsum_ideals (by simp [F, N, vanishes]) (by simp [Real.zero_rpow h₀.ne']) generators
    _ = _ := by
      rw [ENNReal.tsum_mul_left, tsum_inv_absNorm_rpow K hσ, ENNReal.ofReal_mul' (norm_nonneg _),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ofReal_integral_eq_lintegral_ofReal
          (.of_integral_ne_zero (integral_gaussian_mul_rpow_ne_zero K h₀)) (.of_forall nonneg)]

theorem theta_mellin_nonneg (hJ : J ≠ ⊥) :
    0 ≤ᵐ[volume.restrict (fundamentalCone K)] fun x => (theta J x - 1) * mixedEmbedding.norm x ^ (σ - 1) :=
  ae_restrict_of_forall_mem (measurableSet_fundamentalCone K) fun x hx =>
    mul_nonneg (sub_nonneg.2 (one_le_theta hJ hx.2)) (Real.rpow_nonneg (mixedEmbedding.norm_nonneg x) _)

theorem absNorm_idealOfClass_pos (C : ClassGroup (𝓞 K)) : (0 : ℝ) < absNorm (idealOfClass C) :=
  Nat.cast_pos.2 (Ideal.absNorm_pos_of_nonZeroDivisors _)

theorem integrableOn_theta (C : ClassGroup (𝓞 K)) (hσ : 1 < σ) :
    IntegrableOn (fun x => (theta (idealOfClass C) x - 1) * mixedEmbedding.norm x ^ (σ - 1)) (fundamentalCone K) :=
  (lintegral_ofReal_ne_top_iff_integrable (Measurable.aestronglyMeasurable (by fun_prop))
    (theta_mellin_nonneg (idealOfClass_ne_bot C))).1 (ENNReal.lt_top_of_mul_ne_top_right
      (ENNReal.sum_ne_top.1 ((sum_lintegral_theta hσ).trans_ne ENNReal.ofReal_ne_top) C (Finset.mem_univ C))
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (absNorm_idealOfClass_pos C) σ)).ne').ne

/-- The Mellin transform of the theta series of a class, with respect to the covolume of the lattice. -/
def heckeIntegral (C : ClassGroup (𝓞 K)) (σ : ℝ) : ℝ := (integerCovolume K * absNorm (idealOfClass C)) ^ σ *
  ∫ x in fundamentalCone K, (theta (idealOfClass C) x - 1) * mixedEmbedding.norm x ^ (σ - 1)

variable (K) in
/-- **Hecke's formula.** -/
theorem sum_heckeIntegral (hσ : 1 < σ) : (∑ C : ClassGroup (𝓞 K), heckeIntegral C σ : ℝ) =
    (torsionOrder K * (π / 2) ^ nrComplexPlaces K : ℝ) * (gammaFactor K σ * dedekindZeta K σ) := by
  have nonneg (C : ClassGroup (𝓞 K)) := theta_mellin_nonneg (σ := σ) (idealOfClass_ne_bot C)
  have gamma : 0 ≤ ∫ x : mixedSpace K, gaussian x * mixedEmbedding.norm x ^ (σ - 1) :=
    integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (mixedEmbedding.norm_nonneg x) _)
  have formula := congrArg (integerCovolume K ^ σ * ENNReal.toReal ·) (sum_lintegral_theta (K := K) hσ)
  simp only [← ofReal_integral_eq_lintegral_ofReal (integrableOn_theta _ hσ) (nonneg _)] at formula
  rw [ENNReal.toReal_sum fun _ _ => by finiteness, ENNReal.toReal_ofReal (by positivity), Finset.mul_sum] at formula
  rw [← (hasSum_dedekindZeta_ofReal K hσ).2, (Finset.sum_congr rfl fun C _ => ?_).trans formula]
  · have := integral_gaussian_mul_rpow K (one_pos.trans hσ)
    push_cast at this ⊢
    linear_combination torsionOrder K * ‖dedekindZeta K σ‖ * this
  · rw [heckeIntegral, ENNReal.toReal_ofReal_mul _ _ (by positivity),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (nonneg C)),
      Real.mul_rpow (integerCovolume_pos K).le (Nat.cast_nonneg _), mul_assoc]

end PolynomialFactoring
