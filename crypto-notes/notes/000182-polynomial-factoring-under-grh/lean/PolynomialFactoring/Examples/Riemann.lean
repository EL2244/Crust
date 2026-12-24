import PolynomialFactoring.Definitions
import PolynomialFactoring.Zeta.Continuation

/-!
# The hypothesis is the usual one

`RiemannHypothesisFor K` speaks of every analytic continuation of the zeta function. There is exactly one. For the
rational numbers the hypothesis is Mathlib's `RiemannHypothesis`, and the weaker one speaks of Mathlib's `riemannZeta`.
-/

namespace PolynomialFactoring

open Complex NumberField

/-- The zeta function of every number field has a continuation. -/
theorem continuation_exists (K : Type) [Field K] [NumberField K] :
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ {s | 0 < s.re ∧ s ≠ 1} ∧ ∀ s, 1 < s.re → ζ s = dedekindZeta K s := by
  obtain ⟨_, all⟩ := exists_continuation
  obtain ⟨Z, analytic, agrees, -⟩ := all K
  refine ⟨fun s => Z s / (s - 1), (analytic.mono fun _ h => h.1).div (by fun_prop) fun _ h => sub_ne_zero.2 h.2,
    fun s hs => div_eq_of_eq_mul ?_ ((agrees s hs).trans (mul_comm ..))⟩
  exact sub_ne_zero.2 (ne_of_apply_ne re hs.ne')

/-- The half-plane without the point `1` is covered by three convex pieces that overlap. -/
theorem isPreconnected_punctured : IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have piece {S : Set ℂ} (h : Convex ℝ S) := ((convex_halfSpace_re_gt 0).inter h).isPreconnected
  have left := piece (convex_halfSpace_re_lt 1)
  have above := piece (S := {s | 1 < s.re + s.im}) (convex_halfSpace_gt (reLm + imLm).isLinear 1)
  have below := piece (S := {s | 1 < s.re - s.im}) (convex_halfSpace_gt (reLm - imLm).isLinear 1)
  convert (left.union ⟨1 / 2, 1⟩ (by norm_num) (by norm_num) above).union 2 (by norm_num) (by norm_num) below
  ext s
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, Complex.ext_iff, one_re, one_im]
  grind

/-- Two continuations agree. -/
theorem continuation_unique {ζ ζ' : ℂ → ℂ} (h : DifferentiableOn ℂ ζ {s | 0 < s.re ∧ s ≠ 1})
    (h' : DifferentiableOn ℂ ζ' {s | 0 < s.re ∧ s ≠ 1}) (agree : ∀ s, 1 < s.re → ζ s = ζ' s) :
    Set.EqOn ζ ζ' {s | 0 < s.re ∧ s ≠ 1} := by
  have half (c : ℝ) : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const continuous_re
  have domain : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := (half 0).inter isOpen_ne
  exact (h.analyticOnNhd domain).eqOn_of_preconnected_of_eventuallyEq (h'.analyticOnNhd domain) isPreconnected_punctured
    (z₀ := 2) (by norm_num) (Filter.eventually_of_mem ((half 1).mem_nhds (by norm_num)) agree)

/-- The integers have one ideal of each norm. -/
theorem dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  refine (LSeries_congr (fun {n} ne => Nat.cast_eq_one.2 ?_) s).trans (LSeries_one_eq_riemannZeta hs)
  have norm : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨_, norm⟩, fun ⟨I, hI⟩ => Subtype.ext (?_ : I = Ideal.span _)⟩
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 I.span_singleton_absNorm_le
  rw [hI] at hJ
  rw [hJ, map_mul, hI, mul_eq_left₀ ne, Ideal.absNorm_eq_one_iff] at norm
  rw [hJ, norm, Ideal.mul_top]

theorem riemannHypothesisFor_rat : RiemannHypothesisFor ℚ ↔ RiemannHypothesis := by
  have analytic : DifferentiableOn ℂ riemannZeta {s | 0 < s.re ∧ s ≠ 1} :=
    differentiableOn_riemannZeta.mono fun _ h => h.2
  refine ⟨fun rh s zero nontrivial ne => rh _ analytic (fun _ h => (dedekindZeta_rat h).symm) s ?_ ne zero,
    fun rh ζ hζ agrees s pos ne zero => rh s ?_ ?_ ne⟩
  · -- By the functional equation, the only other zeros are the trivial ones.
    by_contra! left
    have nonzero : s ≠ 0 := fun h => by norm_num [h, riemannZeta_zero] at zero
    have right : 1 ≤ (1 - s).re := by simpa
    rw [riemannZeta_def_of_ne_zero nonzero, div_eq_zero_iff, Gammaℝ_eq_zero_iff] at zero
    obtain zero | ⟨_ | n, rfl⟩ := zero
    · refine riemannZeta_ne_zero_of_one_le_re right ?_
      rw [riemannZeta_def_of_ne_zero (ne_zero_of_re_pos (one_pos.trans_le right)), completedRiemannZeta_one_sub, zero,
        zero_div]
    · simp at nonzero
    · exact nontrivial ⟨n, by simp⟩
  · rw [← continuation_unique hζ analytic (fun s h => (agrees s h).trans (dedekindZeta_rat h)) ⟨pos, ne⟩, zero]
  · rintro ⟨n, rfl⟩
    norm_num at pos
    linarith [n.cast_nonneg (α := ℝ)]

theorem ZeroFreeHalfPlane.riemannZeta_ne_zero (free : ZeroFreeHalfPlane) :
    ∃ δ > (0 : ℝ), ∀ s : ℂ, 1 - δ < s.re → s ≠ 1 → riemannZeta s ≠ 0 :=
  let ⟨δ, pos, free⟩ := free
  ⟨min δ 1, lt_min pos one_pos, fun s right ne zero => absurd
    (free ℚ _ (differentiableOn_riemannZeta.mono fun _ h => h.2) (fun _ h => (dedekindZeta_rat h).symm) s
      (by linarith [min_le_right δ 1]) ne zero) (by linarith [min_le_left δ 1])⟩

end PolynomialFactoring
