import AaronsonAmbainis.Compatibility.Fourier
import AaronsonAmbainis.DisjointSupports

/-!
# The polynomial compatibility conjecture

Section 9.4. If two families of polynomials had disjoint supports, the shallow tree of Theorem 9.1 would make one of them
vanish at least half the time. By the revealment lemma, the members of that family would share influential coordinates.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset MeasureTheory
open scoped Real

namespace Compatibility
variable {Ω : ProductSpace} {d : ℕ} {𝓕 𝓖 : Set (Ω → ℂ)} {C δ : ℝ}

/-- If two families of polynomials have disjoint supports, the members of one of them share influential coordinates. -/
theorem share_of_disjoint_supports (unitF : ∀ f ∈ 𝓕, IsUnitPolynomial d f) (unitG : ∀ g ∈ 𝓖, IsUnitPolynomial d g)
    (disjoint : ∀ f ∈ 𝓕, ∀ g ∈ 𝓖, ∀ x, f x * g x = 0) :
    ShareInfluentialCoordinates 𝓕 ((2 * d + 1) * (π ^ 2 * d ^ 2 * d / 2)) ∨
      ShareInfluentialCoordinates 𝓖 ((2 * d + 1) * (π ^ 2 * d ^ 2 * d / 2)) := by
  -- Each family is one function with vector values, and a tree finds one of the two that vanishes.
  obtain ⟨t, depth, finds⟩ := find_vanishing Ω (𝓕 → ℂ) (𝓖 → ℂ) (fun x f => f.1 x) (fun x g => g.1 x) d d
    (.family fun f => (unitF f f.2).degree) (.family fun g => (unitG g g.2).degree) fun x =>
      or_iff_not_imp_left.2 fun nonzero =>
        have ⟨f, hf⟩ := Function.ne_iff.1 nonzero
        funext fun g => (mul_eq_zero.1 (disjoint f f.2 g g.2 x)).resolve_left hf
  rcases le_total (1 / 2) (Ω.law.pr (t.eval · = false)) with often | seldom
  · refine .inl (share_of_often_vanishing unitF depth often fun f hf x hx => ?_)
    exact congrFun (show (fun f : 𝓕 => f.1 x) = 0 by simpa [hx] using finds x) ⟨f, hf⟩
  · have often : 1 / 2 ≤ Ω.law.pr (t.eval · = true) := by
      have := Ω.law.pr_not (t.eval · = false)
      simp only [Bool.not_eq_false] at this
      linarith
    refine .inr (share_of_often_vanishing unitG depth often fun g hg x hx => ?_)
    exact congrFun (show (fun g : 𝓖 => g.1 x) = 0 by simpa [hx] using finds x) ⟨g, hg⟩

/-- Influences of `1 / (15 d⁴)` are too small for that, because `π² < 10`. -/
theorem too_small (hd : 1 ≤ d) : ¬1 ≤ (2 * d + 1) * (π ^ 2 * d ^ 2 * d / 2) * (1 / (15 * d ^ 4)) := by
  have one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have ten : π ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  rw [not_le, mul_one_div, div_lt_one (by positivity)]
  calc (2 * d + 1) * (π ^ 2 * d ^ 2 * d / 2)
      < (2 * d + 1) * (10 * d ^ 2 * d / 2 : ℝ) := by gcongr
    _ ≤ (2 * d + d) * (10 * d ^ 2 * d / 2 : ℝ) := by gcongr
    _ = (15 * d ^ 4 : ℝ) := by ring

/-! ## Averaging over a distribution -/

theorem weighted_sum_le {w I : Ω.Coord → ℝ} (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i ≤ C) (hδ : 0 ≤ δ)
    (small : ∀ i, I i ≤ δ) : ∑ i, w i * I i ≤ C * δ :=
  calc ∑ i, w i * I i ≤ ∑ i, w i * δ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (small i) (nonneg i)
    _ ≤ C * δ := by rw [← sum_mul]; gcongr

theorem ShareInfluentialCoordinates.le_of_law {F : Law (Ω → ℂ)}
    (share : ShareInfluentialCoordinates (F.support : Set (Ω → ℂ)) C) (small : ∀ i, F.ex (influence · i) ≤ δ)
    (hδ : 0 ≤ δ) : 1 ≤ C * δ := by
  obtain ⟨w, nonneg, total, large⟩ := share
  calc 1 ≤ F.ex fun f => ∑ i, w i * influence f i := F.const_le_ex_support large
    _ = ∑ i, w i * F.ex (influence · i) := by simp only [Law.ex_sum, Law.ex_const_mul]
    _ ≤ C * δ := weighted_sum_le nonneg total hδ small

theorem ShareInfluentialCoordinates.le_of_measure {S : Type} [MeasurableSpace S] {F : Measure S}
    [IsProbabilityMeasure F] {f : S → Ω → ℂ} (share : ShareInfluentialCoordinates 𝓕 C) (mem : ∀ᵐ s ∂F, f s ∈ 𝓕)
    (small : ∀ i, Integrable (fun s => influence (f s) i) F ∧ ∫ s, influence (f s) i ∂F ≤ δ) (hδ : 0 ≤ δ) :
    1 ≤ C * δ := by
  obtain ⟨w, nonneg, total, large⟩ := share
  have integrable (i) (_ : i ∈ univ) := (small i).1.const_mul (w i)
  calc 1 = ∫ _, 1 ∂F := by simp
    _ ≤ ∫ s, ∑ i, w i * influence (f s) i ∂F :=
      integral_mono_ae (integrable_const 1) (integrable_finsetSum _ integrable) (mem.mono fun s => large (f s))
    _ = ∑ i, w i * ∫ s, influence (f s) i ∂F := by simp only [integral_finsetSum _ integrable, integral_const_mul]
    _ ≤ C * δ := weighted_sum_le nonneg total hδ fun i => (small i).2

/-- The unit polynomials that vanish wherever the random polynomial `f` vanishes almost surely. -/
def typicalValues {S : Type} [MeasurableSpace S] (d : ℕ) (F : Measure S) (f : S → Ω → ℂ) : Set (Ω → ℂ) :=
  {p | IsUnitPolynomial d p ∧ ∀ x, p x ≠ 0 → 0 < F {s | f s x ≠ 0}}

/-- There are only finitely many points, so `f` is almost surely one of these. -/
theorem ae_mem_typicalValues {S : Type} [MeasurableSpace S] (F : Measure S) {f : S → Ω → ℂ}
    (unit : ∀ s, IsUnitPolynomial d (f s)) : ∀ᵐ s ∂F, f s ∈ typicalValues d F f := by
  have at_point (x : Ω) : ∀ᵐ s ∂F, f s x ≠ 0 → 0 < F {s | f s x ≠ 0} := by
    by_cases null : F {s | f s x ≠ 0} = 0
    · exact (ae_iff.2 null).mono fun s zero nonzero => absurd zero nonzero
    · exact .of_forall fun _ _ => pos_iff_ne_zero.2 null
  exact (ae_all_iff.2 at_point).mono fun s h => ⟨unit s, h⟩

end Compatibility

/-! ## Proposition 9.3 -/

open Compatibility

theorem polynomial_compatibility : PolynomialCompatibility := by
  intro Ω d F G hd unitF smallF unitG smallG
  by_contra! disjoint
  rcases share_of_disjoint_supports (Ω := Ω) (𝓕 := F.support) (𝓖 := G.support) unitF unitG disjoint with share | share
  · exact too_small hd (share.le_of_law smallF (by positivity))
  · exact too_small hd (share.le_of_law smallG (by positivity))

theorem polynomial_compatibility_for_measures : PolynomialCompatibilityForMeasures := by
  intro Ω d S T _ _ F G _ _ f g hd unitF smallF unitG smallG
  by_contra none
  have disjoint : ∀ p ∈ typicalValues d F f, ∀ q ∈ typicalValues d G g, ∀ x, p x * q x = 0 := fun p hp q hq x => by
    by_contra h
    exact none ⟨x, hp.2 x (left_ne_zero_of_mul h), hq.2 x (right_ne_zero_of_mul h)⟩
  rcases share_of_disjoint_supports (fun _ hp => hp.1) (fun _ hq => hq.1) disjoint with share | share
  · exact too_small hd (share.le_of_measure (ae_mem_typicalValues F unitF) smallF (by positivity))
  · exact too_small hd (share.le_of_measure (ae_mem_typicalValues G unitG) smallG (by positivity))

theorem polynomial_compatibility_conjecture : PolynomialCompatibilityConjecture := by
  intro n d F G _ _ hd hF hG
  by_contra! disjoint
  rcases share_of_disjoint_supports (Ω := .uniform (Fin n) Bool) hF.isUnitPolynomial hG.isUnitPolynomial disjoint with
    share | share
  · exact too_small hd (share.le_of_measure (f := id) F.support_mem_ae hF.influence_le (by positivity))
  · exact too_small hd (share.le_of_measure (f := id) G.support_mem_ae hG.influence_le (by positivity))

end AaronsonAmbainis
