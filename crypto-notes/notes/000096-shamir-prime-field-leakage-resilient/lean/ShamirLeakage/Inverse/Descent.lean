import ShamirLeakage.Inverse.Fit
import ShamirLeakage.Inverse.Local
import ShamirLeakage.Inverse.Pair

/-!
# Integrating, one coefficient at a time (Lemma 16.7)

We build a pair whose `Δ` matches the phases `W` of the derivatives, from the top degree down. The highest coefficient
that does not yet match is an affine function `c y + c'` of the direction `y`, so it is matched by adding
`c X ^ (D + 2) / (D + 2)` to `R` and `c' X ^ (D + 1)` to `S`.
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {Z Q : (ZMod p)[X]} {d k ν A D E E₀ : ℕ} {ψ : ZMod p → ZMod p → ℂ}
  {G : (ZMod p)[X] → Prop} {W : ZMod p → ZMod p → (ZMod p)[X]}

/-- In the direction `h`, the pair accounts for all the coefficients of `W` above degree `D`. -/
def Pair.MatchesAbove (P : Pair I Z d k ν) (D : ℕ) (W : ZMod p → ZMod p → (ZMod p)[X]) (h : (ZMod p)[X]) : Prop :=
  ∀ z ∈ I, P.modulus.eval z ≠ 0 → (W z (h.eval z) - P.delta z (h.eval z)).natDegree ≤ D

/-- An affine fit integrates: adding it to the pair changes `Δ` by `(c y + c') X ^ (D + 1)` and lower terms. -/
theorem Pair.exists_integral (P : Pair I Z d k ν) (setting : Setting I Z d k) (hD : D + 1 ≤ d) {ν' : ℕ} (le : ν ≤ ν')
    (fit : Fit I Z P.modulus k ((D + 1) * k - ν') ν') :
    ∃ P' : Pair I Z d k ν', P'.modulus = fit.modulus ∧ ∀ z y, (P'.delta z y - P.delta z y).natDegree ≤ D + 1 ∧
      (P'.delta z y - P.delta z y).coeff (D + 1) = fit.slope z * y + fit.intercept z := by
  let R z := monomial (D + 1 + 1) ((((D + 1 : ℕ) : ZMod p) + 1)⁻¹ * fit.slope z)
  let S z := monomial (D + 1) (fit.intercept z)
  have newR (j) : Orthogonal I (fun z => (R z).coeff j) (Z * fit.modulus) (j * k - ν') := by
    obtain rfl | ne := eq_or_ne (D + 1 + 1) j
    · simp only [R, coeff_monomial_same]
      exact (fit.orthogonal_slope.const_mul _).mono dvd_rfl (by rw [add_mul (D + 1)]; omega)
    · simpa only [R, coeff_monomial, ite_eq_right ne] using Orthogonal.zero
  have newS (j) : Orthogonal I (fun z => (S z).coeff j) fit.modulus (j * k - ν') := by
    obtain rfl | ne := eq_or_ne (D + 1) j
    · simpa only [S, coeff_monomial_same] using fit.orthogonal_intercept
    · simpa only [S, coeff_monomial, ite_eq_right ne] using Orthogonal.zero
  let P' : Pair I Z d k ν' :=
    { R z := P.R z + R z
      S z := P.S z + S z
      modulus := fit.modulus
      isPhase_R z := (P.isPhase_R z).add (.monomial (by omega) (by omega) _)
      isPhase_S z := (P.isPhase_S z).add (.monomial (by omega) hD _)
      no_linear_term z := by simp [R, P.no_linear_term, coeff_monomial]
      modulus_ne_zero := fit.modulus_ne_zero
      modulus_le := fit.modulus_le
      orthogonal_R j := by
        simpa only [coeff_add] using ((P.orthogonal_R j).mono (mul_dvd_mul_left Z fit.dvd) (by omega)).add (newR j)
      orthogonal_S j := by simpa only [coeff_add] using ((P.orthogonal_S j).mono fit.dvd (by omega)).add (newS j) }
  refine ⟨P', rfl, fun z y => ?_⟩
  have change : P'.delta z y - P.delta z y = taylor y (R z) - R z - C ((R z).eval y) + S z := by
    simp only [delta, P', eval_add, map_add]
    ring
  rw [change]
  refine ⟨natDegree_add_le_of_degree_le (natDegree_sub_C.trans_le (natDegree_taylor_sub (natDegree_monomial_le _) y))
    (natDegree_monomial_le _), ?_⟩
  rw [coeff_add, coeff_sub, coeff_taylor_sub (natDegree_monomial_le _), coeff_monomial_same, coeff_monomial_same,
    mul_inv_cancel_left₀ (setting.cast_ne_zero hD), coeff_C, ite_eq_right D.succ_ne_zero, sub_zero]

namespace IsLocal

variable (loc : IsLocal I Z d k A ψ G Q W) (setting : Setting I Z d k) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) (hA : A ≤ E)
  (fits : HasDenseFits I Z d k E)
include loc setting hψ hA fits

/-- One more coefficient is matched, on a `2 ^ (-k)` fraction of the directions. -/
theorem descend (P : Pair I Z d k ν) (dvd : Q ∣ P.modulus) (hD : D + 1 ≤ d) {ν' : ℕ}
    (bounds : spare d k ≤ ν ∧ ν + 4 * spare d k = ν' ∧ ν' ≤ k / 200) (hE : E₀ < E)
    (dense : 2⁻¹ ^ (E₀ * k) ≤ (directions Z k).pr fun h => G h ∧ P.MatchesAbove (D + 1) W h) :
    ∃ P' : Pair I Z d k ν', Q ∣ P'.modulus ∧
      2⁻¹ ^ ((E₀ + 1) * k) ≤ (directions Z k).pr fun h => G h ∧ P'.MatchesAbove D W h := by
  have := P.modulus_le
  have : k ≤ (D + 1) * k := Nat.le_mul_of_pos_left k D.succ_pos
  have data : TopCoefficients I Z P.modulus d k ((D + 1) * k - ν') ν' E (fun h => G h ∧ P.MatchesAbove (D + 1) W h)
      fun z y => (W z y - P.delta z y).coeff (D + 1) := by
    refine ⟨P.modulus_ne_zero, by omega, fun z hz hq => ⟨D + 1, twist (ψ z) (P.R z), twist (ψ z) (P.R z - P.S z),
      D.succ_pos, hD, by simpa [twist] using hψ z, by simpa [twist] using hψ z, ?_⟩, fun h hh => ?_⟩
    · rintro _ ⟨h, hh, rfl⟩
      have large := (mem_largeSpectrum.1 (loc.correlates h hh.1 z hz (ne_zero_of_dvd_ne_zero hq (eval_dvd dvd)))).2
      rw [P.corr_derivatives, norm_mul, AddChar.norm_apply, mul_one] at large
      exact ⟨_, hh.2 z hz hq, rfl, (half_pow_le_iff.2 hA).trans large⟩
    · simp only [coeff_sub]
      exact ((loc.orthogonal h hh.1 _).mono dvd (by omega)).sub
        ((P.orthogonal_delta setting (by omega) (loc.direction h hh.1) _).mono dvd_rfl (by omega))
  obtain ⟨fit, dense⟩ := fits _ _ _ _ _ data E₀ hE dense
  obtain ⟨P', modulus, change⟩ := P.exists_integral setting hD (by omega) fit
  refine ⟨P', modulus ▸ dvd.trans fit.dvd, dense.trans (Law.pr_mono _ fun h ⟨hh, covers⟩ => ⟨hh.1, fun z hz hq => ?_⟩)⟩
  rw [modulus] at hq
  obtain ⟨deg, top⟩ := change z (h.eval z)
  rw [← sub_sub_sub_cancel_right _ _ (P.delta z (h.eval z))]
  refine natDegree_le_pred (n := D + 1)
    ((natDegree_sub_le_iff_left deg).2 (hh.2 z hz (ne_zero_of_dvd_ne_zero hq (eval_dvd fit.dvd)))) ?_
  rw [coeff_sub, top, ← covers z hz hq, sub_self]

/-- **Lemma 16.7.** After `d` steps, the phases of the derivatives are those of one pair. -/
theorem exists_pair (hE : E₀ + d ≤ E) (dense : 2⁻¹ ^ (E₀ * k) ≤ (directions Z k).pr G) :
    ∃ P : Pair I Z d k (k / 200), Q ∣ P.modulus ∧ 2⁻¹ ^ (E * k) ≤ (directions Z k).pr fun h =>
      G h ∧ ∀ z ∈ I, P.modulus.eval z ≠ 0 → W z (h.eval z) = P.delta z (h.eval z) := by
  have room (s) (hs : s ≤ d) : 4 * (s * spare d k) + 2 * spare d k ≤ k / 200 := by
    have := mul_spare_le d k
    have := Nat.mul_le_mul_right (spare d k) hs
    omega
  have steps (s D : ℕ) (total : s + D = d) : ∃ P : Pair I Z d k (4 * (s * spare d k) + 2 * spare d k), Q ∣ P.modulus ∧
      2⁻¹ ^ ((E₀ + s) * k) ≤ (directions Z k).pr fun h => G h ∧ P.MatchesAbove D W h := by
    induction s generalizing D with
    | zero =>
      refine ⟨⟨0, 0, Q, fun _ => .zero, fun _ => .zero, by simp, loc.ne_zero, by simpa using loc.natDegree_le,
        fun _ => by simpa using Orthogonal.zero, fun _ => by simpa using Orthogonal.zero⟩, dvd_rfl,
        dense.trans (Law.pr_mono _ fun h hh => ⟨hh, fun z hz hq => ?_⟩)⟩
      simpa [Pair.delta, ← total] using (mem_largeSpectrum.1 (loc.correlates h hh z hz hq)).1.1
    | succ s ih =>
      obtain ⟨P, dvd, dense⟩ := ih (D + 1) (by omega)
      exact loc.descend (E₀ := E₀ + s) setting hψ hA fits P dvd (by omega)
        ⟨by omega, by ring, room _ (by omega)⟩ (by omega) dense
  obtain ⟨P, dvd, dense⟩ := steps d 0 rfl
  refine ⟨P.weaken (room d le_rfl), dvd, ((half_pow_le_iff.2 (Nat.mul_le_mul_right k hE)).trans dense).trans <|
    Law.pr_mono _ fun h hh => ⟨hh.1, fun z hz hq => ?_⟩⟩
  have phase := (mem_largeSpectrum.1 (loc.correlates h hh.1 z hz (ne_zero_of_dvd_ne_zero hq (eval_dvd dvd)))).1
  exact sub_eq_zero.1 ((phase.sub (P.isPhase_delta z _)).eq_zero (Nat.le_zero.1 (hh.2 z hz hq)))

end IsLocal

end ShamirLeakage.Inverse
