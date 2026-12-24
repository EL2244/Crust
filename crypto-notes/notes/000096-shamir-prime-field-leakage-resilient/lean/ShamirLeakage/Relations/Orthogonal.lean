import ShamirLeakage.Background.RandomPoly
import ShamirLeakage.Definitions.Relations

/-!
# Vectors orthogonal to the multiples of a polynomial (Lemmas 11.3 and 11.5)

Such a vector is a word of a dual Reed–Solomon code, up to a scaling of the coordinates away from the roots of the
polynomial. So two of them are either nearly equal or far apart.
-/

namespace ShamirLeakage

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I T : Finset (ZMod p)} {v w : ZMod p → ZMod p} {q q' h : (ZMod p)[X]} {s s' k : ℕ}

namespace Orthogonal

theorem zero : Orthogonal I (fun _ => 0) q s := fun _ _ _ => by simp

theorem add (hv : Orthogonal I v q s) (hw : Orthogonal I w q s) : Orthogonal I (fun z => v z + w z) q s :=
  fun u dvd deg => by simp [add_mul, sum_add_distrib, hv u dvd deg, hw u dvd deg]

theorem sub (hv : Orthogonal I v q s) (hw : Orthogonal I w q s) : Orthogonal I (fun z => v z - w z) q s :=
  fun u dvd deg => by simp [sub_mul, sum_sub_distrib, hv u dvd deg, hw u dvd deg]

theorem const_mul (hv : Orthogonal I v q s) (c : ZMod p) : Orthogonal I (fun z => c * v z) q s :=
  fun u dvd deg => by simp [mul_assoc, ← Finset.mul_sum, hv u dvd deg]

theorem sum {ι : Type*} {J : Finset ι} {v : ι → ZMod p → ZMod p} (hv : ∀ j ∈ J, Orthogonal I (v j) q s) :
    Orthogonal I (fun z => ∑ j ∈ J, v j z) q s := fun u dvd deg => by
  simp only [Finset.sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun j hj => hv j hj u dvd deg

theorem mono (hv : Orthogonal I v q s) (dvd : q ∣ q') (le : s' ≤ s) : Orthogonal I v q' s' :=
  fun u hu deg => hv u (dvd.trans hu) (deg.trans_le le)

/-- The coordinates at the roots of `q` do not matter. -/
theorem congr (hv : Orthogonal I v q s) (same : ∀ z ∈ I, q.eval z ≠ 0 → w z = v z) : Orthogonal I w q s := by
  intro u dvd deg
  rw [← hv u dvd deg]
  obtain ⟨g, rfl⟩ := dvd
  refine sum_congr rfl fun z hz => ?_
  by_cases root : q.eval z = 0
  · simp [root]
  · rw [same z hz root]

/-- Parties at the roots of `q` can be added. -/
theorem of_subset (hv : Orthogonal T v q s) (sub : T ⊆ I) (rest : ∀ z ∈ I, q.eval z ≠ 0 → z ∈ T) :
    Orthogonal I v q s := by
  intro u dvd deg
  rw [← hv u dvd deg]
  obtain ⟨g, rfl⟩ := dvd
  exact (sum_subset sub fun z hz out => by simp [not_not.1 (mt (rest z hz) out)]).symm

/-- Multiplying by the values of `h` costs the degree of `h`, and may cancel part of the modulus. -/
theorem mul_eval (hv : Orthogonal I v q' s') (dvd : q' ∣ h * q) (le : h.natDegree + s ≤ s') :
    Orthogonal I (fun z => v z * h.eval z) q s := fun u hu deg => by
  simpa [mul_assoc] using hv (h * u) (dvd.trans (mul_dvd_mul_left h hu)) (natDegree_mul_le.trans_lt (by omega))

/-- **Lemma 11.3(b).** A vector of small weight vanishes away from the roots of `q`. -/
theorem eq_zero_of_light (hv : Orthogonal I v q s) (support : ∀ z ∈ I, q.eval z ≠ 0 → v z ≠ 0 → z ∈ T)
    (light : q.natDegree + #T ≤ s) {z : ZMod p} (hz : z ∈ I) (hq : q.eval z ≠ 0) : v z = 0 := by
  by_contra ne
  have := card_erase_lt_of_mem (support z hz hq ne)
  have total := hv (q * vanishing (T.erase z)) (dvd_mul_right _ _)
    (natDegree_mul_le.trans_lt (by rw [natDegree_vanishing]; omega))
  rw [sum_eq_single_of_mem z hz fun y hy other => by have := support y hy; simp; tauto] at total
  simp [ne, hq] at total

/-- One linear factor of the modulus can be removed by changing one coordinate. -/
theorem correct_one {t : ZMod p} (hv : Orthogonal I v (q * (X - C t)) s) (ht : t ∈ I) (hq : q.eval t ≠ 0) :
    ∃ w, (∀ z ≠ t, w z = v z) ∧ Orthogonal I w q s := by
  refine ⟨fun z => v z - if z = t then (∑ y ∈ I, v y * q.eval y) / q.eval t else 0, fun z hz => by simp [hz], ?_⟩
  rintro _ ⟨g, rfl⟩ deg
  obtain rfl | ne := eq_or_ne g 0
  · simp
  rw [natDegree_mul (by rintro rfl; simp at hq) ne] at deg
  have := hv (q * (g - C (g.eval t))) (mul_dvd_mul_left q (dvd_iff_isRoot.2 (by simp)))
    (natDegree_mul_le.trans_lt (by rwa [natDegree_sub_C]))
  simp only [eval_mul, eval_sub, eval_C, mul_sub, sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at this
  simpa [sub_mul, sum_sub_distrib, ht, ← mul_assoc, hq] using this

/-- **Lemma 11.3(c).** The factor `Z_T` of the modulus can be removed by changing the coordinates in `T`. -/
theorem correct (hv : Orthogonal I v (q * vanishing T) s) (hT : T ⊆ I) :
    ∃ w, (∀ z ∉ T, w z = v z) ∧ Orthogonal I w (q * q) s := by
  have away (T : Finset (ZMod p)) : (∀ z ∈ T, z ∈ I ∧ q.eval z ≠ 0) → ∀ v, Orthogonal I v (q * q * vanishing T) s →
      ∃ w, (∀ z ∉ T, w z = v z) ∧ Orthogonal I w (q * q) s := by
    induction T using Finset.induction_on with
    | empty => exact fun _ v hv => ⟨v, fun _ _ => rfl, by simpa [vanishing, Lagrange.nodal] using hv⟩
    | insert t T new ih =>
      intro hT v hv
      obtain ⟨⟨ht, hq⟩, hT⟩ := (forall_mem_insert _ _ _).1 hT
      have : q * q * vanishing (insert t T) = q * q * vanishing T * (X - C t) := by
        simp only [vanishing, Lagrange.nodal, prod_insert new, id]; ring
      obtain ⟨v', same, hv'⟩ := (this ▸ hv).correct_one ht (by simp [hq, new])
      obtain ⟨w, same', hw⟩ := ih hT v' hv'
      exact ⟨w, fun z hz => by rw [mem_insert, not_or] at hz; rw [same' z hz.2, same z hz.1], hw⟩
  have roots : vanishing {z ∈ T | q.eval z = 0} ∣ q :=
    Lagrange.nodal_dvd Function.injective_id.injOn fun z hz => (mem_filter.1 hz).2
  have split : vanishing T = vanishing {z ∈ T | q.eval z = 0} * vanishing {z ∈ T | ¬q.eval z = 0} :=
    (prod_filter_mul_prod_filter_not ..).symm
  obtain ⟨w, same, hw⟩ := away {z ∈ T | ¬q.eval z = 0} (fun z hz => (mem_filter.1 hz).imp_left (@hT z)) v
    (hv.mono (by rw [split, mul_assoc]; exact mul_dvd_mul_left q (mul_dvd_mul_right roots _)) le_rfl)
  exact ⟨w, fun z hz => same z (by simp [hz]), hw⟩

end Orthogonal

/-- **Definition 11.4.** The vector `v` is nearly a word of the dual code, with modulus `q`. -/
structure NearlyDual (I : Finset (ZMod p)) (k : ℕ) (v : ZMod p → ZMod p) (q : (ZMod p)[X]) : Prop where
  ne_zero : q ≠ 0
  natDegree_le : q.natDegree ≤ k / 100
  orthogonal : Orthogonal I v q (k - k / 100)

/-- **Lemma 11.5.** Unless they differ at more than `0.97 k` parties, two such vectors agree away from the roots of
their moduli. -/
theorem NearlyDual.eq_of_not_far (hv : NearlyDual I k v q) (hw : NearlyDual I k w q')
    (near : #{z ∈ I | v z ≠ w z} + 3 * (k / 100) ≤ k) {z : ZMod p} (hz : z ∈ I) (hq : q.eval z ≠ 0)
    (hq' : q'.eval z ≠ 0) : v z = w z := by
  have := hv.natDegree_le
  have := hw.natDegree_le
  have := natDegree_mul_le (p := q) (q := q')
  exact sub_eq_zero.1 <| ((hv.orthogonal.mono (dvd_mul_right q q') le_rfl).sub
    (hw.orthogonal.mono (dvd_mul_left q' q) le_rfl)).eq_zero_of_light (T := {z ∈ I | v z ≠ w z})
      (fun y hy _ ne => mem_filter.2 ⟨hy, sub_ne_zero.1 ne⟩) (by omega) hz (by simp [hq, hq'])

/-- Two moduli have few roots between them. -/
theorem card_le_of_roots {differ : ZMod p → Prop} [DecidablePred differ] (hq : q ≠ 0) (hq' : q' ≠ 0)
    (deg : q.natDegree ≤ k / 100) (deg' : q'.natDegree ≤ k / 100)
    (h : ∀ z ∈ I, q.eval z ≠ 0 → q'.eval z ≠ 0 → ¬differ z) : #{z ∈ I | differ z} ≤ k / 50 := by
  refine (card_le_natDegree_of_eval_eq_zero (mul_ne_zero hq hq') fun z hz => ?_).trans
    (natDegree_mul_le.trans (by omega))
  have := h z
  simp only [mem_filter, eval_mul, mul_eq_zero] at hz ⊢
  tauto

/-- **Lemma 12.1.** A linear functional that kills the short multiples of polynomials of nearly every degree up to `b₁`
kills the long multiples of the first of them. -/
theorem hankel (Ξ : (ZMod p)[X] →ₗ[ZMod p] ZMod p) {r b₁ : ℕ} (hr : r ≤ b₁) (hs : 2 * r < s) (deg : q.natDegree < r)
    (first : ∀ g : (ZMod p)[X], g.natDegree < s → Ξ (q * g) = 0)
    (every : ∀ b, r ≤ b → b ≤ b₁ → ∃ u : (ZMod p)[X], u ≠ 0 ∧ b ≤ u.natDegree + r ∧ u.natDegree < b ∧
      ∀ g : (ZMod p)[X], g.natDegree < s → Ξ (u * g) = 0)
    (g : (ZMod p)[X]) (hg : g.natDegree + 2 * r < s + b₁) : Ξ (q * g) = 0 := by
  induction n : g.natDegree using Nat.strong_induction_on generalizing g with | _ σ ih =>
  obtain short | long := lt_or_ge σ s
  · exact first g (n ▸ short)
  -- Divide `g` by one of the given polynomials, of degree as close to that of `g` as possible.
  obtain ⟨u, ne, lower, upper, kills⟩ := every (min σ b₁) (by omega) (by omega)
  have monic := monic_mul_leadingCoeff_inv ne
  have same := natDegree_mul_leadingCoeff_inv u ne
  have rest := (natDegree_modByMonic_le g monic).trans_eq same
  have quot := natDegree_divByMonic g monic
  have split : q * g = q * (g %ₘ (u * C u.leadingCoeff⁻¹)) +
      u * (C u.leadingCoeff⁻¹ * (q * (g /ₘ (u * C u.leadingCoeff⁻¹)))) := by
    linear_combination -q * modByMonic_add_div g (u * C u.leadingCoeff⁻¹)
  rw [split, map_add, ih _ (by omega) _ (by omega) rfl,
    kills _ ((natDegree_C_mul_le _ _).trans_lt (natDegree_mul_le.trans_lt (by omega))), add_zero]

end ShamirLeakage
