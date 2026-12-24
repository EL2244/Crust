import Mathlib
import Shared.Algebra.Codes.Bivariate

/-! # The Polishchuk–Spielman lemma

If one polynomial in two variables divides another on enough rows and on enough columns, then it divides it.
We remove common factors one at a time, and find each of them by counting dimensions, in place of the usual resultant. -/

open Finset

namespace Polynomial.Bivariate

variable {F : Type*} [Field F] {E M G H : F[X][X]}

/-! ## Common factors -/

/-- Gauss's lemma: if `G` has no factor in `F[X]`, then factors from `F[X]` do not help it to divide. -/
theorem dvd_of_dvd_C_mul (hG : ∀ π : F[X], Prime π → ¬C π ∣ G) {c : F[X]} (hc : c ≠ 0) (h : G ∣ C c * H) : G ∣ H := by
  induction c using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hc
  | h₂ c hu => exact (hu.map C).dvd_mul_left.1 h
  | h₃ c π hc0 hπ ih =>
    obtain ⟨u, hu⟩ := h
    rw [map_mul, mul_assoc] at hu
    obtain ⟨w, rfl⟩ := ((prime_C_iff.2 hπ).dvd_or_dvd ⟨_, hu.symm⟩).resolve_left (hG π hπ)
    exact ih hc0 ⟨w, mul_left_cancel₀ (C_ne_zero.2 hπ.ne_zero) (hu.trans (mul_left_comm _ _ _))⟩

/-- If `E` divides `φ M` for a nonzero `φ` of smaller degree in `Y`, then `E` and `M` have a common factor that involves `Y`. -/
theorem exists_common_factor {φ : F[X][X]} (h0 : φ ≠ 0) (hdeg : φ.natDegree < E.natDegree) (h : E ∣ φ * M) :
    ∃ G : F[X][X], 0 < G.natDegree ∧ G ∣ E ∧ G ∣ M := by
  classical
  -- `I` is the ideal of `E` and `M`, with denominators from `F[X]` allowed. `G` is a least nonzero member.
  let I (H : F[X][X]) : Prop := ∃ c : F[X], c ≠ 0 ∧ ∃ a b, C c * H = a * E + b * M
  have hE : I E := ⟨1, one_ne_zero, 1, 0, by simp⟩
  have hM : I M := ⟨1, one_ne_zero, 0, 1, by simp⟩
  have ex1 : ∃ n G, G ≠ 0 ∧ I G ∧ G.natDegree = n := ⟨_, E, by rintro rfl; simp at hdeg, hE, rfl⟩
  have ex2 : ∃ m G, G ≠ 0 ∧ I G ∧ G.natDegree = Nat.find ex1 ∧ G.leadingCoeff.natDegree = m :=
    let ⟨G, a, b, c⟩ := Nat.find_spec ex1; ⟨_, G, a, b, c, rfl⟩
  obtain ⟨G, hG0, ⟨c, hc, a, b, hG⟩, hn, hm⟩ := Nat.find_spec ex2
  have hl : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG0
  have primitive (π : F[X]) (hπ : Prime π) : ¬C π ∣ G := by
    rintro ⟨G', rfl⟩
    have hG' : G' ≠ 0 := right_ne_zero_of_mul hG0
    have := Nat.find_min' ex2 ⟨G', hG', ⟨c * π, mul_ne_zero hc hπ.ne_zero, a, b, by rw [map_mul, mul_assoc, hG]⟩,
      by rw [← hn, natDegree_C_mul hπ.ne_zero], rfl⟩
    rw [← hm, leadingCoeff_mul, leadingCoeff_C, natDegree_mul hπ.ne_zero (leadingCoeff_ne_zero.2 hG')] at this
    have hconst := eq_C_of_natDegree_eq_zero (show π.natDegree = 0 by omega)
    refine hπ.not_isUnit (hconst ▸ (IsUnit.mk0 _ fun e => hπ.ne_zero ?_).map C)
    rw [hconst, e, map_zero]
  have divides (n : ℕ) : ∀ H : F[X][X], H.natDegree < n → I H → G ∣ H := by
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro H hHn hH
      rcases eq_or_ne H 0 with rfl | hH0
      · exact dvd_zero _
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (hn.trans_le (Nat.find_min' ex1 ⟨H, hH0, hH, rfl⟩))
      have hlH : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hH0
      obtain ⟨c', hc', a', b', hH⟩ := hH
      refine dvd_of_dvd_C_mul primitive hl ?_
      suffices G ∣ C G.leadingCoeff * H - monomial s H.leadingCoeff * G by
        simpa using dvd_add this (dvd_mul_left G (monomial s H.leadingCoeff))
      by_cases hz : C G.leadingCoeff * H - monomial s H.leadingCoeff * G = 0
      · rw [hz]; exact dvd_zero _
      refine ih _ ?_ ⟨c * c', mul_ne_zero hc hc', C G.leadingCoeff * C c * a' - monomial s H.leadingCoeff * C c' * a,
        C G.leadingCoeff * C c * b' - monomial s H.leadingCoeff * C c' * b, ?_⟩
      · have := natDegree_lt_natDegree hz (degree_sub_lt_left
          (by rw [degree_mul, degree_mul, degree_C hl, degree_monomial _ hlH, degree_eq_natDegree hH0, degree_eq_natDegree hG0,
            hs, zero_add, Nat.cast_add, add_comm])
          (mul_ne_zero (C_ne_zero.2 hl) hH0)
          (by rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_monomial, mul_comm]))
        rw [natDegree_C_mul hl] at this
        omega
      · rw [map_mul]
        linear_combination C G.leadingCoeff * C c * hH - monomial s H.leadingCoeff * C c' * hG
  refine ⟨G, ?_, divides _ E (Nat.lt_succ_self _) hE, divides _ M (Nat.lt_succ_self _) hM⟩
  obtain ⟨u, hu⟩ := h
  have hcG : C c * G ≠ 0 := mul_ne_zero (C_ne_zero.2 hc) hG0
  have := natDegree_le_of_dvd (p := E) (q := φ * (C c * G)) ⟨φ * a + b * u, by linear_combination φ * hG + b * hu⟩
    (mul_ne_zero h0 hcG)
  rw [natDegree_mul h0 hcG, natDegree_C_mul hc] at this
  omega

/-! ## Divisibility on lines -/

/-- On each of `n` or more lines `X = x`, `M` is `E` times a polynomial of degree at most `d`. -/
def DividesOnLines (E M : F[X][X]) (d n : ℕ) : Prop :=
  ∃ A : Finset F, n ≤ #A ∧ ∀ x ∈ A, ∃ Q : F[X], Q.natDegree ≤ d ∧ atX x M = atX x E * Q

/-- Cancelling a common factor loses only the lines on which it vanishes. -/
theorem DividesOnLines.cancel {d n : ℕ} (hG : G ≠ 0) (h : DividesOnLines (G * E) (G * M) d ((swap G).natDegree + n)) :
    DividesOnLines E M d n := by
  classical
  obtain ⟨A, hA, h⟩ := h
  have bad := card_le_of_atX_eq_zero hG (S := {x ∈ A | atX x G = 0}) fun x hx => (mem_filter.1 hx).2
  have := card_filter_add_card_filter_not (s := A) fun x => atX x G = 0
  refine ⟨{x ∈ A | ¬atX x G = 0}, by omega, fun x hx => ?_⟩
  obtain ⟨Q, hQ, e⟩ := h x (mem_filter.1 hx).1
  exact ⟨Q, hQ, mul_left_cancel₀ (mem_filter.1 hx).2 (by rwa [map_mul, map_mul, mul_assoc] at e)⟩

/-- A bound on the degree in `Y` that holds on enough lines holds outright. -/
theorem DividesOnLines.natDegree_le {d n : ℕ} (h : DividesOnLines E M d n) (hn : (swap M).natDegree < n) :
    M.natDegree ≤ E.natDegree + d := by
  obtain ⟨A, hA, h⟩ := h
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A (fun x hx => ?_) (by have := natDegree_coeff_le M j; omega)
  obtain ⟨Q, hQ, e⟩ := h x hx
  rw [← coeff_atX, e]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_atX_le x E) hQ)).trans_lt hj)

/-- The count: with `v` lines to spare, there are more pairs `(φ₁, φ₂)` of small degree than conditions for `φ₁ E + φ₂ M = 0`. -/
theorem DividesOnLines.exists_common_factor {d d' v : ℕ} (h : DividesOnLines E M d ((swap E).natDegree + (d' + v)))
    (hM : (swap M).natDegree ≤ (swap E).natDegree + d')
    (hv : (E.natDegree + d) * (swap E).natDegree < E.natDegree * v) : ∃ G : F[X][X], 0 < G.natDegree ∧ G ∣ E ∧ G ∣ M := by
  have hk : 0 < E.natDegree := Nat.pos_of_ne_zero fun e => by simp [e] at hv
  have hv0 : 0 < v := Nat.pos_of_ne_zero fun e => by simp [e] at hv
  obtain ⟨A', hA', h⟩ := h
  obtain ⟨A, hAA', hA⟩ := exists_subset_card_eq hA'
  choose Q hQ hMQ using fun x : A => h x (hAA' x.2)
  let S₁ := range (d' + v) ×ˢ range (E.natDegree + d)
  let S₂ := range v ×ˢ range E.natDegree
  have box {a b : ℕ} (c : (range a ×ˢ range b : Finset (ℕ × ℕ)) → F) :
      (swap (ofCoeffs _ c)).natDegree ≤ a - 1 ∧ (ofCoeffs _ c).natDegree ≤ b - 1 :=
    ⟨natDegree_swap_ofCoeffs_le fun m hm => Nat.le_sub_one_of_lt (mem_range.1 (mem_product.1 hm).1),
      natDegree_ofCoeffs_le fun m hm => Nat.le_sub_one_of_lt (mem_range.1 (mem_product.1 hm).2)⟩
  let L : (S₁ → F) × (S₂ → F) →ₗ[F] A × Fin (E.natDegree + d) → F :=
    { toFun := fun c z => (atX z.1.1 (ofCoeffs S₁ c.1) + atX z.1.1 (ofCoeffs S₂ c.2) * Q z.1).coeff z.2
      map_add' := fun c c' => by
        ext z; simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, coeff_add, Pi.add_apply]; ring
      map_smul' := fun a c => by
        ext z
        simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul, atX_smul, smul_mul_assoc, ← smul_add, coeff_smul,
          Pi.smul_apply, RingHom.id_apply] }
  obtain ⟨c, hc, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    simp only [S₁, S₂, card_product, card_range, hA]
    linarith))
  obtain ⟨x₁, y₁⟩ : (swap (ofCoeffs S₁ c.1)).natDegree ≤ _ ∧ (ofCoeffs S₁ c.1).natDegree ≤ _ := box c.1
  obtain ⟨x₂, y₂⟩ : (swap (ofCoeffs S₂ c.2)).natDegree ≤ _ ∧ (ofCoeffs S₂ c.2).natDegree ≤ _ := box c.2
  have onLines (x : A) : atX x.1 (ofCoeffs S₁ c.1) + atX x.1 (ofCoeffs S₂ c.2) * Q x = 0 := Polynomial.ext fun j => by
    by_cases hj : j < E.natDegree + d
    · exact congrFun (LinearMap.mem_ker.1 hc) (x, ⟨j, hj⟩)
    refine coeff_eq_zero_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ (natDegree_mul_le.trans_lt ?_)))
    · have := natDegree_atX_le x.1 (ofCoeffs S₁ c.1); omega
    · have := natDegree_atX_le x.1 (ofCoeffs S₂ c.2); have := hQ x; omega
  have rel : ofCoeffs S₁ c.1 * E + ofCoeffs S₂ c.2 * M = 0 := by
    by_contra hne
    refine not_lt.2 (card_le_of_atX_eq_zero hne (S := A) fun x hx => ?_) ?_
    · rw [map_add, map_mul, map_mul, hMQ ⟨x, hx⟩]
      linear_combination atX x E * onLines ⟨x, hx⟩
    · rw [map_add, map_mul, map_mul]
      exact (natDegree_add_le _ _).trans_lt (max_lt (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega)))
  refine Bivariate.exists_common_factor (φ := ofCoeffs S₂ c.2) (fun h₂ => h0 ?_) (by omega)
    ⟨-ofCoeffs S₁ c.1, by linear_combination rel⟩
  rw [h₂, zero_mul, add_zero] at rel
  exact Prod.ext (eq_zero_of_ofCoeffs_eq_zero ((mul_eq_zero.1 rel).resolve_right fun e => by simp [e] at hk))
    (eq_zero_of_ofCoeffs_eq_zero h₂)

/-- The lemma with exact degrees, and with `u` and `v` lines to spare in the two directions. -/
theorem dvd_of_dividesOnLines {d d' u v : ℕ} (hE : E ≠ 0) (hY : M.natDegree ≤ E.natDegree + d)
    (hX : (swap M).natDegree ≤ (swap E).natDegree + d')
    (h : DividesOnLines E M d ((swap E).natDegree + (d' + v)))
    (h' : DividesOnLines (swap E) (swap M) d' (E.natDegree + (d + u)))
    (huv : (E.natDegree + d) * ((swap E).natDegree + d') < u * v) : E ∣ M := by
  induction hn : E.natDegree + (swap E).natDegree using Nat.strong_induction_on generalizing E M with
  | _ n ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · exact dvd_zero _
    by_cases hconst : n = 0
    · have e1 := eq_C_of_natDegree_eq_zero (show E.natDegree = 0 by omega)
      have e2 := eq_C_of_natDegree_eq_zero (show (E.coeff 0).natDegree = 0 by have := natDegree_coeff_le E 0; omega)
      rw [e2] at e1
      exact IsUnit.dvd (e1 ▸ ((IsUnit.mk0 _ fun e => hE (by rw [e1, e, map_zero, map_zero])).map C).map C)
    obtain ⟨G, hG, ⟨E, rfl⟩, M, rfl⟩ : ∃ G : F[X][X], 0 < G.natDegree + (swap G).natDegree ∧ G ∣ E ∧ G ∣ M := by
      by_cases h1 : (E.natDegree + d) * (swap E).natDegree < E.natDegree * v
      · obtain ⟨G, hG, rest⟩ := h.exists_common_factor hX h1
        exact ⟨G, by omega, rest⟩
      by_cases h2 : ((swap E).natDegree + d') * E.natDegree < (swap E).natDegree * u
      · obtain ⟨G, hG, hGE, hGM⟩ := DividesOnLines.exists_common_factor (E := swap E) (M := swap M) (d := d') (d' := d)
          (v := u) (by rwa [swap_swap_apply]) (by rwa [swap_swap_apply, swap_swap_apply]) (by rwa [swap_swap_apply])
        exact ⟨swap G, by rw [swap_swap_apply]; omega, swap_swap_apply E ▸ _root_.map_dvd swap hGE,
          swap_swap_apply M ▸ _root_.map_dvd swap hGM⟩
      exfalso
      rw [not_lt] at h1 h2
      have hu : 0 < u := Nat.pos_of_ne_zero fun e => by simp [e] at huv
      have hv : 0 < v := Nat.pos_of_ne_zero fun e => by simp [e] at huv
      generalize E.natDegree = k, (swap E).natDegree = k' at h1 h2 huv hn
      have hk : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e] at h2; omega
      have hk' : 0 < k' := Nat.pos_of_ne_zero fun e => by simp [e] at h1; omega
      linarith [Nat.mul_le_mul h1 h2, Nat.mul_lt_mul_of_pos_left huv (Nat.mul_pos hk hk')]
    have hG0 := left_ne_zero_of_mul hE
    have degY {P : F[X][X]} (hP : G * P ≠ 0) := natDegree_mul hG0 (right_ne_zero_of_mul hP)
    have degX {P : F[X][X]} (hP : G * P ≠ 0) :
        (swap (G * P)).natDegree = (swap G).natDegree + (swap P).natDegree := by
      rw [map_mul, natDegree_mul (swap_ne_zero hG0) (swap_ne_zero (right_ne_zero_of_mul hP))]
    simp only [degY hE, degY hM, degX hE, degX hM] at hY hX h h' huv hn
    rw [add_assoc] at h h'
    rw [map_mul, map_mul] at h'
    exact mul_dvd_mul_left G (ih _ (by omega) (right_ne_zero_of_mul hE) (by omega) (by omega) (h.cancel hG0)
      (DividesOnLines.cancel (swap_ne_zero hG0) (by rwa [swap_swap_apply]))
      (lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) huv) rfl)

/-- **The Polishchuk–Spielman lemma.** Let `E ≠ 0` have degrees at most `kX` and `kY`, and `M` at most `kX + dX` and `kY + dY`.
Suppose that `M / E` is a polynomial of degree at most `dY` on each line `X = x` with `x ∈ A`, and one of degree at most `dX` on
each line `Y = y` with `y ∈ B`. If `(kX + dX) / |A| + (kY + dY) / |B| < 1`, then `M / E` is a polynomial of degrees at most
`dX` and `dY`. -/
theorem polishchuk_spielman {kX kY dX dY : ℕ} {A B : Finset F} (hE : E ≠ 0)
    (hEX : (swap E).natDegree ≤ kX) (hEY : E.natDegree ≤ kY)
    (hMX : (swap M).natDegree ≤ kX + dX) (hMY : M.natDegree ≤ kY + dY)
    (hA : ∀ x ∈ A, ∃ Q : F[X], Q.natDegree ≤ dY ∧ atX x M = atX x E * Q)
    (hB : ∀ y ∈ B, ∃ Q : F[X], Q.natDegree ≤ dX ∧ atX y (swap M) = atX y (swap E) * Q)
    (hsize : (kX + dX) * #B + (kY + dY) * #A < #A * #B) :
    ∃ P : F[X][X], M = E * P ∧ (swap P).natDegree ≤ dX ∧ P.natDegree ≤ dY := by
  have ltA : kX + dX < #A := Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt hsize)
  have ltB : kY + dY < #B := Nat.lt_of_mul_lt_mul_right ((Nat.le_add_left _ _).trans_lt (hsize.trans_eq (mul_comm _ _)))
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ltA.le
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le ltB.le
  have hY := DividesOnLines.natDegree_le ⟨A, le_rfl, hA⟩ (hMX.trans_lt ltA)
  have hX := DividesOnLines.natDegree_le ⟨B, le_rfl, hB⟩ (by rw [swap_swap_apply]; exact hMY.trans_lt ltB)
  have huv : (kY + dY) * (kX + dX) < u * v := by rw [hu, hv] at hsize; linarith
  obtain ⟨P, rfl⟩ := dvd_of_dividesOnLines (u := u) (v := v) hE hY hX ⟨A, by omega, hA⟩ ⟨B, by omega, hB⟩
    (lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) huv)
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨0, rfl, by simp, by simp⟩
  rw [natDegree_mul hE hP] at hY
  rw [map_mul, natDegree_mul (swap_ne_zero hE) (swap_ne_zero hP)] at hX
  exact ⟨P, rfl, by omega, by omega⟩

/-- The quotient agrees with the given quotients on all but as many lines as the degree of `E` in `X`. -/
theorem card_atX_ne_le [DecidableEq F[X]] {P : F[X][X]} (hE : E ≠ 0) {A : Finset F} {Q : F → F[X]}
    (h : ∀ x ∈ A, atX x (E * P) = atX x E * Q x) : #{x ∈ A | atX x P ≠ Q x} ≤ (swap E).natDegree :=
  card_le_of_atX_eq_zero hE fun x hx => Classical.byContradiction fun h0 =>
    (mem_filter.1 hx).2 (mul_left_cancel₀ h0 ((map_mul _ _ _).symm.trans (h x (mem_filter.1 hx).1)))

end Polynomial.Bivariate
