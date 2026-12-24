import Proof.Derive.Inverse

/-! # Mixing the two inputs -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

/-- The bijection (a, b) ↦ (a + b, a + 2b). -/
def mix (ab : C.F × C.F) : C.F × C.F := (ab.1 + ab.2, ab.1 + ab.2 + ab.2)
/-- Its inverse. -/
def unmix (st : C.F × C.F) : C.F × C.F := (st.1 - (st.2 - st.1), st.2 - st.1)

theorem unmix_mix (ab : C.F × C.F) : unmix (mix ab) = ab := by
  ext <;> simp [mix, unmix]

theorem mix_unmix (st : C.F × C.F) : mix (unmix st) = st := by
  ext <;> simp [mix, unmix]

theorem eq_of_sq_eq_of_odd_iff {a b : C.F} (h : a ^ 2 = b ^ 2) (ho : odd a ↔ odd b) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e
  · exact e
  · by_cases hb : b = 0
    · rw [e, hb, neg_zero]
    · rw [e, odd_neg_iff hb] at ho; tauto

namespace Consts
variable (k : Consts C)

/-- The map of the specification: mix, then lines 1 to 5. -/
noncomputable def mapMixed (ab : C.F × C.F) : C.Point := k.mapCore (mix ab)
/-- Its sampler. -/
noncomputable def sampleMixed (P : C.Point) (c : Bool × C.F) : Option (C.F × C.F) := (k.sampleCore P c).map unmix

theorem fibre_mapMixed (P : C.Point) : fibre k.mapMixed P = fibre k.mapCore P := by
  unfold fibre
  refine Finset.card_bij (fun ab _ => mix ab) ?_ ?_ ?_
  · intro ab h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    exact h
  · intro a _ b _ h; rw [← unmix_mix a, h, unmix_mix]
  · intro st h
    refine ⟨unmix st, ?_, mix_unmix st⟩
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rw [mapMixed, mix_unmix]; exact h

theorem tv_mapMixed : tv k.mapMixed = tv k.mapCore := by
  simp only [tv, fibre_mapMixed]

theorem sampleMixed_exact {P : C.Point} (h : P ≠ 0) (hx : ¬k.IsP0 P) :
    ExactOn k.mapMixed Set.univ P (k.sampleMixed P) := by
  obtain ⟨h1, h2⟩ := k.sampleCore_exact h hx
  refine ⟨fun ω a e => ⟨trivial, ?_⟩, fun a _ e => ?_⟩
  · obtain ⟨st, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [mapMixed, mix_unmix]; exact (h1 ω st e1).2
  · obtain ⟨ω, e1, hu⟩ := h2 (mix a) trivial e
    refine ⟨ω, by simp [sampleMixed, e1, unmix_mix], fun ω' e' => hu ω' ?_⟩
    obtain ⟨st, e2, rfl⟩ := Option.map_eq_some_iff.1 e'
    rw [mix_unmix]; exact e2

theorem sampleMixed_sound {P : C.Point} (h : P ≠ 0) {c ab} (e : k.sampleMixed P c = some ab) : k.mapMixed ab = P := by
  obtain ⟨st, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [mapMixed, mix_unmix]; exact k.sampleCore_sound h e1

/-- The four ways in which an input reaches a point. -/
theorem mapCore_cases (s t : C.F) :
    (¬odd s ∧ k.x0 + k.eta * -s ^ 2 = xOf (k.mapCore (s, t))) ∨
    (k.x0 + k.eta * t ^ 2 = xOf (k.mapCore (s, t)) ∧ yOf (k.mapCore (s, t)) =
      if odd t then -root (g C (xOf (k.mapCore (s, t)))) else root (g C (xOf (k.mapCore (s, t))))) ∨
    (odd s ∧ s ≠ 0 ∧ k.x1 - k.eta / -s ^ 2 = xOf (k.mapCore (s, t))) ∨
    (t ≠ 0 ∧ k.x1 - k.eta / t ^ 2 = xOf (k.mapCore (s, t)) ∧
      root (g C (k.x0 + k.eta * t ^ 2)) / (t ^ 2 * t) = yOf (k.mapCore (s, t))) := by
  have H := k.mapCore_isAff s t
  by_cases hg : k.good s
  · have hA : IsSquare (g C (k.x0 + k.eta * -s ^ 2)) := by
      have := hg; unfold good at this; convert this using 2; ring
    simp only [hg, ite_true, hA, not_true, false_or, true_and, and_true] at H
    by_cases ho : odd s
    · rw [ite_eq_left ho] at H
      refine .inr (.inr (.inl ⟨ho, ?_, (IsAff.xOf_eq H.2).1.symm⟩))
      rintro rfl; exact not_odd_zero ho
    · rw [ite_eq_right ho] at H
      exact .inl ⟨ho, (IsAff.xOf_eq H).1.symm⟩
  · simp only [hg, ite_false, false_and, or_false] at H
    by_cases hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))
    · simp only [hA, not_true, ite_false, and_true] at H
      obtain ⟨ex, ey⟩ := IsAff.xOf_eq H
      exact .inr (.inl ⟨ex.symm, by rw [ex, ey]⟩)
    · simp only [hA, not_false_iff, ite_true, and_false, ite_false] at H
      obtain ⟨ex, ey⟩ := IsAff.xOf_eq H.2
      refine .inr (.inr (.inr ⟨?_, ex.symm, ey.symm⟩))
      rintro rfl; exact H.1 (by ring)

/-- A line on which both inputs move meets each fibre at most twice, and that of P0 at most three times. -/
theorem fibre_line (σ τ : C.F → C.F) (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (P : C.Point) : fibre (fun x => k.mapCore (σ x, τ x)) P ≤ if k.IsP0 P then 3 else 2 := by
  by_cases hP : P = 0
  · have : fibre (fun x => k.mapCore (σ x, τ x)) P = 0 := by
      unfold fibre
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      rw [hP]; exact k.mapCore_ne_zero _ _
    exact this ▸ Nat.zero_le _
  have he := k.eta_ne_zero
  let A : Finset C.F := {x | ¬odd (σ x) ∧ k.x0 + k.eta * -σ x ^ 2 = xOf P}
  let B : Finset C.F := {x | k.x0 + k.eta * τ x ^ 2 = xOf P ∧ yOf P =
      if odd (τ x) then -root (g C (xOf P)) else root (g C (xOf P))}
  let D : Finset C.F := {x | (odd (σ x) ∧ σ x ≠ 0 ∧ k.x1 - k.eta / -σ x ^ 2 = xOf P) ∨
    (τ x ≠ 0 ∧ k.x1 - k.eta / τ x ^ 2 = xOf P ∧
      root (g C (k.x0 + k.eta * τ x ^ 2)) / (τ x ^ 2 * τ x) = yOf P)}
  have hdiv : ∀ a b : C.F, k.x1 - k.eta / a = xOf P → k.x1 - k.eta / b = xOf P → a = b := by
    intro a b h1 h2
    have : k.eta * a⁻¹ = k.eta * b⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]; linear_combination h2 - h1
    exact inv_injective (mul_left_cancel₀ he this)
  have hA : #A ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    simp only [A, mem_filter, mem_univ, true_and] at hx hy
    refine hσ (eq_of_sq_eq_of_odd_iff (mul_left_cancel₀ he ?_) (by tauto))
    linear_combination hy.2 - hx.2
  have hB : #B ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    simp only [B, mem_filter, mem_univ, true_and] at hx hy
    refine hτ (eq_of_sq_eq_of_odd_iff (mul_left_cancel₀ he (by linear_combination hx.1 - hy.1)) ?_)
    have hr : root (g C (xOf P)) ≠ 0 := root_ne_zero (g_ne_zero _)
    have hn : -root (g C (xOf P)) ≠ root (g C (xOf P)) := fun e =>
      mul_ne_zero C.two_ne_zero' hr (by linear_combination -e)
    have e := hx.2.symm.trans hy.2
    by_cases h1 : odd (τ x) <;> by_cases h2 : odd (τ y) <;> simp only [h1, h2, ite_true, ite_false] at e ⊢
    · exact absurd e hn
    · exact absurd e.symm hn
  have hex : ∀ a b : C.F, a ≠ 0 → -a ^ 2 ≠ b ^ 2 := fun a b ha e =>
    neg_one_not_isSquare (C := C) ⟨b / a, by field_simp; linear_combination e⟩
  have hD : #D ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    simp only [D, mem_filter, mem_univ, true_and] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hσ (eq_of_sq_eq_of_odd_iff (neg_injective (hdiv _ _ hx.2.2 hy.2.2)) (by tauto))
    · exact absurd (hdiv _ _ hx.2.2 hy.2.1) (hex _ _ hx.2.1)
    · exact absurd (hdiv _ _ hy.2.2 hx.2.1) (hex _ _ hy.2.1)
    · have e := hdiv _ _ hx.2.1 hy.2.1
      have e2 := hx.2.2.trans hy.2.2.symm
      rw [e, div_eq_mul_inv, div_eq_mul_inv] at e2
      have e3 := inv_injective (mul_left_cancel₀ (root_ne_zero (g_ne_zero _)) e2)
      exact hτ (mul_left_cancel₀ (pow_ne_zero 2 hy.1) e3)
  have hsub : ({x | k.mapCore (σ x, τ x) = P} : Finset C.F) ⊆ A ∪ B ∪ D := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have := k.mapCore_cases (σ x) (τ x)
    rw [hx] at this
    simp only [A, B, D, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hAB (hB0 : ¬k.IsP0 P) : #(A ∪ B) ≤ 1 := by
    rcases A.eq_empty_or_nonempty with e | ⟨x, hx⟩
    · rw [e, empty_union]; exact hB
    rcases B.eq_empty_or_nonempty with e | ⟨y, hy⟩
    · rw [e, union_empty]; exact hA
    exfalso
    simp only [A, B, mem_filter, mem_univ, true_and] at hx hy
    have e : -σ x ^ 2 = τ y ^ 2 := mul_left_cancel₀ he (by linear_combination hx.2 - hy.1)
    have s0 : σ x = 0 := by by_contra s0; exact hex _ _ s0 e
    have t0 : τ y = 0 := by rw [s0] at e; simpa using e.symm
    refine hB0 ⟨by rw [← hx.2, s0]; ring, ?_⟩
    have := hy.2
    rw [t0, ite_eq_right not_odd_zero] at this
    rw [y_sq hP]; exact this.symm
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (A ∪ B) D
  have h3 := Finset.card_union_le A B
  unfold fibre
  refine le_trans (le_of_eq ?_) (h1.trans (by split_ifs with h; omega; have := hAB h; omega))
  congr

theorem fibre_line_le (σ τ : C.F → C.F) (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (P : C.Point) : fibre (fun x => k.mapCore (σ x, τ x)) P ≤ 3 :=
  (k.fibre_line σ τ hσ hτ P).trans (by split_ifs <;> omega)

theorem fibre_line_le_two (σ τ : C.F → C.F) (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    {P : C.Point} (h : ¬k.IsP0 P) : fibre (fun x => k.mapCore (σ x, τ x)) P ≤ 2 :=
  (k.fibre_line σ τ hσ hτ P).trans_eq (if_neg h)

theorem fibre_fix_left (a : C.F) (P : C.Point) : fibre (fun b => k.mapMixed (a, b)) P ≤ 3 :=
  k.fibre_line_le (fun b => a + b) (fun b => a + b + b) (add_right_injective a)
    (fun x y h => mul_left_cancel₀ C.two_ne_zero' (by linear_combination h)) P

theorem fibre_fix_right (b : C.F) (P : C.Point) : fibre (fun a => k.mapMixed (a, b)) P ≤ 3 :=
  k.fibre_line_le (fun a => a + b) (fun a => a + b + b) (add_left_injective b)
    (fun x y h => by linear_combination h) P

theorem fibre_diag (P : C.Point) : fibre (fun a => k.mapMixed (a, a)) P ≤ 3 := by
  have h3 := C.three_ne_zero'
  exact k.fibre_line_le (fun a => a + a) (fun a => a + a + a)
    (fun x y h => mul_left_cancel₀ C.two_ne_zero' (by linear_combination h))
    (fun x y h => mul_left_cancel₀ h3 (by linear_combination h)) P

theorem fibre_fix_left_two (a : C.F) {P : C.Point} (h : ¬k.IsP0 P) : fibre (fun b => k.mapMixed (a, b)) P ≤ 2 :=
  k.fibre_line_le_two (fun b => a + b) (fun b => a + b + b) (add_right_injective a)
    (fun x y h => mul_left_cancel₀ C.two_ne_zero' (by linear_combination h)) h

theorem fibre_fix_right_two (b : C.F) {P : C.Point} (h : ¬k.IsP0 P) : fibre (fun a => k.mapMixed (a, b)) P ≤ 2 :=
  k.fibre_line_le_two (fun a => a + b) (fun a => a + b + b) (add_left_injective b)
    (fun x y h => by linear_combination h) h

theorem fibre_diag_two {P : C.Point} (h : ¬k.IsP0 P) : fibre (fun a => k.mapMixed (a, a)) P ≤ 2 := by
  have h3 := C.three_ne_zero'
  exact k.fibre_line_le_two (fun a => a + a) (fun a => a + a + a)
    (fun x y h => mul_left_cancel₀ C.two_ne_zero' (by linear_combination h))
    (fun x y h => mul_left_cancel₀ h3 (by linear_combination h)) h

end Consts

end HashToGroup.Proof
