import Proof.Defs

/-! # Roots, parity, points and the Moebius map -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

theorem g_ne_zero (x : C.F) : g C x ≠ 0 := Curve.cubic_ne_zero x

theorem ringChar_ne_two : ringChar C.F ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; have := C.three_lt_p; omega

theorem neg_one_not_isSquare : ¬IsSquare (-1 : C.F) :=
  fun h => ZMod.exists_sq_eq_neg_one_iff.1 h C.p_mod_four

theorem chi_neg_one : quadraticChar C.F (-1) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.2 neg_one_not_isSquare

theorem isSquare_neg_iff {a : C.F} (h : a ≠ 0) : IsSquare (-a) ↔ ¬IsSquare a := by
  rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.2 h), ← quadraticChar_neg_one_iff_not_isSquare,
    ← neg_one_mul a, map_mul, chi_neg_one]
  constructor <;> intro h <;> linarith

theorem root_sq_eq (a : C.F) : root a ^ 2 = a * a ^ (C.p / 2) := by
  have := C.p_mod_four
  rw [root, ← pow_mul, ← pow_succ']
  congr 1; omega

theorem root_sq_of_isSquare {a : C.F} (h : IsSquare a) : root a ^ 2 = a := by
  by_cases h0 : a = 0
  · rw [root_sq_eq, h0, zero_mul]
  · obtain ⟨r, hr⟩ := h
    rw [root_sq_eq, (ZMod.euler_criterion C.p h0).1 ⟨r, hr⟩, mul_one]

theorem root_sq_of_not {a : C.F} (h : ¬IsSquare a) : root a ^ 2 = -a := by
  have h0 : a ≠ 0 := by rintro rfl; exact h ⟨0, by simp⟩
  rcases ZMod.pow_div_two_eq_neg_one_or_one C.p h0 with e | e
  · exact absurd ((ZMod.euler_criterion C.p h0).2 e) h
  · rw [root_sq_eq, e]; ring

theorem root_sq_iff (a : C.F) : root a ^ 2 = a ↔ IsSquare a :=
  ⟨fun h => ⟨root a, by rw [← sq, h]⟩, root_sq_of_isSquare⟩

theorem root_ne_zero {a : C.F} (h : a ≠ 0) : root a ≠ 0 := pow_ne_zero _ h

theorem root_zero : root (0 : C.F) = 0 := by
  have := C.p_mod_four
  exact zero_pow (by omega)

theorem odd_neg_iff {a : C.F} (h : a ≠ 0) : odd (-a) ↔ ¬odd a := by
  have := C.p_mod_four
  have h1 := ZMod.val_lt a
  unfold odd
  rw [ZMod.neg_val, if_neg h]
  omega

theorem not_odd_zero : ¬odd (0 : C.F) := by simp [odd]

theorem card_F : Fintype.card C.F = C.p := ZMod.card _

theorem card_odd_add : #{t : C.F | odd t} + #{t : C.F | ¬odd t} = C.p := by
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, card_F]

theorem card_even_eq : #{t : C.F | ¬odd t} = #{t : C.F | odd t} + 1 := by
  have h0 : (0 : C.F) ∈ ({t : C.F | ¬odd t} : Finset C.F) := by simp [not_odd_zero]
  rw [← Finset.card_erase_add_one h0]
  congr 1
  refine Finset.card_bij (fun t _ => -t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact (odd_neg_iff ht.1).2 ht.2
  · intro a _ b _ h; exact neg_injective h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have h : t ≠ 0 := fun e => not_odd_zero (e ▸ ht)
    refine ⟨-t, ?_, neg_neg t⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨neg_ne_zero.2 h, fun e => (odd_neg_iff h).1 e ht⟩

theorem card_odd : #{t : C.F | odd t} = (C.p - 1) / 2 := by
  have := card_odd_add (C := C); have := card_even_eq (C := C); omega

theorem card_even : #{t : C.F | ¬odd t} = (C.p + 1) / 2 := by
  have := card_odd_add (C := C); have := card_even_eq (C := C); omega

theorem rootPar_sq {a : C.F} (o : Prop) : Consts.rootPar a o ^ 2 = if IsSquare a then a else -a := by
  have e : Consts.rootPar a o ^ 2 = root a ^ 2 := by
    unfold Consts.rootPar; split_ifs <;> ring
  rw [e]
  split_ifs with h
  · exact root_sq_of_isSquare h
  · exact root_sq_of_not h

theorem odd_rootPar {a : C.F} (h : a ≠ 0) (o : Prop) : odd (Consts.rootPar a o) ↔ o := by
  unfold Consts.rootPar
  split_ifs with e
  · exact e
  · rw [odd_neg_iff (root_ne_zero h)]; tauto

theorem Reps.toPt_eq {P : C.Point} {T} (h : Reps P T) : toPt T = P := by
  obtain ⟨X, Y, Z⟩ := T
  rcases h with ⟨h0, -, -, hZ⟩ | ⟨x, y, ⟨hn, rfl⟩, hZ, hX, hY⟩
  · simp only at hZ
    simp [toPt, hZ, h0]
  · simp only at hZ hX hY
    have e1 : X / Z = x := by rw [hX]; field_simp
    have e2 : Y / Z = y := by rw [hY]; field_simp
    subst e1 e2
    simp only [toPt, if_neg hZ]
    rw [dif_pos hn]

theorem isAff_xOf_yOf {P : C.Point} (h : P ≠ 0) : IsAff P (xOf P) (yOf P) := by
  obtain ⟨x, y, hn, rfl⟩ := exists_isAff h
  exact ⟨hn, rfl⟩

theorem IsAff.xOf_eq {P : C.Point} {x y : C.F} (h : IsAff P x y) : xOf P = x ∧ yOf P = y :=
  (isAff_xOf_yOf h.ne_zero).unique h

theorem reps_of_eqn {X Y Z : C.F} (hZ : Z ≠ 0) (h : (Y / Z) ^ 2 = g C (X / Z)) :
    Reps (toPt (X, Y, Z)) (X, Y, Z) ∧ IsAff (toPt (X, Y, Z)) (X / Z) (Y / Z) := by
  obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (C := C) h
  have hr : Reps P (X, Y, Z) :=
    Or.inr ⟨_, _, hP, hZ, (div_mul_cancel₀ X hZ).symm, (div_mul_cancel₀ Y hZ).symm⟩
  rw [hr.toPt_eq]
  exact ⟨hr, hP⟩

theorem toPt_neg (X Y Z : C.F) : toPt (-X, Y, -Z) = -toPt (X, Y, Z) := by
  by_cases hZ : Z = 0
  · simp [toPt, hZ]
  by_cases h : (Y / Z) ^ 2 = g C (X / Z)
  · have h1 := (reps_of_eqn hZ h).2.neg
    have h2 := (reps_of_eqn (X := -X) (Y := Y) (neg_ne_zero.2 hZ)
      (by rw [neg_div_neg_eq, div_neg, neg_sq]; exact h)).2
    rw [neg_div_neg_eq, div_neg] at h2
    exact h2.point_eq h1
  · have n1 : ¬(short (-3 : C.F) C.b).Nonsingular (X / Z) (Y / Z) := fun hn =>
      h ((short_equation_iff _ _).1 hn.1)
    have n2 : ¬(short (-3 : C.F) C.b).Nonsingular (-X / -Z) (Y / -Z) := fun hn => h (by
      have := (short_equation_iff _ _).1 hn.1
      rw [neg_div_neg_eq, div_neg, neg_sq] at this
      exact this)
    simp only [toPt, if_neg hZ, if_neg (neg_ne_zero.2 hZ)]
    rw [dif_neg n1, dif_neg n2, neg_zero]

theorem sum_chi_g : ∑ x : C.F, quadraticChar C.F (g C x) = -trace C := by
  have h := card_eq_sum (a := (-3 : C.F)) (b := (C.b : C.F)) C.two_ne_zero' C.disc_ne
  rw [C.card_eq, card_F] at h
  have h' : (C.n : ℤ) = C.p + 1 + ∑ x : C.F, quadraticChar C.F (g C x) := h
  unfold trace; linarith

theorem card_point : Fintype.card C.Point = C.n := by
  rw [← Nat.card_eq_fintype_card]; exact C.card_eq

namespace Consts
variable (k : Consts C)

theorem b_eq : (C.b : C.F) = 2 * k.x0 + k.eta := k.x0_eq.symm

/-- The constants lie on a conic. -/
theorem conic : k.x0 ^ 2 + k.x0 * k.eta + k.eta ^ 2 = 1 := by
  have h2 := C.two_ne_zero'
  have h4 : (2 * 2 : C.F) ≠ 0 := mul_ne_zero h2 h2
  apply mul_left_cancel₀ h4
  have := k.eta_sq
  rw [k.b_eq] at this
  linear_combination this

theorem g_x0 : g C k.x0 = k.eta ^ 3 := by
  unfold g; rw [k.b_eq]
  linear_combination (k.x0 - k.eta) * k.conic

theorem eta_ne_zero : k.eta ≠ 0 := fun h => g_ne_zero k.x0 (by rw [k.g_x0, h]; ring)

theorem g_x1 : g C k.x1 = -k.eta ^ 3 := by
  unfold g x1; rw [k.b_eq]
  linear_combination (k.x0 + 2 * k.eta) * k.conic

/-- The Moebius identity. -/
theorem moebius {W : C.F} (h : W ≠ 0) :
    W ^ 3 * g C (k.x1 - k.eta / W) = -g C (k.x0 + k.eta * W) := by
  have e : W ^ 3 * g C (k.x1 - k.eta / W)
      = (k.x1 * W - k.eta) ^ 3 - 3 * W ^ 2 * (k.x1 * W - k.eta) + C.b * W ^ 3 := by
    unfold g; field_simp; ring
  rw [e]
  unfold g x1; rw [k.b_eq]
  linear_combination (W ^ 3 * (k.x0 + 2 * k.eta) - 3 * k.eta * W ^ 2 + 3 * k.eta * W
    + (k.x0 - k.eta)) * k.conic

theorem isSquare_eta_cube : IsSquare (k.eta ^ 3) := k.eta_isSquare.pow 3

theorem x_ne_x1 {P : C.Point} (h : P ≠ 0) : xOf P ≠ k.x1 := by
  intro e
  have h1 : yOf P ^ 2 = g C (xOf P) := (isAff_xOf_yOf h).eqn
  rw [e, k.g_x1] at h1
  exact (isSquare_neg_iff (pow_ne_zero 3 k.eta_ne_zero)).1 ⟨yOf P, by rw [← h1, sq]⟩
    k.isSquare_eta_cube
end Consts

end HashToGroup.Proof
