import Proof.Instances

/-! # The point P0 and the degenerate lines -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

namespace Consts
variable (k : Consts C)

/-- The point P0: abscissa x0, ordinate the principal root of eta^3. -/
noncomputable def base : C.Point := toPt (k.x0, root (k.eta ^ 3), 1)

theorem base_isAff : IsAff k.base k.x0 (root (k.eta ^ 3)) :=
  (plain_pt (by rw [k.g_x0]; exact root_sq_of_isSquare k.isSquare_eta_cube)).2

theorem base_ne_zero : k.base ≠ 0 := k.base_isAff.ne_zero

theorem isP0_iff {P : C.Point} (h : P ≠ 0) : k.IsP0 P ↔ P = k.base := by
  rw [eq_comm, eq_iff_coords k.base_isAff h, IsP0]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx.symm, by rw [← hy, ← yOf_sq h, hx, k.g_x0]⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx.symm, by rw [← yOf_sq h, ← hx, k.g_x0, hy]⟩

theorem good_zero : k.good 0 := by unfold good; simpa using k.isSquare_g_x0

/-- On the line s = 0 the output is P0 or -P0, by the parity of t. -/
theorem mapCore_s_zero (t : C.F) : k.mapCore (0, t) = if odd t then -k.base else k.base := by
  have h := (k.pt_good_even 0 t k.good_zero not_odd_zero).2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, mul_zero, add_zero, k.g_x0] at h
  split_ifs at h ⊢
  · exact h.point_eq k.base_isAff.neg
  · exact h.point_eq k.base_isAff

/-- On the line t = 0 the output is P0 exactly if s = 0 or s is not good. -/
theorem mapCore_t_zero (s : C.F) : k.mapCore (s, 0) = k.base ↔ s = 0 ∨ ¬k.good s := by
  have hB := k.base_ne_zero
  obtain ⟨ex, ey⟩ := IsAff.xOf_eq k.base_isAff
  by_cases hg : k.good s
  · simp only [hg, not_true, or_false]
    refine ⟨fun e => ?_, fun e => by rw [e, mapCore_s_zero, if_neg not_odd_zero]⟩
    by_cases ho : odd s
    · have := ((k.key_good_odd hB hg ho).1 e).1
      rw [ex, x1, add_sub_cancel_left, div_self k.eta_ne_zero] at this
      exact absurd ⟨s, by linear_combination this⟩ (neg_one_not_isSquare (C := C))
    · have := ((k.key_good_even hB hg ho).1 e).1
      simpa [ex] using this
  · simp only [hg, not_false_eq_true, or_true, iff_true]
    have h := (k.pt_bad_sq s 0 hg (by simpa using k.isSquare_g_x0)).2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, k.g_x0,
      not_odd_zero, if_false] at h
    exact h.point_eq k.base_isAff

/-- The line h1 = -h0: always P0 or -P0. -/
theorem mapMixed_neg (a : C.F) : k.mapMixed (a, -a) = if odd (-a) then -k.base else k.base := by
  rw [← mapCore_s_zero, mapMixed, mix]; simp

/-- The line h0 = -2 h1: P0 exactly if h1 = 0 or -h1 is not good. -/
theorem mapMixed_neg_two (b : C.F) : k.mapMixed (-2 * b, b) = k.base ↔ b = 0 ∨ ¬k.good (-b) := by
  rw [← neg_eq_zero, ← mapCore_t_zero, mapMixed, mix]
  simp only
  rw [show -2 * b + b = -b by ring, neg_add_cancel]

/-- On the line h0 = -2 h1, P0 has one more preimage than there are values of s that are not good. -/
theorem fibre_neg_two : fibre (fun b => k.mapMixed (-2 * b, b)) k.base = k.bad + 1 := by
  unfold fibre bad
  rw [← card_insert_of_notMem (a := (0 : C.F)) (by simp [k.good_zero])]
  refine card_bijective (fun b => -b) neg_involutive.bijective fun b => ?_
  simp only [mem_filter, mem_univ, true_and, mem_insert, mapMixed_neg_two, neg_eq_zero]

/-- On the line h1 = -h0, P0 has (p + 1)/2 preimages and -P0 the other (p - 1)/2. -/
theorem fibre_neg : fibre (fun a => k.mapMixed (a, -a)) k.base = (C.p + 1) / 2 ∧
    fibre (fun a => k.mapMixed (a, -a)) (-k.base) = (C.p - 1) / 2 := by
  have hne : -k.base ≠ k.base := fun e => by
    have := (k.base_isAff.neg.unique (e ▸ k.base_isAff : IsAff (-k.base) _ _)).2
    exact ne_neg_self' (root_ne_zero (pow_ne_zero 3 k.eta_ne_zero)) this.symm
  unfold fibre
  rw [← card_even, ← card_odd]
  constructor <;> refine card_bijective (fun b => -b) neg_involutive.bijective fun b => ?_ <;>
    by_cases o : odd (-b) <;> simp [mapMixed_neg, o, hne, hne.symm]

/-- With s fixed and good, the output is one of two opposite points, by the parity of t. -/
theorem mapCore_good {s : C.F} (hg : k.good s) (t : C.F) :
    k.mapCore (s, t) = if odd t then -k.mapCore (s, 0) else k.mapCore (s, 0) := by
  by_cases ho : odd s
  · have a := (k.pt_good_odd s t hg ho).2
    have b := (k.pt_good_odd s 0 hg ho).2
    rw [if_neg not_odd_zero] at b
    split_ifs at a ⊢
    · rw [neg_div] at a; exact a.point_eq b.neg
    · exact a.point_eq b
  · have a := (k.pt_good_even s t hg ho).2
    have b := (k.pt_good_even s 0 hg ho).2
    rw [if_neg not_odd_zero] at b
    split_ifs at a ⊢
    · exact a.point_eq b.neg
    · exact a.point_eq b

end Consts

/-! ## On bytes -/

variable [C.Layout]

theorem beNat_rev {m : ℕ} (b : Fin m → Fin 256) : beNat (fun i => (b i).rev) + beNat b + 1 = 256 ^ m := by
  have h (n : ℕ) : ∑ i : Fin n, 255 * 256 ^ (n - 1 - i) + 1 = 256 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ, add_assoc]
      have : ∑ i : Fin n, 255 * 256 ^ (n + 1 - 1 - (i.succ : ℕ)) = ∑ i : Fin n, 255 * 256 ^ (n - 1 - i) :=
        sum_congr rfl fun i _ => by congr 2; simp; omega
      rw [this, ih]; simp; ring
  rw [← h, beNat, beNat, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul, Fin.val_rev]
  congr 1; have := (b i).is_lt; omega

/-- If p = 2^bits - 1, the bitwise complement of a half reads as the negative. -/
theorem toField_rev (hp : C.p + 1 = 2 ^ C.bits) (b : Bytes C) :
    toField (fun i => (b i).rev) = -toField b := by
  have h := beNat_rev b
  rw [pow_bytes] at h
  generalize hx : beNat (fun i => (b i).rev) = x at h
  have hM : 0 < 2 ^ C.bits := by positivity
  have e : x % 2 ^ C.bits + beNat b % 2 ^ C.bits = C.p := by
    have h1 := Nat.mod_lt x hM
    have h2 := Nat.mod_lt (beNat b) hM
    have h3 : (x % 2 ^ C.bits + beNat b % 2 ^ C.bits + 1) % 2 ^ C.bits = 0 := by
      rw [add_assoc, Nat.mod_add_mod, add_left_comm, Nat.mod_add_mod, ← add_assoc, add_comm (beNat b), h,
        Nat.mul_mod_left]
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    have : c = 1 := by
      rcases c with _ | _ | c
      · omega
      · rfl
      · nlinarith
    subst this; omega
  unfold toField
  rw [hx, eq_neg_iff_add_eq_zero, ← Nat.cast_add, e, ZMod.natCast_self]

end HashToGroup.Proof
