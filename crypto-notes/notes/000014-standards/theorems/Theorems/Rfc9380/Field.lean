import Standards.Rfc9380
import Theorems.Field
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Field.MinimalAxioms

/-! Sections 2.1 and 4, and I.5: the field, and what the utility functions compute in it. -/
namespace Standards.Rfc9380
variable {p m : ℕ} [NeZero p] [GF.OddPrime p]

/-- 2.1: the vectors represent the elements of a field of characteristic `p > 3`, in a basis that begins with 1. -/
class Basis.Lawful (F : Type) {p m : ℕ} [NeZero p] [Field F] [Basis F p m] : Prop where
  three_lt : 3 < p
  left_inv : ∀ x : F, ofVector (toVector x) = x
  right_inv : ∀ v, toVector (ofVector v : F) = v
  add : ∀ (x y : F) (i : Fin m), (toVector (x + y))[i] = (toVector x)[i] + (toVector y)[i]
  one : ∀ i : Fin m, (toVector (1 : F))[i] = if i.val = 0 then 1 else 0

/-! ## The two fields of the suites -/

instance [h : Fact (3 < p)] : Basis.Lawful (GF p) where
  three_lt := h.out
  left_inv _ := rfl
  right_inv v := by ext i hi; obtain rfl : i = 0 := by omega
                    rfl
  add _ _ | 0 => rfl
  one | 0 => rfl

namespace GFp2
variable {β : GF p}

omit [NeZero p] [GF.OddPrime p] in
@[ext] theorem ext {x y : GFp2 p β} (h₁ : x.x_1 = y.x_1) (h₂ : x.x_2 = y.x_2) : x = y := by cases x; cases y; simp_all

private theorem norm_ne (h : ¬IsSquare β) {x : GFp2 p β} (hx : x ≠ 0) : x.x_1 ^ 2 - β * x.x_2 ^ 2 ≠ 0 := fun e => by
  by_cases h₂ : x.x_2 = 0
  · exact hx (ext (show _ = (0 : GF p) by simpa [h₂] using e) h₂)
  · exact h ⟨x.x_1 / x.x_2, by field_simp; linear_combination -e⟩

instance : NatCast (GFp2 p β) := ⟨fun n => ⟨n, 0⟩⟩

/-- The ring, with powers by repeated multiplication. -/
private abbrev ring : CommRing (GFp2 p β) where
  add_assoc _ _ _ := ext (add_assoc ..) (add_assoc ..)
  add_comm _ _ := ext (add_comm ..) (add_comm ..)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg ..) (sub_eq_add_neg ..)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := ext (show (_ + _) * _ + _ * (_ + _) * _ = _ * (_ + _) + _ * _ * (_ + _) by ring)
    (show (_ + _) * _ + (_ + _) * _ = _ * (_ + _) + _ * (_ + _) by ring)
  mul_comm x y := ext (show _ * _ + _ * _ * _ = _ * _ + _ * _ * _ by ring) (show _ * _ + _ * _ = _ * _ + _ * _ by ring)
  one_mul x := ext (show 1 * _ + _ * 0 * _ = _ by ring) (show 1 * _ + 0 * _ = _ by ring)
  mul_one x := ext (show _ * 1 + _ * _ * 0 = _ by ring) (show _ * 0 + _ * 1 = _ by ring)
  zero_mul x := ext (show 0 * _ + _ * 0 * _ = 0 by ring) (show 0 * _ + 0 * _ = 0 by ring)
  mul_zero x := ext (show _ * 0 + _ * _ * 0 = 0 by ring) (show _ * 0 + _ * 0 = 0 by ring)
  left_distrib x y z := ext (show _ * (_ + _) + _ * _ * (_ + _) = (_ + _) + (_ + _) by ring)
    (show _ * (_ + _) + _ * (_ + _) = (_ + _) + (_ + _) by ring)
  right_distrib x y z := ext (show (_ + _) * _ + _ * (_ + _) * _ = (_ + _) + (_ + _) by ring)
    (show (_ + _) * _ + (_ + _) * _ = (_ + _) + (_ + _) by ring)
  natCast_zero := rfl
  natCast_succ n := ext (Nat.cast_succ n) (add_zero _).symm
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl

private theorem pow_eq (x : GFp2 p β) (k : ℕ) : x ^ k = npowRec k x :=
  letI := ring (β := β)
  iterate_induction (fun k y => y = npowRec k x) rfl (one_mul x).symm
    (fun m n _ _ ha hb => ha ▸ hb ▸ (pow_add x m n).symm) k

instance : CommRing (GFp2 p β) where
  __ := ring
  npow k x := x ^ k
  npow_zero x := pow_eq x 0
  npow_succ k x := (pow_eq x _).trans (congrArg (· * x) (pow_eq x k).symm)

instance [h : Fact ¬IsSquare β] : Field (GFp2 p β) where
  exists_pair_ne := ⟨0, 1, fun e => zero_ne_one (congrArg x_1 e)⟩
  div_eq_mul_inv _ _ := rfl
  mul_inv_cancel x hx := by
    have := norm_ne h.out hx
    exact ext (show _ * (_ * _⁻¹) + _ * _ * (-_ * _⁻¹) = 1 by field_simp; ring) (show _ * (-_ * _) + _ * (_ * _) = 0 by ring)
  inv_zero := ext (zero_mul _) (show -0 * _ = 0 by simp)
  nnqsmul := _
  qsmul := _

instance [Fact ¬IsSquare β] [h : Fact (3 < p)] : Basis.Lawful (GFp2 p β) where
  three_lt := h.out
  left_inv _ := rfl
  right_inv v := by ext i hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                    all_goals rfl
  add _ _ | 0 | 1 => rfl
  one | 0 | 1 => rfl

end GFp2

/-! ## Any field -/

variable {F : Type} [Field F] [Basis F p m] [h : Basis.Lawful F]

/-- The vectors as functions, which add like the elements. -/
def coordinates : F ≃+ (Fin m → GF p) where
  toFun x i := (toVector x)[i]
  invFun v := ofVector (.ofFn v)
  left_inv x := by simpa using h.left_inv x
  right_inv v := by funext i; simp [h.right_inv]
  map_add' x y := funext (h.add x y)

omit [GF.OddPrime p] in
include h in
theorem finite : Finite F := .of_equiv _ coordinates.symm.toEquiv

omit [GF.OddPrime p] in
/-- 2.1. -/
theorem card_eq : Nat.card F = q F := by
  rw [Nat.card_congr coordinates.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, GF.card]; simp

include h in
theorem charP : CharP F p := (CharP.charP_iff_prime_eq_zero GF.OddPrime.prime).2 <| coordinates.injective <| by
  rw [← nsmul_one, map_nsmul, map_zero]; funext i; simp

include h in
theorem natCast_ne_zero {n : ℕ} (h0 : 0 < n) (h3 : n ≤ 3) : (n : F) ≠ 0 := by
  have := charP (F := F); have := h.three_lt
  rw [Ne, CharP.cast_eq_zero_iff F p]; exact Nat.not_dvd_of_pos_of_lt h0 (by omega)

include h in
theorem two_ne_zero : (2 : F) ≠ 0 := by exact_mod_cast natCast_ne_zero (F := F) (n := 2) (by omega) (by omega)
include h in
theorem three_ne_zero : (3 : F) ≠ 0 := by exact_mod_cast natCast_ne_zero (F := F) (n := 3) (by omega) (by omega)
include h in
theorem neg_one_ne_one : (-1 : F) ≠ 1 := fun e => two_ne_zero (F := F) (by linear_combination -e)

theorem q_odd : q F % 2 = 1 ∧ 2 < q F := by
  have := finite (F := F)
  have h1 : 1 < q F := card_eq (F := F) ▸ Finite.one_lt_card
  have h2 : Odd (q F) := (GF.OddPrime.prime.odd_of_ne_two GF.OddPrime.two_lt.ne').pow
  rw [Nat.odd_iff] at h2; omega

omit [GF.OddPrime p] in
theorem pow_q_sub_one {x : F} (hx : x ≠ 0) : x ^ (q F - 1) = 1 := by
  have := finite (F := F); have := Fintype.ofFinite F
  rw [← card_eq, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one x hx

omit [GF.OddPrime p] in
theorem pow_q (x : F) : x ^ q F = x := by
  have := finite (F := F); have := Fintype.ofFinite F
  rw [← card_eq, Nat.card_eq_fintype_card]; exact FiniteField.pow_card x

/-- Euler's criterion. -/
theorem pow_half {x : F} (hx : x ≠ 0) :
    IsSquare x ∧ x ^ ((q F - 1) / 2) = 1 ∨ ¬IsSquare x ∧ x ^ ((q F - 1) / 2) = -1 := by
  have := finite (F := F); have := Fintype.ofFinite F; have := charP (F := F)
  have hc : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact GF.OddPrime.two_lt.ne'
  have h1 := FiniteField.isSquare_iff hc hx
  have h2 := FiniteField.pow_dichotomy hc hx
  have := neg_one_ne_one (F := F); have := q_odd (F := F)
  rw [← Nat.card_eq_fintype_card, card_eq, show q F / 2 = (q F - 1) / 2 by omega] at h1 h2
  grind

include h in
theorem isSquare_mul {x y : F} (hx : ¬IsSquare x) (hy : ¬IsSquare y) : IsSquare (x * y) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have := neg_one_ne_one (F := F)
  have := pow_half hx0; have := pow_half hy0; have := pow_half (mul_ne_zero hx0 hy0)
  rw [mul_pow] at this
  grind

omit [GF.OddPrime p] in
/-- 2.1. -/
theorem mem_elements (x : F) : x ∈ elements F := by
  let n := finFunctionFinEquiv (coordinates x : Fin m → Fin p)
  refine List.mem_map.2 ⟨n, List.mem_range.2 n.isLt, coordinates.symm_apply_eq.2 (funext fun i => ?_)⟩
  exact (Fin.ext rfl : _ = finFunctionFinEquiv.symm n i).trans (congrFun (Equiv.symm_apply_apply ..) i)

section
variable {F : Type} [Field F] [Basis F p 2] [h : Basis.Lawful F]

private theorem ofVector_eq (a b : GF p) : (ofVector #v[a, b] : F) = a.val + b.val * I := by
  have c (x : GF p) : (x.val : GF p) = x := GF.ofNat_val x
  refine coordinates.injective (funext fun i => ?_)
  rw [map_add, ← nsmul_eq_mul, ← nsmul_one, map_nsmul, map_nsmul]
  change (toVector (ofVector _ : F))[i] = a.val • (toVector (1 : F))[i] + b.val • (toVector (ofVector _ : F))[i]
  rw [h.right_inv, h.right_inv, h.one]
  fin_cases i <;> simp [c]

theorem embed_eq (x : GF p) : (embed x : F) = x.val := by
  simp [embed, ofVector_eq, show GF.val (0 : GF p) = 0 from Nat.zero_mod p]

/-- 2.1. -/
theorem eq_embed_add (x : F) : x = embed (toVector x)[0] + embed (toVector x)[1] * I := by
  rw [embed_eq, embed_eq, ← ofVector_eq]
  refine (h.left_inv x).symm.trans (congrArg _ (Vector.ext fun i hi => ?_))
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals rfl

end

variable [DecidableEq F]

/-- 4. -/
theorem is_square_iff {x : F} : is_square x ↔ IsSquare x := by
  have := neg_one_ne_one (F := F); have := q_odd (F := F)
  by_cases hx : x = 0
  · simp [is_square, hx, show (q F - 1) / 2 ≠ 0 by omega]
  · have := pow_half hx; simp only [is_square, decide_eq_true_eq]; grind

omit [DecidableEq F] in
/-- 4. -/
theorem inv0_eq (x : F) : inv0 x = x⁻¹ := by
  have := q_odd (F := F)
  by_cases hx : x = 0
  · simp [inv0, hx, show q F - 2 ≠ 0 by omega]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [inv0, ← pow_succ, show q F - 2 + 1 = q F - 1 by omega, pow_q_sub_one hx]

theorem IsSqrt.sq {sqrt : F → F} (s : IsSqrt sqrt) {x : F} (hx : IsSquare x) : sqrt x ^ 2 = x := s x (is_square_iff.2 hx)

omit [Field F] [DecidableEq F] h [GF.OddPrime p] in
/-- 4.1: the sign is the parity of the first entry that is not zero. -/
theorem sgn0_eq (x : F) : sgn0 x = ((toVector x).toList.find? (· ≠ 0)).any (·.val % 2 = 1) := by
  have loop (l : List (GF p)) (s z : Bool) :
      (l.foldl (fun (b : Bool × Bool) a => (b.1 || b.2 && decide (a.val % 2 = 1), b.2 && decide (a = 0))) (s, z)).1 =
        (s || z && (l.find? (· ≠ 0)).any (·.val % 2 = 1)) := by
    induction l generalizing s z with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a = 0
      · simp [ih, ha, show GF.val (0 : GF p) = 0 from Nat.zero_mod p]
      · simp [ih, ha]
  simp only [sgn0, bind_pure_comp, map_pure, List.forIn_pure_yield_eq_foldl, Id.run_pure]
  exact (loop (toVector x).toList false true).trans (by simp)

omit [DecidableEq F] in
/-- 4: 0 is positive, and of `x` and `-x` one is negative. -/
theorem sgn0_zero : sgn0 (0 : F) = false := by
  rw [sgn0_eq, List.find?_eq_none.2, Option.any_none]
  have (i : ℕ) (hi : i < m) : (toVector (0 : F))[i] = 0 := congrFun (map_zero (coordinates (F := F))) ⟨i, hi⟩
  simp [Vector.mem_iff_getElem, this]

omit [DecidableEq F] in
theorem sgn0_neg {x : F} (hx : x ≠ 0) : sgn0 (-x) = !sgn0 x := by
  have e : toVector (-x) = (toVector x).map (-·) :=
    Vector.ext fun i hi => by rw [Vector.getElem_map]; exact congrFun (map_neg coordinates x) ⟨i, hi⟩
  rw [sgn0_eq, sgn0_eq, e, Vector.toList_map, List.find?_map]
  simp only [Function.comp_def, ne_eq, neg_eq_zero]
  cases hf : (toVector x).toList.find? (¬· = 0) with
  | none =>
    refine absurd (coordinates.injective (funext fun i => ?_)) hx
    have := List.find?_eq_none.1 hf (toVector x)[i] (by simp)
    rw [map_zero]; exact Decidable.not_not.1 (mt decide_eq_true this)
  | some a =>
    have : a.val ≠ 0 := fun e => (by simpa using List.find?_some hf : a ≠ 0) (GF.ext (e.trans (Nat.zero_mod p).symm))
    have := a.val_lt
    have := GF.OddPrime.prime.eq_two_or_odd (p := p); have := h.three_lt
    simp [GF.val_neg, Nat.mod_eq_of_lt (show p - a.val < p by omega)]
    grind

omit [GF.OddPrime p] in
/-- 4.1. -/
theorem sgn0_m_eq_1_eq (x : GF p) : sgn0_m_eq_1 x = sgn0 x := by
  by_cases hx : x = 0 <;> simp [sgn0_eq, sgn0_m_eq_1, toVector, hx, show GF.val (0 : GF p) = 0 from Nat.zero_mod p]

omit [GF.OddPrime p] in
theorem sgn0_m_eq_2_eq {F : Type} [Basis F p 2] (x : F) : sgn0_m_eq_2 x = sgn0 x := by
  rw [sgn0_eq, sgn0_m_eq_2]
  obtain ⟨⟨_ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩, h⟩ := toVector x <;> try cases h
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, show GF.val (0 : GF p) = 0 from Nat.zero_mod p]
  rfl

omit [DecidableEq F] in
/-- 6.4: the square and the sign fix the root. -/
theorem eq_of_sq_eq {y z : F} (e : y ^ 2 = z ^ 2) (s : sgn0 y = sgn0 z) : y = z := by
  obtain e | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 e
  · exact e
  · by_cases hz : z = 0
    · simp [hz]
    · simp [sgn0_neg hz] at s

omit [DecidableEq F] h [GF.OddPrime p] in
theorem sqrtWithSign_sq (sqrt : F → F) (x : F) (s : Bool) : sqrtWithSign sqrt x s ^ 2 = sqrt x ^ 2 := by
  unfold sqrtWithSign; split <;> simp

omit [DecidableEq F] in
theorem sgn0_sqrtWithSign (sqrt : F → F) (x : F) (s : Bool) (hs : sqrt x = 0 → s = false) :
    sgn0 (sqrtWithSign sqrt x s) = s := by
  by_cases h0 : sqrt x = 0
  · simp [sqrtWithSign, h0, hs h0, sgn0_zero]
  · unfold sqrtWithSign; split
    · assumption
    · rw [sgn0_neg h0]; revert s; cases sgn0 (sqrt x) <;> simp

omit [GF.OddPrime p] in
theorem is_irreducible_iff {f : F → F} : is_irreducible f ↔ ∀ x, f x ≠ 0 := by
  simp [is_irreducible, mem_elements]

omit [GF.OddPrime p] in
open Polynomial in
/-- 6.6.2, criterion 3. -/
theorem is_irreducible_iff_irreducible (A B Z : F) :
    (is_irreducible fun x => g A B x - Z) ↔ Irreducible (X ^ 3 + C A * X + C B - C Z) := by
  have d : (X ^ 3 + C A * X + C B - C Z).natDegree = 3 := by compute_degree!
  have : X ^ 3 + C A * X + C B - C Z ≠ 0 := fun e => by simp [e] at d
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega), is_irreducible_iff,
    Multiset.eq_zero_iff_forall_notMem]
  simp [mem_roots this, g]

/-- I.5 holds for the bases in which `I^2` lies in `GF(p)`. -/
theorem I5.is_square_eq {F : Type} [Field F] [DecidableEq F] [Basis F p 2] [h : Basis.Lawful F] {β : GF p}
    (hI : (I : F) ^ 2 = embed β) (x : F) : I5.is_square x = Rfc9380.is_square x := by
  have := charP (F := F); have := h.three_lt; have odd := GF.OddPrime.prime.eq_two_or_odd (p := p)
  have fix (a : GF p) : (embed a : F) ^ p = embed a := by rw [embed_eq, ← frobenius_def, map_natCast]
  have conj : (I : F) ^ p = -I := by
    have : ((I : F) ^ p) ^ 2 = I ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hI, fix]
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 this).resolve_left fun e => ?_
    -- Otherwise all elements would be roots of `X^p - X`.
    have := finite (F := F); have := Fintype.ofFinite F
    have le := (Finset.card_le_card_of_injOn id (s := Finset.univ) (t := (Polynomial.X ^ p - Polynomial.X : Polynomial F).roots.toFinset)
      (fun y _ => by
        rw [eq_embed_add y]
        simp [FiniteField.X_pow_card_sub_X_ne_zero F (show 1 < p by omega), add_pow_char, mul_pow, fix, e])
      (Set.injOn_id _)).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq F (by omega), Finset.card_univ, ← Nat.card_eq_fintype_card, card_eq] at le
    nlinarith [show q F = p ^ 2 from rfl]
  have norm : x ^ ((q F - 1) / 2) = (embed (toVector x)[0] ^ 2 - (I * embed (toVector x)[1]) ^ 2) ^ ((p - 1) / 2) := by
    obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    rw [show (q F - 1) / 2 = (p + 1) * ((p - 1) / 2) by
      rw [show q F = p ^ 2 from rfl, show p ^ 2 = 2 * ((p + 1) * k) + 1 by rw [hk]; ring, show (p - 1) / 2 = k by omega]
      omega, pow_mul, pow_succ]
    congr 1
    conv_lhs => rw [eq_embed_add x, add_pow_char, mul_pow, fix, fix, conj]
    ring
  have := neg_one_ne_one (F := F); have := q_odd (F := F)
  rw [I5.is_square, Rfc9380.is_square, ← norm]
  by_cases hx : x = 0
  · simp [hx, show (q F - 1) / 2 ≠ 0 by omega]
  · have := pow_half hx; grind

/-- I.5 fails for `GF(7^2)` with `1 + sqrt(-1)` as the second element of the basis. -/
theorem I5.is_square_ne : let _ : Basis (GFp2 7 (-1)) 7 2 := ⟨fun x => #v[x.x_1 - x.x_2, x.x_2], fun x => ⟨x[0] + x[1], x[1]⟩⟩
    I5.is_square (⟨2, 1⟩ : GFp2 7 (-1)) ≠ Rfc9380.is_square (⟨2, 1⟩ : GFp2 7 (-1)) := by decide +kernel

end Standards.Rfc9380
