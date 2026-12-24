import Mathlib
import Faest.Proof.GFField
import Faest.Proof.GFIrred
/-! # Binary fields on words

`Gf n` is note 000006's field F_2[X]/(modulus n) on words of n bits, here with Mathlib's classes. Bit i of a word is the
coefficient of X^i, a sum is an XOR, and a product is a carry-less product and a remainder. At n = 128 the modulus is
X^128 + X^7 + X^2 + X + 1. -/
namespace Vrf.Math
open Polynomial Faest

/-- Bit i of a word, in F_2. -/
def bit (w i : ℕ) : ZMod 2 := if w.testBit i then 1 else 0
/-- The polynomial whose coefficients are the bits of a word. -/
noncomputable def poly (w : ℕ) : (ZMod 2)[X] := ∑ i ∈ Finset.range (w.log2 + 1), monomial i (bit w i)
def Gf (n : ℕ) := GF n
namespace Gf
variable {n : ℕ}
/-- The word of an element, and the element that the polynomial of a word leaves. -/
def word (a : Gf n) : ℕ := a.val.toNat
def ofWord (w : ℕ) : Gf n := ⟨BitVec.ofNat n (pmod w (modulus n))⟩
instance : DecidableEq (Gf n) := inferInstanceAs (DecidableEq (GF n))
instance : Zero (Gf n) := inferInstanceAs (Zero (GF n))
instance : Add (Gf n) := inferInstanceAs (Add (GF n))
instance : Neg (Gf n) := ⟨id⟩
instance : CommRing (Gf n) where
  one := (1 : GF n)
  mul a b := HMul.hMul (α := GF n) (β := GF n) a b
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := GF.add_assoc
  zero_add := GF.zero_add
  add_zero := GF.add_zero
  add_comm := GF.add_comm
  neg_add_cancel := GF.add_self
  mul_assoc := GF.mul_assoc
  mul_comm := GF.mul_comm
  one_mul := GF.one_mul
  mul_one := GF.mul_one
  zero_mul := GF.zero_mul
  mul_zero := GF.mul_zero
  left_distrib := GF.mul_add
  right_distrib := GF.add_mul
noncomputable instance [h : GF.IsField n] : Field (Gf n) where
  inv := GF.inv
  exists_pair_ne := ⟨0, 1, GF.zero_ne_one_of_pos h.pos⟩
  mul_inv_cancel _ := GF.mul_inv'
  inv_zero := dif_pos rfl
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl
theorem add_self (a : Gf n) : a + a = 0 := GF.add_self a
instance [GF.IsField n] : CharP (Gf n) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (one_add_one_eq_two.symm.trans (add_self 1))
noncomputable instance [GF.IsField n] : Algebra (ZMod 2) (Gf n) := ZMod.algebra _ 2
/-- Elements are the numbers below 2^n. -/
def equivFin : Gf n ≃ Fin (2 ^ n) := ⟨fun a => a.val.toFin, fun i => ⟨.ofFin i⟩, fun _ => rfl, fun _ => rfl⟩
instance : Fintype (Gf n) := .ofEquiv _ equivFin.symm
theorem card : Fintype.card (Gf n) = 2 ^ n := (Fintype.card_congr equivFin).trans (Fintype.card_fin _)
end Gf

/-! ## Words as polynomials -/
theorem bit_xor (a b i : ℕ) : bit (a ^^^ b) i = bit a i + bit b i := by
  unfold bit; rw [Nat.testBit_xor]; cases a.testBit i <;> cases b.testBit i <;> rfl
theorem bit_of_lt {w k i : ℕ} (h : w < 2 ^ k) (l : k ≤ i) : bit w i = 0 := by
  rw [bit, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos l))]; rfl
@[simp] theorem coeff_poly (w i : ℕ) : (poly w).coeff i = bit w i := by
  simp only [poly, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  · exact (bit_of_lt Nat.lt_log2_self (by omega)).symm
theorem poly_injective : Function.Injective poly := fun a b h => Nat.eq_of_testBit_eq fun i => by
  have := congrArg (coeff · i) h
  simp only [coeff_poly, bit] at this
  revert this; cases a.testBit i <;> cases b.testBit i <;> simp
@[simp] theorem poly_zero : poly 0 = 0 := by ext i; simp [bit]
theorem poly_xor (a b : ℕ) : poly (a ^^^ b) = poly a + poly b := by ext i; simp [bit_xor]
theorem poly_shiftLeft (a k : ℕ) : poly (a <<< k) = poly a * X ^ k := by
  ext i; rw [coeff_mul_X_pow', coeff_poly, coeff_poly, bit, bit, Nat.testBit_shiftLeft]
  by_cases h : k ≤ i <;> simp [h]
@[simp] theorem poly_one : poly 1 = 1 := by
  ext i; rw [coeff_poly, coeff_one, bit]; by_cases h : i = 0 <;> simp [h, Nat.testBit_one_eq_true_iff_self_eq_zero]
theorem poly_two_pow (k : ℕ) : poly (2 ^ k) = X ^ k := by rw [← Nat.one_shiftLeft, poly_shiftLeft, poly_one, one_mul]
theorem poly_clmul (a b : ℕ) : poly (clmul a b) = poly a * poly b := by
  induction b using Nat.strongRecOn with | ind b ih =>
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [clmul_eq_cm, cm_zero]
  · rw [clmul_rec, poly_xor, poly_shiftLeft, ih _ (by omega)]
    conv_rhs => rw [mod_xor_div b, poly_xor, poly_shiftLeft]
    split <;> simp [mul_add, mul_assoc]
theorem degree_poly_lt {w k : ℕ} (h : w < 2 ^ k) : (poly w).degree < k :=
  (degree_lt_iff_coeff_zero _ _).2 fun i l => by rw [coeff_poly, bit_of_lt h l]
theorem poly_isMonicOfDegree {w : ℕ} (h : w ≠ 0) : (poly w).IsMonicOfDegree w.log2 := by
  refine (isMonicOfDegree_iff _ _).2 ⟨natDegree_le_iff_coeff_eq_zero.2 fun i l => ?_, ?_⟩
  · rw [coeff_poly, bit_of_lt Nat.lt_log2_self l]
  · rw [coeff_poly, bit, Nat.testBit_log2 h]; rfl
theorem poly_pmod {m : ℕ} (h : m ≠ 0) (a : ℕ) : poly (pmod a m) = poly a %ₘ poly m := by
  obtain ⟨q, e⟩ := pmod_spec h a
  have hm := poly_isMonicOfDegree h
  refine (div_modByMonic_unique (poly q) _ hm.monic ⟨?_, ?_⟩).2.symm
  · conv_rhs => rw [e, poly_xor, poly_clmul]
    ring
  · rw [degree_eq_natDegree hm.monic.ne_zero, hm.natDegree_eq]; exact degree_poly_lt (pmod_lt h a)
theorem exists_poly {k : ℕ} {q : (ZMod 2)[X]} (h : q.degree < k) : ∃ w < 2 ^ k, poly w = q := by
  refine ⟨Nat.ofBits fun i : Fin k => q.coeff i = 1, Nat.ofBits_lt_two_pow _, ?_⟩
  ext i; rw [coeff_poly, bit, Nat.testBit_ofBits]
  by_cases l : i < k
  · simp only [l, dite_true, decide_eq_true_eq]
    generalize q.coeff i = c; revert c; decide
  · simp [l, (degree_lt_iff_coeff_zero _ _).1 h i (by omega)]
/-- Euclid's algorithm by single steps. A result `true` proves that the polynomials are coprime. -/
def coprime : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, a, b => a == 1 || if a.log2 < b.log2 then coprime k b a else coprime k (a ^^^ b <<< (a.log2 - b.log2)) b
theorem isCoprime_of_coprime {k a b : ℕ} (h : coprime k a b = true) : IsCoprime (poly a) (poly b) := by
  induction k generalizing a b with
  | zero => cases h
  | succ k ih =>
    rw [coprime, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · rw [poly_one]; exact isCoprime_one_left
    · split at h
      · exact (ih h).symm
      · have := ih h
        rw [poly_xor, poly_shiftLeft] at this
        exact this.of_add_mul_left_left

/-! ## The field as a quotient -/
namespace Gf
variable {n : ℕ}
theorem word_lt (a : Gf n) : a.word < 2 ^ n := a.val.isLt
theorem word_injective : Function.Injective (word : Gf n → ℕ) := fun _ _ => GF.ext_toNat
theorem word_add (a b : Gf n) : (a + b).word = a.word ^^^ b.word := GF.toNat_add a b
theorem word_mul (a b : Gf n) : (a * b).word = pmod (clmul a.word b.word) (modulus n) := GF.toNat_mul a b
theorem word_ofWord (w : ℕ) : (ofWord w : Gf n).word = pmod w (modulus n) :=
  Nat.mod_eq_of_lt (by simpa [log2_modulus] using pmod_lt (modulus_ne_zero n) w)
theorem word_ofWord_of_lt {w : ℕ} (h : w < 2 ^ n) : (ofWord w : Gf n).word = w := by
  rw [word_ofWord, pmod_of_lt (modulus_ne_zero n) (by rwa [log2_modulus])]
@[simp] theorem ofWord_word (a : Gf n) : ofWord a.word = a := word_injective (word_ofWord_of_lt a.word_lt)
theorem monic_modulus : (poly (modulus n)).IsMonicOfDegree n := by
  simpa [log2_modulus] using poly_isMonicOfDegree (modulus_ne_zero n)
variable [GF.IsField n]
/-- The polynomial of degree below n that stands for an element. -/
noncomputable def rep : Gf n →ₗ[ZMod 2] (ZMod 2)[X] :=
  (AddMonoidHom.mk' (fun a => poly a.word) fun a b => by rw [word_add, poly_xor]).toZModLinearMap 2
/-- The element that a polynomial leaves. -/
noncomputable def ev : (ZMod 2)[X] →ₐ[ZMod 2] Gf n := aeval (ofWord 2)
theorem rep_apply (a : Gf n) : rep a = poly a.word := rfl
theorem rep_injective : Function.Injective (rep : Gf n → _) := poly_injective.comp word_injective
theorem degree_rep (a : Gf n) : (rep a).degree < n := degree_poly_lt a.word_lt
theorem rep_mul (a b : Gf n) : rep (a * b) = (rep a * rep b) %ₘ poly (modulus n) := by
  rw [rep_apply, word_mul, poly_pmod (modulus_ne_zero n), poly_clmul]; rfl
theorem rep_ofWord (w : ℕ) : rep (ofWord w : Gf n) = poly w %ₘ poly (modulus n) := by
  rw [rep_apply, word_ofWord, poly_pmod (modulus_ne_zero n)]
theorem rep_ev (q : (ZMod 2)[X]) : rep (ev q : Gf n) = q %ₘ poly (modulus n) := by
  have one : rep (1 : Gf n) = 1 %ₘ poly (modulus n) := by
    rw [← poly_one, ← rep_ofWord]; congr 1; apply word_injective
    rw [word_ofWord]; exact (pmod_unique (modulus_ne_zero n) GF.one_cong.symm (GF.toNat_lt _)).symm
  have pow : ∀ k, rep (ofWord 2 ^ k : Gf n) = X ^ k %ₘ poly (modulus n) := fun k => by
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ, rep_mul, ih, rep_ofWord, ← mul_modByMonic, show poly 2 = X by simpa using poly_two_pow 1, pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_modByMonic]
  | monomial k c => rw [ev, aeval_monomial, ← Algebra.smul_def, map_smul, pow, ← smul_modByMonic, smul_X_eq_monomial]
theorem ev_poly (w : ℕ) : (ev (poly w) : Gf n) = ofWord w := rep_injective (by rw [rep_ev, rep_ofWord])
@[simp] theorem ev_rep (a : Gf n) : ev (rep a) = a := by rw [rep_apply, ev_poly, ofWord_word]
theorem rep_ev_of_lt {q : (ZMod 2)[X]} (h : q.degree < n) : rep (ev q : Gf n) = q := by
  rw [rep_ev, (modByMonic_eq_self_iff monic_modulus.monic).2]
  rwa [degree_eq_natDegree monic_modulus.monic.ne_zero, monic_modulus.natDegree_eq]
theorem ev_modulus : (ev (poly (modulus n)) : Gf n) = 0 :=
  rep_injective (by rw [rep_ev, modByMonic_self monic_modulus.monic, map_zero])
end Gf
/-- The field of the symmetric designs. -/
theorem modulus_128 : poly (modulus 128) = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := by
  rw [show modulus 128 = 2 ^ 128 ^^^ 2 ^ 7 ^^^ 2 ^ 2 ^^^ 2 ^ 1 ^^^ 1 by decide +kernel]
  simp only [poly_xor, poly_two_pow, poly_one]; rw [pow_one]
end Vrf.Math
