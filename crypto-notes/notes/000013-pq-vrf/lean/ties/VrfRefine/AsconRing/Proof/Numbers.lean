import VrfRefine.AsconRing.Statement
import VrfRefine.Primitives.Steps
import Rust.Std.Spec
/-! # Constants, and strings of words as numbers -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)

attribute [simp] params.SELECTOR_BITS params.RING_SIZE params.DEGREE params.WITNESS_WORDS params.GROUPS params.INDEX_BITS
  params.LINE_CHECKS params.PRODUCTS params.MAX_OPENED_SEEDS params.GRINDING_BITS backend.BATCH
theorem eq_ok {r : Result Usize} {c : Usize} (h : r ⦃ x => x.val = c.val ⦄) : r = ok c := by
  obtain ⟨x, e, h⟩ := spec_imp_exists h
  rw [e, (UScalar.eq_equiv ..).2 h]
@[simp] theorem WITNESS_BITS_eq : params.WITNESS_BITS = ok 1195#usize := eq_ok <| by
  unfold params.WITNESS_BITS params.SELECTOR_BITS; step*
@[simp] theorem CHALLENGE_BITS_eq : params.CHALLENGE_BITS = ok 121#usize := eq_ok <| by
  unfold params.CHALLENGE_BITS params.GROUPS params.INDEX_BITS; step*
@[simp] theorem POLYNOMIAL_MASKS_eq : params.POLYNOMIAL_MASKS = ok 8#usize := eq_ok <| by
  unfold params.POLYNOMIAL_MASKS params.DEGREE; step*
@[simp] theorem MASKS_eq : params.MASKS = ok 12#usize := eq_ok <| by
  unfold params.MASKS params.LINE_CHECKS; rw [POLYNOMIAL_MASKS_eq]; step*
@[simp] theorem LEAVES_eq : voleith.tree.LEAVES = ok 22528#usize := eq_ok <| by
  unfold voleith.tree.LEAVES params.GROUPS params.INDEX_BITS
  step as ⟨x, hx, _⟩
  · rcases System.Platform.numBits_eq with e | e <;> simp [e]
  · rw [hx]; exact Nat.mod_eq_of_lt (by have := @usize_big; scalar_tac)
@[simp] theorem LINES_eq : voleith.LINES = ok 1207#usize := eq_ok <| by
  unfold voleith.LINES; rw [WITNESS_BITS_eq, MASKS_eq]; step*
@[simp] theorem COLUMNS_eq : voleith.COLUMNS = ok 1203#usize := eq_ok <| by
  unfold voleith.COLUMNS params.LINE_CHECKS; rw [LINES_eq]; step*

/-! ## Words of any size -/
section
variable {ty : UScalarTy}
def digits (l : List (UScalar ty)) : ℕ := Nat.ofDigits (2 ^ ty.numBits) (l.map (·.val))
theorem words_eq (l : List U64) : words l = digits l := rfl
theorem bnum_eq (l : List U8) : bnum l = digits l := by simp [Code.number, bytes, digits, List.map_map, Function.comp_def]
theorem default_val : (default : UScalar ty).val = 0 := by simp
theorem testBit_digits (l : List (UScalar ty)) (i : ℕ) :
    (digits l).testBit i = l[i / ty.numBits]!.val.testBit (i % ty.numBits) := by
  have k0 := Nat.pos_of_ne_zero ty.numBits_nonzero
  induction l generalizing i with
  | nil => simp [digits]
  | cons a l ih =>
    rw [digits, List.map_cons, Nat.ofDigits_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ a.hBounds, ← digits, ih]
    split
    · rename_i h; rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + ty.numBits := ⟨i - ty.numBits, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_div_right _ k0, Nat.add_mod_right]; simp
theorem digits_lt (l : List (UScalar ty)) : digits l < 2 ^ (ty.numBits * l.length) := by
  have k0 := Nat.pos_of_ne_zero ty.numBits_nonzero
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  have : l.length ≤ i / ty.numBits := (Nat.le_div_iff_mul_le k0).2 (by rwa [Nat.mul_comm])
  rw [testBit_digits, getElem!_neg l _ (by omega), default_val, Nat.zero_testBit]
theorem digits_at (l : List (UScalar ty)) (q : ℕ) : l[q]!.val = digits l >>> (ty.numBits * q) % 2 ^ ty.numBits := by
  have k0 := Nat.pos_of_ne_zero ty.numBits_nonzero
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_digits]
  by_cases h : j < ty.numBits
  · rw [Nat.mul_add_div k0, Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp [h]
  · rw [VrfRefine.Primitives.high_bit _ (by omega)]; simp [h]
theorem digits_inj {l m : List (UScalar ty)} (h : l.length = m.length) (e : digits l = digits m) : l = m :=
  List.ext_getElem h fun q h1 h2 => (UScalar.eq_equiv ..).2 <| by
    rw [← getElem!_pos l q h1, ← getElem!_pos m q h2, digits_at, digits_at, e]
theorem digits_replicate (n : ℕ) (z : UScalar ty) (hz : z.val = 0) : digits (List.replicate n z) = 0 := by
  simp [digits, hz]
/-- A list whose entries are the digits of n. -/
theorem digits_of {l : List (UScalar ty)} {n : ℕ} (h : ∀ q < l.length, l[q]!.val = n >>> (ty.numBits * q) % 2 ^ ty.numBits) :
    digits l = n % 2 ^ (ty.numBits * l.length) := by
  have k0 := Nat.pos_of_ne_zero ty.numBits_nonzero
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow]
  by_cases c : j < ty.numBits * l.length
  · rw [testBit_digits, h _ (Nat.div_lt_of_lt_mul c), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.div_add_mod]
    simp [c, Nat.mod_lt _ k0]
  · rw [Nat.testBit_lt_two_pow ((digits_lt l).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp [c]
/-- One more bit at the place p. -/
theorem digits_set {l : List (UScalar ty)} {p b : ℕ} (hp : p < ty.numBits * l.length) (hb : b ≤ 1) {y : UScalar ty}
    (hy : y.val = l[p / ty.numBits]!.val ||| b <<< (p % ty.numBits)) : digits (l.set (p / ty.numBits) y) = digits l ||| b <<< p := by
  have k0 := Nat.pos_of_ne_zero ty.numBits_nonzero
  have hq : p / ty.numBits < l.length := Nat.div_lt_of_lt_mul hp
  have one : ∀ s j, (b <<< s).testBit j = (decide (j = s) && decide (b = 1)) := fun s j => by
    interval_cases b <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_or, testBit_digits, testBit_digits, one]
  have e1 := Nat.div_add_mod j ty.numBits; have e2 := Nat.div_add_mod p ty.numBits
  by_cases c : j / ty.numBits = p / ty.numBits
  · rw [c, getElem!_pos _ _ (by simpa using hq), List.getElem_set_self, hy, Nat.testBit_or, one]
    congr 3; rw [c] at e1; exact propext ⟨fun h => by omega, fun h => by rw [h]⟩
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD]
    have : j ≠ p := fun h => c (by rw [h])
    simp [this]
end
theorem mod_succ (w i : ℕ) : w % 2 ^ (i + 1) = w % 2 ^ i ||| (w >>> i % 2) <<< i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, ← pow_one 2, pow_one, show w >>> i % 2 = w >>> i % 2 ^ 1 from rfl]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, show j < i + 1 by omega, show ¬ i ≤ j by omega]
  · simp
  · simp [show ¬ j < i + 1 by omega, show ¬ j < i by omega, show ¬ j - i < 1 by omega]
theorem mod_add (w i k : ℕ) : w % 2 ^ (i + k) = w % 2 ^ i ||| (w >>> i % 2 ^ k) <<< i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : j < i
  · simp [h, show j < i + k by omega, show ¬ i ≤ j by omega]
  · simp [h, show i ≤ j by omega, show i + (j - i) = j by omega, show (j - i < k) = (j < i + k) by apply propext; omega]
theorem shift_mod_two (w i : ℕ) : w >>> i % 2 = (w.testBit i).toNat := by
  rw [Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

theorem testBit_words (l : List U64) (i : ℕ) : (words l).testBit i = l[i / 64]!.val.testBit (i % 64) := testBit_digits l i
theorem testBit_bnum (l : List U8) (i : ℕ) : (bnum l).testBit i = l[i / 8]!.val.testBit (i % 8) := bnum_eq l ▸ testBit_digits l i
theorem words_lt (l : List U64) : words l < 2 ^ (64 * l.length) := digits_lt l
theorem bnum_lt (l : List U8) : bnum l < 2 ^ (8 * l.length) := bnum_eq l ▸ digits_lt l
theorem words_inj {l m : List U64} (h : l.length = m.length) (e : words l = words m) : l = m := digits_inj h e
theorem bnum_inj {l m : List U8} (h : l.length = m.length) (e : bnum l = bnum m) : l = m :=
  digits_inj h (by rwa [← bnum_eq, ← bnum_eq])
@[simp] theorem words_replicate (n : ℕ) : words (List.replicate n 0#u64) = 0 := digits_replicate n 0#u64 rfl
@[simp] theorem bnum_replicate (n : ℕ) : bnum (List.replicate n 0#u8) = 0 := (bnum_eq _).trans (digits_replicate n _ rfl)
theorem bit_inj {a b i j : ℕ} : bit a i = bit b j ↔ a.testBit i = b.testBit j := by
  unfold bit; cases a.testBit i <;> cases b.testBit j <;> simp
theorem digest_toNat (a) : (digest a).toNat = words a.val := by
  have := words_lt a.val
  simp only [digest, word, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt (by simpa using this)
theorem digest_inj : Function.Injective digest := fun a b h =>
  Aeneas.Std.Array.ext _ _ (words_inj (by simp) (by rw [← digest_toNat, h, digest_toNat]))
theorem state_eq (a) : state a = VrfRefine.Primitives.lanes VrfRefine.Primitives.bitsOf a := by
  funext i j
  have := ZMod.val_lt j
  simp only [state, block, bit, testBit_words, VrfRefine.Primitives.lanes, VrfRefine.Primitives.bitsOf, Vrf.Ascon.lane]
  rw [show (0 + 64 * i.val + j.val) / 64 = i.val by omega, show (0 + 64 * i.val + j.val) % 64 = j.val by omega,
    getElem!_pos _ _ (by simp)]
  rfl
theorem state_inj : Function.Injective state := fun a b h => by
  refine Aeneas.Std.Array.ext _ _ (words_inj (by simp) (Nat.eq_of_testBit_eq fun p => ?_))
  by_cases c : p < 320
  · have := congrFun (congrFun h ⟨p / 64, by omega⟩) ((p % 64 : ℕ) : ZMod 64)
    simp only [state, block, bit_inj, ZMod.val_natCast] at this
    rwa [show 0 + 64 * (p / 64) + p % 64 % 64 = p by omega] at this
  · have z : ∀ x : Array U64 5#usize, (words x.val).testBit p = false := fun x =>
      Nat.testBit_lt_two_pow ((words_lt _).trans_le (Nat.pow_le_pow_right two_pos (by simp; omega)))
    rw [z, z]
end VrfRefine.AsconRing
