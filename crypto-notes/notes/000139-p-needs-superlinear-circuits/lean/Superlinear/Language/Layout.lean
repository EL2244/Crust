import Superlinear.Language.Parts
import Shared.Complexity.Bits.Binary
import Shared.Complexity.Circuit.Bool

/-! # Writing three arrays as an input of the hard language

This takes no gates, and the language reads back what was written. -/

noncomputable section
namespace Superlinear.Language
open Complexity Finset Matrix

variable {n p t w : ℕ}

/-- A bit of one of the three arrays. -/
abbrev ArrayBit (t w : ℕ) : Type := Fin 3 × Fin t × Word w × Fin w

/-- Its place in the input. -/
def placeOf (p : ℕ) (q : ArrayBit t w) : ℕ := place p t w q.1 q.2.1 (num q.2.2.1) + q.2.2.2

/-- The bits are numbered by array, list, address and place in the word, in this order. -/
def numbering (t w : ℕ) : ArrayBit t w ≃ Fin (3 * (t * (2 ^ w * w))) :=
  let inList := ((binEquiv w).symm.prodCongr (.refl (Fin w))).trans finProdFinEquiv
  let inArray := ((Equiv.refl (Fin t)).prodCongr inList).trans finProdFinEquiv
  ((Equiv.refl (Fin 3)).prodCongr inArray).trans finProdFinEquiv

theorem placeOf_eq (q : ArrayBit t w) : placeOf p q = p + numbering t w q := by
  show _ = p + (q.2.2.2.val + w * num q.2.2.1 + 2 ^ w * w * q.2.1.val + t * (2 ^ w * w) * q.1.val)
  rw [placeOf, place]
  ring

theorem placeOf_injective : Function.Injective (placeOf p : ArrayBit t w → ℕ) := fun q q' same => by
  simpa [placeOf_eq, Fin.val_inj] using same

theorem placeOf_lt (q : ArrayBit t w) : placeOf p q < p + 3 * (t * w * 2 ^ w) := by
  linarith [placeOf_eq (p := p) q, (numbering t w q).isLt]

/-- The input of length `n` that has `w` on its first `p` bits, followed by the three arrays. -/
def layout (n p : ℕ) (arrays : Fin 3 → Lists t w w) (i : Fin n) : Bool :=
  F2.toBool (Function.extend (placeOf p) (fun q : ArrayBit t w => arrays q.1 q.2.1 q.2.2.1 q.2.2.2) (binDigit w) i)

@[fun_prop] theorem isProj_layout : IsProj (layout n p : (Fin 3 → Lists t w w) → Fin n → Bool) := by
  refine IsProj.pi (f := layout n p) fun i => IsProj.toBool ?_
  by_cases h : ∃ q : ArrayBit t w, placeOf p q = i
  · obtain ⟨⟨array, ι, j, b⟩, hq⟩ := h
    simp only [← hq, placeOf_injective.extend_apply]
    fun_prop
  · simp only [Function.extend_apply' _ _ _ h]
    exact IsProj.const _

/-- A number is read from its bits. -/
theorem numberAt_eq_num {x : List Bool} {start l : ℕ} {v : Word l}
    (h : ∀ b : Fin l, x.getD (start + b) false = F2.toBool (v b)) : numberAt x start l = num v := by
  have digit : ∀ b : F2, (F2.toBool b).toNat = b.val := by decide
  simp only [numberAt, num, sum_range, h, digit]

variable (arrays : Fin 3 → Lists t w w)

theorem getD_layout {i : ℕ} (h : i < n) : (List.ofFn (layout n p arrays)).getD i false = layout n p arrays ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem read_header (hw : w ≤ p) (hp : p ≤ n) : numberAt (List.ofFn (layout n p arrays)) 0 p = w := by
  refine (numberAt_eq_num (v := bin p w) fun b => ?_).trans (num_bin (hw.trans_lt Nat.lt_two_pow_self))
  have inHeader : ¬∃ q : ArrayBit t w, placeOf p q = b := by
    rintro ⟨q, h⟩
    rw [placeOf, place] at h
    omega
  rw [Nat.zero_add, getD_layout arrays (b.isLt.trans_le hp), layout, Function.extend_apply' _ _ _ inHeader]
  rfl

variable (fits : p + 3 * (t * w * 2 ^ w) ≤ n)
include fits

theorem getD_placeOf (q : ArrayBit t w) :
    (List.ofFn (layout n p arrays)).getD (placeOf p q) false = F2.toBool (arrays q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rw [getD_layout arrays ((placeOf_lt q).trans_le fits), layout, placeOf_injective.extend_apply]

theorem read_word (array : Fin 3) (ι : Fin t) (j : Word w) :
    numberAt (List.ofFn (layout n p arrays)) (place p t w array ι (num j)) w = num (arrays array ι j) :=
  numberAt_eq_num fun b => getD_placeOf arrays fits (array, ι, j, b)

theorem read_bit (array : Fin 3) (ι : Fin t) (j : Word w) (b : Fin w) :
    (numberAt (List.ofFn (layout n p arrays)) (place p t w array ι (num j) + b) 1 : F2) = arrays array ι j b := by
  have digit : ∀ b : F2, ((F2.toBool b).toNat : F2) = b := by decide
  rw [numberAt, sum_range_one, pow_zero, mul_one, ← digit (arrays array ι j b)]
  exact congrArg (fun c : Bool => (c.toNat : F2)) (getD_placeOf arrays fits (array, ι, j, b))

/-- On this input the language computes the sum (7.1) of the paper. -/
theorem lookupSum_layout :
    (lookupSum (List.ofFn (layout n p arrays)) p t w : F2) = ∑ ι, ∑ j, arrays 1 ι (arrays 0 ι j) ⬝ᵥ arrays 2 ι j := by
  simp only [lookupSum, Nat.cast_sum, Nat.cast_mul, Finset.sum_range]
  refine sum_congr rfl fun ι _ => ?_
  rw [← Equiv.sum_comp (binEquiv w).symm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  rw [← read_bit arrays fits 1, ← read_bit arrays fits 2, ← read_word arrays fits 0]
  rfl

end Superlinear.Language
