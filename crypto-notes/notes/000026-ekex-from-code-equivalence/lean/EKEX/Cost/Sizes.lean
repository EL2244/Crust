import EKEX.Cost.Samples
import EKEX.Cost.Tactic
import Shared.Cryptography.Definitions.Encodings
import Shared.Complexity.Circuit.Boolean

/-! # How large the data is

A few more types are written in bits here, for use inside circuits. The rules bound the number of elements of an index type
and the number of bits of a value. -/

noncomputable section
namespace EKEX
open Complexity
variable {α β ι κ I : Type} [Bits α] [Bits β] {a b k m n p : ℕ}

open Classical in
/-- A truth value is one bit. So `HasCirc P s` says that a circuit decides `P`. -/
instance propBits : Bits Prop := writtenAs fun P => decide P

/-- A set is written as its indicator. -/
instance finsetBits [Finite ι] : Bits (Finset ι) := writtenAs fun A i => i ∈ A

/-- A coordinate is written as its position. -/
instance (priority := 10) coordinateBits [Coordinates I] : Bits I :=
  writtenAs fun i => (⟨position i, Coordinates.position_lt i⟩ : Fin (Fintype.card I))

theorem bit_prop (i : Idx Prop) (P : Prop) [Decidable P] : bit i P = if P then 1 else 0 :=
  (bit_bool i _).trans (by simp)

/-! ## Nothing is lost in writing -/

theorem faithful_writtenAs [Faithful β] {f : κ → β} (h : f.Injective) : @Faithful κ (writtenAs f) :=
  @Faithful.mk κ (writtenAs f) fun _ _ e => h (Faithful.inj e)

theorem eq_of_digits (ha : a < n) (hb : b < n)
    (h : ∀ i : Fin (Nat.clog 2 n), ((a / 2 ^ i.val : ℕ) : F2) = (b / 2 ^ i.val : ℕ)) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < Nat.clog 2 n
  · have := congrArg ZMod.val (h ⟨i, hi⟩)
    simp only [ZMod.val_natCast] at this
    simp only [Nat.testBit_eq_decide_div_mod_eq, this]
  · have : n ≤ 2 ^ i := (Nat.le_pow_clog (by decide) n).trans (Nat.pow_le_pow_right (by decide) (not_lt.1 hi))
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

instance faithful_fin : Faithful (Fin n) := ⟨fun x y h => Fin.ext (eq_of_digits x.2 y.2 (congrFun h))⟩

instance faithful_field [Modulus p] : Faithful (ZMod p) :=
  ⟨fun x y h => ZMod.val_injective p (eq_of_digits x.val_lt y.val_lt (congrFun h))⟩

instance faithful_option [Faithful α] : Faithful (Option α) := ⟨fun
  | none, none, _ => rfl
  | none, some _, h => absurd (congrFun h (.inl ())) (by decide : (0 : F2) ≠ 1)
  | some _, none, h => absurd (congrFun h (.inl ())) (by decide : (1 : F2) ≠ 0)
  | some _, some _, h => congrArg some (Faithful.inj (funext fun i => congrFun h (.inr i)))⟩

instance faithful_prop : Faithful Prop := faithful_writtenAs fun _ _ h => by simpa using h

instance faithful_finset [Finite ι] : Faithful (Finset ι) :=
  faithful_writtenAs fun _ _ h => Finset.ext fun i => iff_of_eq (congrFun h i)

instance (priority := 10) faithful_coordinate [Coordinates I] : @Faithful I coordinateBits :=
  faithful_writtenAs fun _ _ h => Coordinates.position_injective (Fin.mk.inj h)

instance faithful_subtype [Faithful α] {P : α → Prop} : Faithful (Subtype P) := faithful_writtenAs Subtype.val_injective

instance faithful_equiv [Finite ι] [Faithful α] : Faithful (ι ≃ α) :=
  faithful_writtenAs (f := fun π : ι ≃ α => (π : ι → α)) DFunLike.coe_injective

instance faithful_sum [Faithful α] [Faithful β] : Faithful (α ⊕ β) :=
  faithful_writtenAs (f := fun s : α ⊕ β => (s.getLeft?, s.getRight?)) (by rintro (_ | _) (_ | _) <;> simp)

namespace Size

/-! ## Numbers -/

attribute [circuit] Nat.add_le_add Nat.mul_le_mul Bool.toNat_le

@[circuit] theorem succ (ha : a ≤ m) : a.succ ≤ m + 1 := by omega
@[circuit] theorem sub (ha : a ≤ m) : a - b ≤ m := by omega
@[circuit] theorem div (ha : a ≤ m) : a / b ≤ m := (Nat.div_le_self _ _).trans ha
@[circuit] theorem min (ha : a ≤ m) : Min.min a b ≤ m := by omega
@[circuit] theorem max (ha : a ≤ m) (hb : b ≤ n) : Max.max a b ≤ m + n := by omega
@[circuit] theorem val {i : Fin a} (ha : a ≤ m) : i.val ≤ m := by omega
@[circuit] theorem residue [Modulus p] {x : ZMod p} : x.val ≤ 64 := (x.val_lt.trans Modulus.small).le
@[circuit] theorem lee [Modulus p] {x : ZMod p} : EKEX.lee x ≤ 32 :=
  x.natAbs_valMinAbs_le.trans (by have := Modulus.small (p := p); omega)

/-! ## Index types -/

open Fintype (card)

@[circuit] theorem card_fin {i : Fintype (Fin a)} (h : a ≤ m) : @card _ i ≤ m := by
  obtain rfl : i = Fin.fintype a := Subsingleton.elim _ _
  exact (Fintype.card_fin a).trans_le h

@[circuit] theorem card_bool : card Bool ≤ 2 := by simp
@[circuit] theorem card_unit : card Unit ≤ 1 := by simp
@[circuit] theorem card_field [Modulus p] : card (ZMod p) ≤ 64 := (ZMod.card p).trans_le Modulus.small.le

variable [Fintype ι] [Fintype κ]

@[circuit] theorem card_sum (h : card ι ≤ m) (h' : card κ ≤ n) : card (ι ⊕ κ) ≤ m + n := by rw [Fintype.card_sum]; omega
@[circuit] theorem card_prod (h : card ι ≤ m) (h' : card κ ≤ n) : card (ι × κ) ≤ m * n := by rw [Fintype.card_prod]; exact Nat.mul_le_mul h h'
@[circuit] theorem card_option (h : card ι ≤ m) : card (Option ι) ≤ m + 1 := by rw [Fintype.card_option]; omega
@[circuit] theorem card_hot (h : card ι ≤ m) : card (Hot ι) ≤ m := h

@[circuit] theorem card_subtype {P : ι → Prop} {_ : Fintype (Subtype P)} (h : card ι ≤ m) : card (Subtype P) ≤ m :=
  (Fintype.card_le_of_injective _ Subtype.val_injective).trans h

@[circuit] theorem card_finset {A : Finset ι} (h : card ι ≤ m) : A.card ≤ m := A.card_le_univ.trans h
@[circuit] theorem card_range (h : a ≤ m) : (Finset.range a).card ≤ m := by simpa using h

/-! ## Bits -/

@[circuit] theorem len_bool : len Bool ≤ 1 := Complexity.len_bool.le
@[circuit] theorem len_unit : len Unit ≤ 0 := Complexity.len_unit.le
@[circuit] theorem len_prod (h : len α ≤ m) (h' : len β ≤ n) : len (α × β) ≤ m + n := Complexity.len_prod.trans_le (Nat.add_le_add h h')
@[circuit] theorem len_hot (h : card ι ≤ m) : len (Hot ι) ≤ m := Complexity.len_hot.trans_le h

@[circuit] theorem len_option (h : len α ≤ m) : len (Option α) ≤ 1 + m :=
  len_prod (α := Bool) (β := α) len_bool h

@[circuit] theorem len_pi {δ : ι → Type} [∀ i, Bits (δ i)] (h : card ι ≤ m) (h' : ∀ i, len (δ i) ≤ n) : len (∀ i, δ i) ≤ m * n :=
  Complexity.len_pi.trans_le <| (Finset.sum_le_sum fun i _ => h' i).trans (by simpa using Nat.mul_le_mul_right n h)

@[circuit] theorem len_matrix (h : len (ι → κ → α) ≤ m) : len (Matrix ι κ α) ≤ m := h

theorem clog_le (h : a ≤ 2 ^ k) : Nat.card (Fin (Nat.clog 2 a)) ≤ k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Nat.clog_le_of_le_pow h

@[circuit] theorem len_fin (h : a ≤ m) : len (Fin a) ≤ m.log2 + 1 := clog_le (h.trans Nat.lt_log2_self.le)
@[circuit] theorem len_field [Modulus p] : len (ZMod p) ≤ 6 := clog_le Modulus.small.le

end Size
end EKEX
