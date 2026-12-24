import ConstantNoise.Coins.Arithmetic
import ConstantNoise.Programming.Shuffling

/-! # Wiring and small circuits

Most of what the simulation does with strings is to cut them up and put them together, which is wiring and costs
nothing. This file has the rules for that, and the small operations that are used everywhere, such as adding strings and
looking up a function of a few bits. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {α β : Type} [Bits α] [Bits β] {l : ℕ}

/-- Compute the number of bits of a type. -/
macro "count_bits" : tactic => `(tactic| simp only [len_prod, len_fun, len_F2, len_bool, len_unit, Cryptography.len_option,
  Fintype.card_fin, Fintype.card_prod, Nat.mul_one])

theorem len_str : len (Str l) = l := by count_bits

theorem _root_.Complexity.IsProj.at {ι : Type} [Finite ι] {f : α → ι → β} (h : IsProj f) (i : ι) : IsProj fun a => f a i :=
  (IsProj.apply i).comp h

/-! ## Tapes -/

/-- Every bit of the tape `s a` is a bit of `a` or a constant. -/
def WiredTape (s : α → Tape) : Prop := ∀ i, IsProj fun a => s a i

theorem WiredTape.drop {s : α → Tape} (h : WiredTape s) (l : ℕ) : WiredTape fun a => (s a).drop l := fun _ => h _

theorem WiredTape.take {s : α → Tape} (h : WiredTape s) (l : ℕ) : IsProj fun a => (s a).take l := .pi fun _ => h _

theorem _root_.Complexity.IsProj.wiredTape [Format β] [Wired β] {f : α → β} (h : IsProj f) : WiredTape fun a => tape (f a) :=
  fun i => isProj_tape i h

/-! ## Optional values

An optional value is a bit that says whether it is present, followed by the value or by zeros. -/

theorem isSome_iff_bit (o : Option β) : o.isSome ↔ bit (α := Option β) (Sum.inl ()) o = 1 := by
  cases o
  · exact iff_of_false (by simp) zero_ne_one
  · exact iff_of_true rfl rfl

theorem isProj_getD [ZeroBits β] {f : α → Option β} (h : IsProj f) : IsProj fun a => (f a).getD zeroBits := fun j => by
  have same (o : Option β) : bit j (o.getD zeroBits) = bit (α := Option β) (Sum.inr j) o := by
    cases o
    · exact bit_zeroBits j
    · rfl
  simpa only [same] using h (Sum.inr j)

/-! ## Numbers -/

theorem tape_eq_digit (x : Str l) (i : ℕ) : tape x i = binDigit (num x) i := by
  rw [tape_str]
  split
  · exact (congrFun (bin_num x) _).symm
  · rw [binDigit, Nat.testBit_lt_two_pow ((num_lt x).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; rfl

/-- Shifts are wiring. -/
theorem isProj_shift {f : α → Str l} (h : IsProj f) (n a b : ℕ) : IsProj fun x => bin n (num (f x) / 2 ^ a * 2 ^ b) := by
  have same (x : Str l) : bin n (num x / 2 ^ a * 2 ^ b) = fun i : Fin n => if b ≤ i then tape x (i - b + a) else 0 := by
    funext i
    by_cases le : b ≤ i <;> simp [tape_eq_digit, bin, binDigit, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, le]
  simp only [same]
  exact .pi fun i => .ite _ (isProj_tape _ h) (.const 0)

/-! ## Operations -/

theorem computes_add [AddCommGroup β] [LinearBits β] {f g : α → β} (hf : IsProj f) (hg : IsProj g) :
    Computes (fun a => f a + g a) (len β) :=
  ((hf.hasCirc (s := 0)).add (hg.hasCirc (s := 0))).computes.mono (by omega)

theorem computes_gate (op : F2 → F2 → F2) : Computes (fun p : F2 × F2 => op p.1 p.2) 1 :=
  (IsProj.op op IsProj.id.fst IsProj.id.snd).computes

/-- Keep a value only if a bit is 1. -/
theorem computes_guard : Computes (fun p : F2 × β => if p.1 = 1 then some p.2 else none) (len β + 3) :=
  (Computes.ite (isProj_some IsProj.id.snd).computes (IsProj.const none).computes IsProj.id.fst fun _ => Iff.rfl).mono
    (by rw [Cryptography.len_option]; omega)

/-- Apply a routine to each entry of an array. -/
theorem Computes.each {f : α → β} {t : ℕ} (h : Computes f t) (l : ℕ) : Computes (fun (x : Fin l → α) i => f (x i)) (l * t) :=
  (Computes.pi fun i => h.comp_proj (IsProj.id.at i)).mono (by rw [Fintype.card_fin])

/-- Any function from at most `a ≤ 64` bits to at most `b` bits. -/
theorem Computes.table [Faithful α] [Nonempty α] (f : α → β) (a b : ℕ) (h : len α ≤ a ∧ a ≤ 64 ∧ len β ≤ b) :
    Computes f (a + b + 3) :=
  (Computes.small f (by omega)).mono (by omega)

/-- Advance a counter. -/
theorem computes_succ (short : l ≤ 144) : Computes (fun x : Str l => bin l (num x + 1)) 468 :=
  ((Binary.hasCirc_increment l).computes.comp_proj (IsProj.id.prodMk (.const 1))).mono (by omega)

end ConstantNoise
