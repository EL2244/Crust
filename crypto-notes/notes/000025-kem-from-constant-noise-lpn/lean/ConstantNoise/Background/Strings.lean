import ConstantNoise.Definitions.Strings
import Shared.Probability.Basic

/-! # Writing and reading values

Every format that we use is a bijection between the values and the strings of its length. -/

noncomputable section
namespace ConstantNoise
variable {α β : Type} [Format α] [Format β] {l : ℕ}

@[simp] theorem Tape.take_apply (s : Tape) (i : Fin l) : s.take l i = s i := rfl

@[simp] theorem Tape.drop_apply (s : Tape) (l i : ℕ) : s.drop l i = s (l + i) := rfl

@[simp] theorem Tape.drop_zero (s : Tape) : s.drop 0 = s := by funext i; simp

@[simp] theorem Tape.drop_drop (s : Tape) (a b : ℕ) : (s.drop a).drop b = s.drop (a + b) := by
  funext i; simp [Nat.add_assoc]

@[simp] theorem bitLength_F2 : bitLength F2 = 1 := rfl

@[simp] theorem bitLength_prod : bitLength (α × β) = bitLength α + bitLength β := rfl

@[simp] theorem bitLength_array : bitLength (Fin l → α) = l * bitLength α := rfl

theorem toBits_prod (a : α) (b : β) : toBits (a, b) = toBits a ++ toBits b := rfl

theorem ofBits_prod (s : Tape) : (ofBits s : α × β) = (ofBits s, ofBits (s.drop (bitLength α))) := rfl

theorem ofBits_array (s : Tape) (i : Fin l) : (ofBits s : Fin l → α) i = ofBits (s.drop (i * bitLength α)) := rfl

theorem toBits_succ (x : Fin (l + 1) → α) : toBits x = toBits (x 0, fun i : Fin l => x i.succ) := by
  show (List.ofFn _).flatten = _ ++ (List.ofFn _).flatten
  rw [List.ofFn_succ, List.flatten_cons]

@[simp] theorem ofBits_str (s : Tape) : (ofBits s : Str l) = s.take l := by
  funext i
  show s (i * 1 + 0) = s i
  simp

theorem toBits_str (x : Str l) : toBits x = List.ofFn x := by
  induction l with
  | zero => rfl
  | succ l ih => rw [toBits_succ, toBits_prod, ih, List.ofFn_succ]; rfl

theorem tape_str (x : Str l) (i : ℕ) : tape x i = if h : i < l then x ⟨i, h⟩ else 0 := by
  rw [tape, toBits_str, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

@[simp] theorem tape_str_val (x : Str l) (i : Fin l) : tape x i = x i := by rw [tape_str, dite_eq_left i.2]

@[simp] theorem take_tape (x : Str l) : (tape x).take l = x := funext (tape_str_val x)

theorem tape_take (s : Tape) (l i : ℕ) : tape (s.take l) i = if i < l then s i else 0 := by
  rw [tape_str]; rfl

/-- Writing and reading are inverse to each other. -/
class LawfulFormat (α : Type) [Format α] : Prop where
  length_toBits (a : α) : (toBits a).length = bitLength α
  ofBits_eq_iff (s : Tape) (a : α) : ofBits s = a ↔ ∀ i < bitLength α, s i = tape a i

export LawfulFormat (length_toBits ofBits_eq_iff)
variable [LawfulFormat α]

theorem tape_of_le (a : α) {i : ℕ} (h : bitLength α ≤ i) : tape a i = 0 := by
  rw [tape, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rwa [length_toBits])]; rfl

theorem tape_prod (a : α) (b : β) (i : ℕ) :
    tape (a, b) i = if i < bitLength α then tape a i else tape b (i - bitLength α) := by
  simp only [tape, toBits_prod, List.getD_eq_getElem?_getD, List.getElem?_append, length_toBits]
  split <;> rfl

theorem tape_array (x : Fin l → α) (i : Fin l) {j : ℕ} (hj : j < bitLength α) :
    tape x (i * bitLength α + j) = tape (x i) j := by
  induction l with
  | zero => exact i.elim0
  | succ l ih =>
    have split : tape x = tape (x 0, fun i : Fin l => x i.succ) := by unfold tape; rw [toBits_succ]
    rw [split, tape_prod]
    induction i using Fin.cases with
    | zero => simp [hj]
    | succ i =>
      rw [Fin.val_succ, Nat.succ_mul, ite_eq_right (by omega), ← ih (fun i => x i.succ) i]
      congr 1
      omega

instance : LawfulFormat F2 where
  length_toBits _ := rfl
  ofBits_eq_iff s a := ⟨fun h i hi => by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; exact h, fun h => h 0 Nat.one_pos⟩

instance [LawfulFormat β] : LawfulFormat (α × β) where
  length_toBits p := by rw [toBits_prod, List.length_append, length_toBits, length_toBits]; rfl
  ofBits_eq_iff s := by
    rintro ⟨a, b⟩
    simp only [ofBits_prod, Prod.mk.injEq, ofBits_eq_iff, tape_prod, bitLength_prod, Tape.drop_apply]
    refine ⟨fun ⟨ha, hb⟩ i hi => ?_, fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · split
      · exact ha i ‹_›
      · rw [← hb _ (by omega)]; congr 1; omega
    · rw [h i (by omega), ite_eq_left hi]
    · rw [h _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

instance : LawfulFormat (Fin l → α) where
  length_toBits x := by
    induction l with
    | zero => rw [bitLength_array, Nat.zero_mul]; rfl
    | succ l ih =>
      rw [toBits_succ, toBits_prod, List.length_append, ih, length_toBits, bitLength_array, bitLength_array]
      ring
  ofBits_eq_iff s x := by
    simp only [funext_iff, ofBits_array, ofBits_eq_iff, bitLength_array, Tape.drop_apply]
    refine ⟨fun h p hp => ?_, fun h i j hj => ?_⟩
    · let q : Fin (l * bitLength α) := ⟨p, hp⟩
      have e : p = q.divNat * bitLength α + q.modNat := (Nat.div_add_mod' p _).symm
      rw [e, h _ _ q.modNat.2, tape_array x _ q.modNat.2]
    · rw [h _ (by nlinarith [i.2]), tape_array x i hj]

@[simp] theorem ofBits_tape (a : α) : ofBits (tape a) = a := (ofBits_eq_iff _ _).2 fun _ _ => rfl

theorem tape_ofBits (s : Tape) {i : ℕ} (h : i < bitLength α) : tape (ofBits s : α) i = s i :=
  ((ofBits_eq_iff s _).1 rfl i h).symm

theorem ofBits_congr {s s' : Tape} (h : ∀ i < bitLength α, s i = s' i) : (ofBits s : α) = ofBits s' :=
  (ofBits_eq_iff _ _).2 fun i hi => by rw [tape_ofBits _ hi, h i hi]

theorem tape_injective : Function.Injective (tape : α → Tape) := Function.LeftInverse.injective ofBits_tape

theorem toBits_injective : Function.Injective (toBits : α → List F2) := fun a b h =>
  tape_injective (by unfold tape; rw [h])

theorem toBits_eq_ofFn (a : α) : toBits a = List.ofFn ((tape a).take (bitLength α)) :=
  List.ext_getElem (by simp [length_toBits]) fun i h _ => by simp [tape, h]

@[simp] theorem reread_self (a : α) : reread a = a := ofBits_tape a

/-- Passing through a type that is at least as long loses nothing. -/
theorem tape_reread [LawfulFormat β] (h : bitLength α ≤ bitLength β) (a : α) : tape (reread a : β) = tape a := by
  funext i
  by_cases hi : i < bitLength β
  · exact tape_ofBits _ hi
  · rw [tape_of_le _ (by omega), tape_of_le _ (by omega)]

theorem reread_reread [LawfulFormat β] (h : bitLength α ≤ bitLength β) (a : α) : reread (reread a : β) = a := by
  rw [reread, tape_reread h, ofBits_tape]

theorem reread_ofBits [LawfulFormat β] (h : bitLength β ≤ bitLength α) (s : Tape) :
    (reread (ofBits s : α) : β) = ofBits s :=
  ofBits_congr fun _ hi => tape_ofBits _ (by omega)

/-- Two types of the same length hold the same information. -/
def rereadEquiv [LawfulFormat β] (h : bitLength α = bitLength β) : α ≃ β :=
  ⟨reread, reread, reread_reread h.le, reread_reread h.ge⟩

/-- The beginning of a uniform value is uniform. -/
theorem law_reread [LawfulFormat β] [Finite α] [Nonempty α] [Finite β] [Nonempty β] (h : bitLength β ≤ bitLength α) :
    law (reread : α → β) = unif β :=
  law_fst_of_bijective (rereadEquiv (α := α) (β := β × Str (bitLength α - bitLength β)) (by simp; omega)).bijective

end ConstantNoise
