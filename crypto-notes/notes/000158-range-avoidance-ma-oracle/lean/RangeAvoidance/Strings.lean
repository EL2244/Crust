import RangeAvoidance.Definitions
import Shared.Complexity.PolyTime.Tactic
import Shared.Complexity.PolyTime.Calculus.Pull
import Shared.Complexity.PolyTime.Calculus.Algebra
import Shared.Complexity.PolyTime.Calculus.Finset
import Shared.Probability.Uniform

/-!
# Bit strings

The first string with a property, prefixes, and writing several strings side by side.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {n : ℕ}

/-- A string as a point of the lexicographic order, with 0 before 1. -/
def lex (x : Str n) : Lex (Fin n → ℕ) := toLex fun i => (x i).val

theorem lex_injective : Function.Injective (lex (n := n)) := toLex.injective.comp (ZMod.val_injective 2).comp_left

/-- `x` comes before `y`. -/
def Before (x y : Str n) : Prop := lex x < lex y

theorem before_iff {x y : Str n} : Before x y ↔ ∃ i, x i = 0 ∧ y i = 1 ∧ ∀ j, j < i → x j = y j :=
  have bits : ∀ a b : F2, a.val < b.val ↔ a = 0 ∧ b = 1 := by decide
  show (∃ i, (∀ j < i, (x j).val = (y j).val) ∧ (x i).val < (y i).val) ↔ _ from
    exists_congr fun i => by simp only [bits, (ZMod.val_injective 2).eq_iff]; exact and_rotate

/-- `x` is the first string with the property `P`. -/
def IsFirst (P : Str n → Prop) (x : Str n) : Prop := MinimalFor P lex x

theorem IsFirst.not_before {P : Str n → Prop} {x y : Str n} (hx : IsFirst P x) (hy : P y) : ¬Before y x := hx.not_lt hy

theorem IsFirst.unique {P : Str n → Prop} {x y : Str n} (hx : IsFirst P x) (hy : IsFirst P y) : x = y :=
  lex_injective ((hx.le hy.1).antisymm (hy.le hx.1))

theorem exists_isFirst {P : Str n → Prop} (h : ∃ x, P x) : ∃ x, IsFirst P x := (Set.toFinite {x | P x}).exists_minimalFor lex _ h

open Classical in
/-- The first string with the property `P`, if there is one. -/
def first (P : Str n → Prop) : Option (Str n) := if h : ∃ x, P x then some (exists_isFirst h).choose else none

theorem first_eq_some {P : Str n → Prop} {x : Str n} : first P = some x ↔ IsFirst P x := by
  unfold first
  split
  · next h =>
    exact ⟨fun eq => Option.some.inj eq ▸ (exists_isFirst h).choose_spec,
      fun hx => congrArg some ((exists_isFirst h).choose_spec.unique hx)⟩
  · next h => exact ⟨nofun, fun hx => (h ⟨x, hx.1⟩).elim⟩

theorem first_eq_none {P : Str n → Prop} : first P = none ↔ ∀ x, ¬P x := by
  unfold first
  split <;> simp_all

/-- `x` with the bit number `k` set to `b`. -/
def setBit (x : Str n) (k : ℕ) (b : F2) : Str n := fun i => if i.val = k then b else x i

/-- The first `k` bits of `π`, followed by the rest of `τ`. -/
def splice (k : ℕ) (π τ : Str n) : Str n := fun i => if i.val < k then π i else τ i

theorem splice_zero (π τ : Str n) : splice 0 π τ = τ := funext fun _ => ite_eq_right (Nat.not_lt_zero _)

theorem splice_all (π τ : Str n) : splice n π τ = π := funext fun i => ite_eq_left i.2

/-- A string with a given prefix has one of the two next longer prefixes. -/
theorem splice_succ {k : ℕ} (hk : k < n) (π τ : Str n) : splice (k + 1) (setBit π k (τ ⟨k, hk⟩)) τ = splice k π τ := by
  funext ⟨i, hi⟩
  simp only [splice, setBit]
  rcases Nat.lt_trichotomy i k with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The strings `f 0, f 1, …` side by side, each in a slot of `w` bits. -/
def sideBySide (B w : ℕ) (f : ℕ → Str n) : Str B := fun i => orZero (f (i.val / w)) (i.val % w)

/-- The first `n` bits of the slot number `k`, when the slots have `w` bits. -/
def slot {B : ℕ} (n w : ℕ) (y : Str B) (k : ℕ) : Str n := fun i => orZero y (w * k + i.val)

theorem slot_sideBySide {B w k : ℕ} (f : ℕ → Str n) (hn : n ≤ w) (hk : w * (k + 1) ≤ B) :
    slot n w (sideBySide B w f) k = f k := by
  funext i
  have hi : i.val < w := i.2.trans_le hn
  have lt : w * k + i.val < B := by rw [Nat.mul_succ] at hk; omega
  have div : (w * k + i.val) / w = k := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; rfl
  simp [slot, sideBySide, orZero, lt, div, Nat.mod_eq_of_lt hi]

end RangeAvoidance
