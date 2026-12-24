import OneWayHelp.Machines.Calculus
import Shared.Complexity.PolyTime.Calculus.Strings

/-! # Cutting and joining strings -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

section
variable {n a b : ℕ}

/-- The `b` bits from the place `a` on. Beyond its end a string consists of zeros. -/
def substring (a b : ℕ) (x : Str n) : Str b := fun i => orZero x (a + i.val)

/-- Two strings, one after the other, padded to `n` bits. -/
def joined (n : ℕ) (u : Str a) (w : Str b) : Str n :=
  fun i => if i.val < a then orZero u i.val else orZero w (i.val - a)

theorem substring_substring (le : a ≤ n) (u : Str a) : substring 0 a (substring 0 n u) = u :=
  funext fun i => by simp [substring, orZero, i.2.trans_le le]

theorem substring_joined_left (le : a ≤ n) (u : Str a) (w : Str b) : substring 0 a (joined n u w) = u :=
  funext fun i => by simp [substring, joined, orZero, i.2.trans_le le]

theorem substring_joined_right (le : a + b ≤ n) (u : Str a) (w : Str b) : substring a b (joined n u w) = w :=
  funext fun i => by simp [substring, joined, orZero, show a + i.val < n by omega, show ¬a + i.val < a by omega]

theorem joined_substring (le : n ≤ a + b) (x : Str n) : joined n (substring 0 a x) (substring a b x) = x := by
  funext i
  by_cases h : i.val < a
  · simp [substring, joined, orZero, h]
  · simp [substring, joined, orZero, h, show i.val - a < b by omega, Nat.add_sub_cancel' (not_lt.1 h)]

/-- Disjoint parts of a uniform string are uniform and independent. -/
theorem ex_substrings (le : a + b ≤ n) (φ : Str a → Str b → ℝ) :
    ((unif (Str n)).ex fun x => φ (substring 0 a x) (substring a b x)) =
      (unif (Str a)).ex fun u => (unif (Str b)).ex (φ u) := by
  let place (i : Fin a ⊕ Fin b) : Fin n := (finSumFinEquiv i).castLE le
  have distinct : Function.Injective place := (Fin.castLE_injective le).comp finSumFinEquiv.injective
  have bit (x : Str n) (i) : orZero x (place i) = x (place i) := dite_eq_left _
  calc _ = (unif (Str n)).ex fun x => φ (fun i => x (place (.inl i))) fun i => x (place (.inr i)) := by
        simp only [← bit]
        unfold substring
        simp [place]
    _ = (unif (Fin a ⊕ Fin b → F2)).ex fun y => φ (y ∘ .inl) (y ∘ .inr) :=
        ex_unif_comp (law_coordinates distinct) fun y => φ (y ∘ .inl) (y ∘ .inr)
    _ = _ := (ex_unif_equiv (Equiv.sumArrowEquivProdArrow ..) fun p => φ p.1 p.2).trans (ex_unif_pair _)

open Classical in
theorem pr_substrings (le : a + b ≤ n) (E : Str a → Str b → Prop) :
    ((unif (Str n)).pr fun x => E (substring 0 a x) (substring a b x)) =
      (unif (Str a)).ex fun u => (unif (Str b)).pr (E u) := ex_substrings le fun u w => if E u w then 1 else 0

end

variable {α : Type} {e : α → Tree} {n a b : α → ℕ}

@[ptime] theorem ptime_substring {x : ∀ p, Str (n p)} (ha : PTime e a) (hb : PTime e b) (hx : PTime e x) :
    PTime e fun p => substring (a p) (b p) (x p) := by unfold substring; polytime

@[ptime] theorem ptime_joined {u : ∀ p, Str (a p)} {w : ∀ p, Str (b p)} (hn : PTime e n) (ha : PTime e a)
    (hu : PTime e u) (hw : PTime e w) : PTime e fun p => joined (n p) (u p) (w p) := by unfold joined; polytime

end OneWayHelp
