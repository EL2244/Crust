import RangeAvoidance.Strings
import Shared.Complexity.Classes.Amplification
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Calculus.Strings
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Probability.Part

/-!
# Lists of bits and strings of a fixed length

Machines read lists of any length, and circuits read strings of one length. This file passes between the two.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {n m : ℕ}

/-- A string as a list. -/
def toBits (x : Str n) : List Bool := List.ofFn fun i => F2.toBool (x i)

/-- The first `n` bits of a list, with zeros if it is too short. -/
def ofBits (n : ℕ) (l : List Bool) : Str n := fun i => F2.ofBool (l.getD i.val false)

@[simp] theorem length_toBits (x : Str n) : (toBits x).length = n := List.length_ofFn

@[simp] theorem ofBits_toBits (x : Str n) : ofBits n (toBits x) = x := funext fun i => by simp [ofBits, toBits]

theorem coinProb_eq_pr_toBits (E : List Bool → Prop) : coinProb m E = (unif (Str m)).pr fun r => E (toBits r) := by
  let bits : Str m ≃ (Fin m → Bool) :=
    ⟨fun x i => F2.toBool (x i), fun x i => F2.ofBool (x i), fun _ => by simp, fun _ => by simp⟩
  exact (coinProb_eq_pr m E).trans (pr_unif_equiv bits fun r => E (List.ofFn r)).symm

/-- Coins that are not read do not matter. -/
theorem coinProb_ofBits (le : n ≤ m) (E : Str n → Prop) : (coinProb m fun r => E (ofBits n r)) = (unif (Str n)).pr E := by
  rw [coinProb_eq_pr_toBits, ← pr_unif_comp (law_restrict (Ω := F2) (e := Fin.castLE le) fun _ _ h => Fin.ext (Fin.mk.inj h)) E]
  refine Law.pr_congr _ fun r => iff_of_eq (congrArg E (funext fun i => ?_))
  simp [ofBits, toBits, i.2.trans_le le, Fin.castLE]

/-- What follows the first 1. In this way the strings of one length stand for all shorter lists. -/
def unpad (x : Str n) : List Bool := ((toBits x).dropWhile fun b => !b).tail

/-- The list with a 1 in front of it, and enough zeros in front of that. -/
def pad (n : ℕ) (l : List Bool) : Str n := ofBits n (List.replicate (n - (l.length + 1)) false ++ true :: l)

theorem toBits_ofBits {l : List Bool} (h : l.length = n) : toBits (ofBits n l) = l :=
  List.ext_getElem (by simp [h]) fun i _ hi => by simp [toBits, ofBits, hi]

theorem unpad_pad {l : List Bool} (h : l.length < n) : unpad (pad n l) = l := by
  rw [unpad, pad, toBits_ofBits (by simp; omega), List.dropWhile_append_of_pos (by simp)]
  simp

variable {α : Type} {e : α → Tree} {k : α → ℕ}

@[ptime] theorem ptime_toBits {x : ∀ a, Str (k a)} (hx : PTime e x) : PTime e fun a => toBits (x a) := by
  have := PTime.of_listed_fin hx.listed
  unfold toBits
  ptime

@[ptime] theorem ptime_ofBits {l : α → List Bool} (hk : PTime e k) (hl : PTime e l) :
    PTime e fun a => ofBits (k a) (l a) := by
  unfold ofBits
  ptime

@[ptime] theorem ptime_unpad {x : ∀ a, Str (k a)} (hx : PTime e x) : PTime e fun a => unpad (x a) := by
  unfold unpad
  ptime

@[ptime] theorem ptime_pad {l : α → List Bool} (hk : PTime e k) (hl : PTime e l) : PTime e fun a => pad (k a) (l a) := by
  unfold pad
  ptime

/-- A string read as a number in binary. -/
theorem btime_num {x : ∀ a, Str (k a)} (hx : PTime e x) : BTime e fun a => num (x a) :=
  have := PTime.of_listed_fin hx.listed
  .sumNat (f := fun a i => (x a i).val * 2 ^ i.val) (by ptime) (.mul_two_pow (PTime.btime (by ptime)) (by ptime))

end RangeAvoidance
