import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Classes.Recognized
import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.Definitions.Attackers

/-! # Writing any value as a string of a given length -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

section
variable {Y K : Type} [Coded Y] [Coded K] {n : ℕ}

/-- The code of `y`, filled up with zeros. -/
def padCode (n : ℕ) (y : Y) : Str n := fun i => F2.ofBool ((encode y).getD i.val false)

/-- The value whose code a string begins with, or `blank` if there is none. -/
def unpadCode (blank : Y) (x : Str n) : Y := (ofPrefix Y (List.ofFn fun i => F2.toBool (x i))).getD blank

theorem unpadCode_padCode (blank : Y) {y : Y} (fits : (enc y).size ≤ n) : unpadCode blank (padCode n y) = y := by
  rw [← codeLength_eq, codeLength] at fits
  have bits : (List.ofFn fun i => F2.toBool (padCode n y i)) =
      encode y ++ List.replicate (n - (encode y).length) false :=
    List.ext_getElem (by simp; omega) fun i _ _ => by
      by_cases lt : i < (encode y).length <;> simp [padCode, List.getElem_append, lt]
  rw [unpadCode, bits, ofPrefix_append, Option.getD_some]

/-- A function on padded strings, as a function on the values that they stand for. -/
def throughCodes (blank : K) (g : Str n → Str n) (y : Y) : K := unpadCode blank (g (padCode n y))

end

variable {α : Type} {e : α → Tree} {Y : α → Type} [∀ a, Coded (Y a)] {n : α → ℕ} {y : ∀ a, Y a}

@[polytime] theorem ptime_padCode (hn : PTime e n) (hy : PTime e y) : PTime e fun a => padCode (n a) (y a) := by
  have := hy.encode
  unfold padCode
  polytime

@[polytime] theorem ptime_unpadCode {x : ∀ a, Str (n a)} (hY : Recognized e Y) (hn : PTime e n) (hy : PTime e y)
    (hx : PTime e x) : PTime e fun a => unpadCode (y a) (x a) :=
  (PTime.ofPrefix hY (by polytime)).optionGetD hy

end OneWayHelp
