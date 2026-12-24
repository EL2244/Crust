import Shared.Complexity.Math.F2
import Shared.Complexity.PolyTime.Calculus.Types
import Shared.Cryptography.Definitions.Attackers

/-! # Strings of a fixed length and lists of bits -/

namespace Bridges
open Complexity Cryptography

variable {α : Type} {e : α → Complexity.Tree}

/-- A string as a list. -/
def toList {n : ℕ} (x : Str n) : List Bool := List.ofFn fun i => decide (x i = 1)

/-- The first `n` bits of a list, filled up with zeros. -/
def ofList (n : ℕ) (y : List Bool) : Str n := fun i => if y.getD i false = true then 1 else 0

theorem ofList_toList {n : ℕ} (x : Str n) : ofList n (toList x) = x :=
  funext fun i => by simpa [ofList, toList] using (F2.eq_ite (x i)).symm

theorem toList_ofList {n : ℕ} {y : List Bool} (h : y.length = n) : toList (ofList n y) = y :=
  List.ext_getElem (by simp [toList, h]) fun i _ hi => by cases h : y[i] <;> simp [toList, ofList, hi, h]

@[ptime] theorem ptime_toList {n : α → ℕ} {x : ∀ a, Str (n a)} (hx : PTime e x) : PTime e fun a => toList (x a) :=
  .ofFn (.of_listed_fin hx.listed) (.decide (.eq hx.unlam (.const 1)))

@[ptime] theorem ptime_ofList {n : α → ℕ} {y : α → List Bool} (hn : PTime e n) (hy : PTime e y) :
    PTime e fun a => ofList (n a) (y a) :=
  .lam (.fin hn) (.ite (.eq (.getD hy.weaken (.finVal .var) (.const false)) (.const true)) (.const 1) (.const 0))

end Bridges
