import MerklePuzzles.Cost.Numbers
import MerklePuzzles.Models.Programs.Timed
import MerklePuzzles.Models.Realized
import Shared.Complexity.WordRAM.Fast.Lists
import Shared.Complexity.WordRAM.Fast.Machine

/-!
# Lists and arrays

A routine works on arrays, while a program reads and prints lists. One pass converts either into the other.
-/

noncomputable section
namespace MerklePuzzles.Programs
open Complexity Words

/-- A list as an array. -/
def ofList (l : List ℕ) : Words := fun i => l[i]?.getD 0

/-- The first `m` entries of an array, as a list. -/
def toList (m : ℕ) (x : Words) : List ℕ := List.ofFn fun i : Fin m => x i

@[simp] theorem length_toList (m : ℕ) (x : Words) : (toList m x).length = m := List.length_ofFn

section
variable {X : Type} [Written X] (x : X)

@[simp] theorem length_cells : (cells x).length = Written.length X := by simp [cells]

theorem toList_wires : toList (Written.length X) (ofBits (wires x)) = cells x :=
  List.ext_getElem (by simp) (by simp [cells, toList, ofBits, wires])

theorem ofList_cells : ofList (cells x) = ofBits (wires x) := by
  funext i
  by_cases lt : i < Written.length X <;> simp [← toList_wires, ofList, toList, ofBits, lt]

end

theorem take_withCoins {m r w : ℕ} (x : BitString m) (coins : BitString r) (le : 2 * (m + r) ≤ w) :
    take w (withCoins x coins) = withCoins x coins := by
  funext i
  simp only [take, withCoins, ofBits]
  split_ifs <;> first | rfl | omega

variable [Scale] {a : ℝ} {m : ℕ → ℕ}

/-- The number that fixes the length of a program's words depends only on `N`. -/
theorem scale_input {X : Type} [Written X] (N : ℕ) (x : X) :
    WordRAM.scale (N :: scale N :: cells x) = max (Written.length X + 2) (scale N) := by
  have := le_scale N
  refine le_antisymm (WordRAM.scale_le_iff.2 ⟨by simp, ?_⟩)
    (max_le (le_trans (by simp) (WordRAM.length_le_scale _)) (WordRAM.le_scale (by simp)))
  simp only [List.forall_mem_cons, cells, List.forall_mem_map]
  exact ⟨by omega, by omega, fun b _ => by have := b.toNat_le; omega⟩

/-- A polynomially large number has `n ^ o(1)` bits. -/
theorem small_log2 : Poly m → Small fun N => (m N).log2
  | ⟨_, _⟩ => .of_le (fun N => Nat.log 2 (m N)) fun _ => Nat.log2_eq_log_two.le

namespace Timed

theorem toList (hm : Limit m a) : Timed a fun N => toList (m N) :=
  let ⟨T, grows, le, length⟩ := ((hm.timed.ignoreInput (α := Words)).mono hm.grows.nonneg).covering hm.grows
  ⟨T, grows, length.ofFn (length.lam (by fast) fun _ => le _) fun _ => le _⟩

/-- The members of a list, by their positions. -/
theorem entries (hm : Limit m a) : Timed a fun N (l : List ℕ) (j : ℕ) => (l.take (m N))[j]? := by
  have start : Timed 0 fun _ (l : List ℕ) => (l, fun _ : ℕ => (none : Option ℕ)) := instant (by fast)
  have step : Timed 0 fun _ (p : List ℕ × ℕ × List ℕ × (ℕ → Option ℕ)) =>
      (p.2.2.1.tail, Function.update p.2.2.2 p.2.1 p.2.2.1.head?) := instant (by fast)
  refine (scan (fun _ (l : List ℕ) i => (l.drop i, fun j : ℕ => (l.take i)[j]?)) hm start step
    (fun _ l i _ => Prod.ext List.tail_drop.symm (funext fun j => ?_)) hm.grows.poly
    fun _ l B _ fits i _ => ?_).map fun p => p.2
  · simp only [Function.update_apply, List.getElem?_take, List.head?_drop]
    grind
  · exact ⟨fun v mem => fits v (List.mem_of_mem_drop mem),
      fun j => WordRAM.fits_option.2 fun v eq => fits v (List.mem_of_mem_take (List.mem_of_getElem? eq))⟩

theorem ofList (hm : Limit m a) : Timed a fun N (l : List ℕ) => ofList (l.take (m N)) := by
  have values := take hm (fun _ (entry : ℕ → Option ℕ) i => (entry i).getD 0) (instant (by fast))
  refine (values.comp (entries hm)).congr fun N l => funext fun i => ?_
  by_cases lt : i < m N <;> simp [Words.take, Programs.ofList, lt]

end Timed

end MerklePuzzles.Programs
