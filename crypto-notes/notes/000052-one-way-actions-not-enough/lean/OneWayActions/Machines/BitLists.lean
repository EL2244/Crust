import Shared.Complexity.Bits.Strings
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Cryptography.Definitions.Attackers

/-! # Strings of a fixed length as lists of bits -/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

variable {k : ℕ}

/-- The list of the bits of `x`. -/
def listOfStr (x : Str k) : List Bool := List.ofFn fun i => F2.toBool (x i)

/-- The first `k` bits of a list, padded with zeros. -/
def strOfList (k : ℕ) (l : List Bool) : Str k := fun i => F2.ofBool (l.getD i.val false)

@[simp] theorem length_listOfStr (x : Str k) : (listOfStr x).length = k := List.length_ofFn

@[simp] theorem strOfList_listOfStr_append (x : Str k) (l : List Bool) : strOfList k (listOfStr x ++ l) = x := by
  funext i
  simp [strOfList, listOfStr, List.getElem?_append_left]

@[simp] theorem strOfList_listOfStr (x : Str k) : strOfList k (listOfStr x) = x := by
  simpa using strOfList_listOfStr_append x []

theorem prefix_listOfStr_strOfList {l : List Bool} (le : l.length ≤ k) : l <+: listOfStr (strOfList k l) :=
  List.prefix_iff_getElem?.2 fun i lt => by simp [listOfStr, strOfList, lt, lt.trans_le le]

theorem listOfStr_strOfList {l : List Bool} (eq : l.length = k) : listOfStr (strOfList k l) = l :=
  ((prefix_listOfStr_strOfList eq.le).eq_of_length (by simpa)).symm

/-- A string can be cut or padded by way of its list of bits. -/
theorem resize_eq_strOfList (m : ℕ) (x : Str k) : resize k m x = strOfList m (listOfStr x) := by
  funext i
  by_cases inside : i.val < k
  · simp [resize_apply, strOfList, listOfStr, inside]
  · simp [resize_apply, strOfList, listOfStr, inside, F2.ofBool]

theorem strOfList_resize_append {m : ℕ} (le : k ≤ m) (x : Str k) (l : List Bool) :
    strOfList k (listOfStr (resize k m x) ++ l) = x := by
  obtain ⟨padding, eq⟩ := prefix_listOfStr_strOfList ((length_listOfStr x).trans_le le)
  rw [resize_eq_strOfList, ← eq, List.append_assoc, strOfList_listOfStr_append]

theorem strOfList_resize {m : ℕ} (le : k ≤ m) (x : Str k) : strOfList k (listOfStr (resize k m x)) = x := by
  simpa using strOfList_resize_append le x []

/-! ## In polynomial time -/

variable {α : Type} {e : α → Tree} {n : α → ℕ}

@[ptime] theorem ptime_listOfStr {x : ∀ a, Str (n a)} (hx : PTime e x) : PTime e fun a => listOfStr (x a) :=
  .ofFn (.of_listed_fin hx.listed) hx.unlam.f2ToBool

@[ptime] theorem ptime_strOfList {l : α → List Bool} (hn : PTime e n) (hl : PTime e l) :
    PTime e fun a => strOfList (n a) (l a) := by
  unfold strOfList
  ptime

/-- A number that is computed from a list of a given length has a bound that does not depend on the list. -/
theorem exists_bound_of_length {f : α → List Bool → ℕ} (hn : PTime e n)
    (hf : PTime (ext e fun _ => List Bool) fun p => f p.1 p.2) :
    ∃ bound : α → ℕ, PTime e bound ∧ ∀ a l, l.length = n a → f a l ≤ bound a := by
  have onStrings : PTime (ext e fun a => Str (n a)) fun p => f p.1 (listOfStr p.2) := by ptime
  obtain ⟨b, hb, le⟩ := onStrings.pbound.exists_forall_le (by ptime)
  obtain ⟨bound, hbound, le'⟩ := hb.exists_ptime
  exact ⟨bound, hbound, fun a l eq => listOfStr_strOfList eq ▸ (le ⟨a, strOfList (n a) l⟩).trans (le' a)⟩

end OneWayActions
