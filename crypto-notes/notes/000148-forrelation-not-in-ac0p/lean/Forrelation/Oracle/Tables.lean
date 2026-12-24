import Forrelation.Definitions

/-!
# An oracle is a sequence of inputs to Forrelation

The strings of length `k + 1` are the `2 N` variables for `N = 2 ^ k`: the first bit says which list is meant, and the
others give the position in it.
-/

noncomputable section
namespace Forrelation
open Complexity

/-- The string that stands for a variable. -/
def address {k : ℕ} (v : Variable k) : List Bool := v.1 :: List.ofFn v.2

open Classical in
/-- The input `Oₖ` that the oracle holds at the strings of length `k + 1`. -/
def table (O : Lang) (k : ℕ) : Input k := fun v => decide (address v ∈ O)

/-- The input satisfies the promise of Forrelation. -/
def Promised {k : ℕ} (z : Input k) : Prop := z ∈ (forrelation k).yes ∨ z ∈ (forrelation k).no

/-- The language that separates the classes: the strings of those lengths `k` for which `Oₖ` is forrelated. -/
def forrelatedLengths (O : Lang) : Lang := {x | table O x.length ∈ (forrelation x.length).yes}

/-- The oracle that holds the given inputs. -/
def oracleOf (T : ∀ k, Input k) : Lang := {w | ∃ k v, address v = w ∧ T k v = true}

variable {T T' : ∀ k, Input k}

@[simp] theorem length_address {k : ℕ} (v : Variable k) : (address v).length = k + 1 := by simp [address]

theorem address_mem_oracleOf {k : ℕ} (v : Variable k) : address v ∈ oracleOf T ↔ T k v = true := by
  refine ⟨fun ⟨k', v', same, h⟩ => ?_, fun h => ⟨k, v, rfl, h⟩⟩
  obtain rfl : k' = k := by simpa using congrArg List.length same
  obtain rfl : v' = v := Prod.ext (List.cons.inj same).1 (List.ofFn_injective (List.cons.inj same).2)
  exact h

@[simp] theorem table_oracleOf (k : ℕ) : table (oracleOf T) k = T k := by
  funext v
  simp [table, address_mem_oracleOf]

/-- Whether `w` is in the oracle depends only on the variable for which `w` stands. -/
theorem mem_oracleOf_congr {w : List Bool} (same : ∀ k v, address v = w → T k v = T' k v) :
    w ∈ oracleOf T ↔ w ∈ oracleOf T' :=
  exists₂_congr fun k v => and_congr_right fun h => by rw [same k v h]

end Forrelation
