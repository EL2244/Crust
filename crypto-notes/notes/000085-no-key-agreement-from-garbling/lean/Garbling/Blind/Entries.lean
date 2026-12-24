import Garbling.Blind.Requests

/-!
# Lists of queries with answers

The paper's public list `Pub` and its private lists are partial tables. To answer from a list `P`, and to draw whatever
is not there, is to read the table `P.overlay H`, where `H` holds the entries that are still to be drawn.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

attribute [scoped simp] Finmap.mem_keys Finmap.keys_union Finmap.notMem_empty

namespace Entries

/-- The entries of the table `T` for the queries in `D`. -/
def of (T : Table) (D : Finset Query) : Entries :=
  Finmap.keysLookupEquiv.symm ⟨(D, fun q => if q ∈ D then some (T q) else none), by simp⟩

variable {P P' : Entries} {T T' H H' : Table} {D : Finset Query} {q : Query} {r : Answer}

theorem lookup_of : (of T D).lookup q = if q ∈ D then some (T q) else none := by simp [of]

@[simp] theorem keys_of : (of T D).keys = D := by simp [of]

@[simp] theorem mem_of : q ∈ of T D ↔ q ∈ D := by rw [← Finmap.mem_keys, keys_of]

@[simp] theorem lookup_of_eq_some : (of T D).lookup q = some r ↔ q ∈ D ∧ T q = r := by simp [lookup_of]

@[simp] theorem of_empty : of T ∅ = ∅ := Finmap.ext_lookup fun _ => by simp [lookup_of]

theorem of_congr (h : ∀ q ∈ D, T' q = T q) : of T' D = of T D :=
  Finmap.ext_lookup fun _ => by simp +contextual only [lookup_of, h]

theorem lookup_union : (P ∪ P').lookup q = (P.lookup q).or (P'.lookup q) :=
  Option.ext fun _ => by simp [Finmap.lookup_eq_none]

@[simp] theorem overlay_empty : (∅ : Entries).overlay H = H := rfl

theorem overlay_of_lookup (h : P.lookup q = some r) : P.overlay H q = r := by simp [overlay, h]

theorem overlay_of_notMem (h : q ∉ P) : P.overlay H q = H q := by simp [overlay, Finmap.lookup_eq_none.2 h]

theorem lookup_eq_overlay (h : q ∈ P) (H : Table) : P.lookup q = some (P.overlay H q) := by
  obtain ⟨r, hr⟩ := Finmap.mem_iff.1 h
  rw [overlay_of_lookup hr, hr]

theorem overlay_congr (h : q ∉ P → H q = H' q) : P.overlay H q = P.overlay H' q := by
  rw [← Finmap.lookup_eq_none] at h
  unfold overlay; cases e : P.lookup q <;> simp_all

theorem overlay_of : (of T D).overlay H q = if q ∈ D then T q else H q := by
  simp only [overlay, lookup_of]; split_ifs <;> rfl

theorem overlay_union : (P ∪ P').overlay H = P.overlay (P'.overlay H) :=
  funext fun q => by simp only [overlay, lookup_union, Option.getD_or]

@[simp] theorem overlay_overlay : P.overlay (P.overlay H) = P.overlay H :=
  funext fun _ => overlay_congr overlay_of_notMem

end Entries

end Garbling.Blind
