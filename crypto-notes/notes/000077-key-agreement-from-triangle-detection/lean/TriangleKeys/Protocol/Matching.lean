import TriangleKeys.Protocol.Field

/-! # The first match between two lists -/

noncomputable section
namespace TriangleKeys
open Finset Function

section
variable {N : ℕ} [NeZero N] {p : Fin N → Prop} {V W : Type} {mine list : Fin N → V}

open Classical in
/-- The only number with a property. It is written as a sum, so that it is visibly a formula. -/
def theOnly (p : Fin N → Prop) : Fin N := Fin.ofNat N (∑ k, if p k then k.val else 0)

theorem theOnly_eq {k : Fin N} (holds : p k) (unique : ∀ j, p j → j = k) : theOnly p = k := by
  rw [theOnly, Fintype.sum_eq_single k fun j ne => ite_eq_right (mt (unique j) ne), ite_eq_left holds, Fin.ofNat_val_eq_self]

/-- A formula for `Fin.find`, the least number with a property. -/
def least (p : Fin N → Prop) : Fin N := theOnly fun k => p k ∧ ∀ j < k, ¬p j

theorem least_eq_find [DecidablePred p] (h : ∃ k, p k) : least p = Fin.find p h :=
  theOnly_eq ((Fin.find_eq_iff h).1 rfl) fun _ first => ((Fin.find_eq_iff h).2 first).symm

theorem least_spec (h : ∃ k, p k) : p (least p) ∧ ∀ j < least p, ¬p j := by
  classical
  exact (Fin.find_eq_iff h).1 (least_eq_find h).symm

theorem find?_eq_least [DecidablePred p] : Fin.find? (p ·) = if ∃ k, p k then some (least p) else none :=
  Fin.find?_decide_eq_dite.trans (dite_congr rfl (fun h => congrArg some (least_eq_find h).symm) fun _ => rfl)

/-- Two lists have an entry in common. -/
def Meet (mine list : Fin N → V) : Prop := ∃ j π, list π = mine j

/-- Where the first of my entries that is in the list stands among my own. -/
def myPlace (mine list : Fin N → V) : Fin N := least fun j => ∃ π, list π = mine j

/-- Where it first stands in the list. -/
def listPlace (mine list : Fin N → V) : Fin N := least fun π => list π = mine (myPlace mine list)

theorem Meet.places (h : Meet mine list) : list (listPlace mine list) = mine (myPlace mine list) :=
  (least_spec (least_spec h).1).1

open Classical in
theorem firstMatch_eq (mine list : Fin N → V) :
    firstMatch mine list = if Meet mine list then some (myPlace mine list, listPlace mine list) else none := by
  split_ifs with meet
  · obtain ⟨found, first⟩ := least_spec meet
    refine Fin.findSome?_eq_some_iff.2 ⟨least _, ?_, fun j lt => by simpa using first j lt⟩
    rw [find?_eq_least, ite_eq_left found]
    rfl
  · simpa [firstMatch, Meet] using meet

omit [NeZero N] in
/-- If different indices have different values, then comparing the values amounts to comparing the indices. -/
theorem firstMatch_comp {F : V → W} (distinct : Injective F) :
    firstMatch (fun j => F (mine j)) (fun π => F (list π)) = firstMatch mine list := by
  classical
  simp only [firstMatch, distinct.eq_iff]

end

/-! ## Costs -/

variable {m : Model} {N : ℕ → ℕ} {X V : ℕ → Type} {a b c : ℝ} [∀ n, NeZero (N n)] [∀ n, Written (X n)] [∀ n, Written (V n)]

@[locality] protected theorem Local.theOnly [Sized X a] [Param N c] {p : ∀ n, X n → Fin (N n) → Prop} (le : c ≤ b)
    (h : Local (b - c) fun n (z : X n × Fin (N n)) => p n z.1 z.2) : Local b fun n x => theOnly (p n x) := by
  locality

/-- The lists are so short that all pairs of entries can be compared. (The paper sorts them.) -/
protected theorem Computes.firstMatch [∀ n, Faithful (V n)] [Param N c] [Sized V 0] :
    Computes m (c + c) fun n (p : (Fin (N n) → V n) × (Fin (N n) → V n)) => firstMatch p.1 p.2 := by
  classical
  have found : Computes m (c + c) fun n (p : (Fin (N n) → V n) × (Fin (N n) → V n)) j => ∃ π, p.2 π = p.1 j := .of_local
  have mine := found.step fun _ _ found => (∃ j, found j, least found)
  exact (mine.step fun _ p j => if j.1 then some (j.2, least fun π => p.2 π = p.1 j.2) else none).congr
    fun _ p => firstMatch_eq p.1 p.2

end TriangleKeys
