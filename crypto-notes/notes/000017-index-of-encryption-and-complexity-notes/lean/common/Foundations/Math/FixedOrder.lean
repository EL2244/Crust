import Mathlib

/-! A linear order on each type, agreeing with the standard one on `Fin n`, and the sorted list of a finite set. -/

noncomputable section

namespace Pke

open Classical in
/-- A linear order on an arbitrary type, which on `Fin n` is the standard order. -/
@[reducible] noncomputable def fixedOrder (H : Type) : LinearOrder H :=
  if h : H = Fin (Nat.card H) then .lift' (cast h) (cast_bijective h).injective else linearOrderOfSTO WellOrderingRel

theorem fixedOrder_lt_fin {n : ℕ} {a b : Fin n} : (fixedOrder (Fin n)).lt a b ↔ a < b := by
  have h : Fin n = Fin (Nat.card (Fin n)) := by rw [Nat.card_fin]
  have val {m} (e : n = m) (h : Fin n = Fin m) (x : Fin n) : (cast h x).val = x := by
    subst e
    rfl
  rw [fixedOrder, dite_eq_left h]
  change (cast h a).val < (cast h b).val ↔ _
  rw [val (Nat.card_fin n).symm, val (Nat.card_fin n).symm, Fin.lt_def]

variable {V : Type} {U : Finset V}

/-- The elements of a finite set, listed in the fixed order. -/
noncomputable def listing (U : Finset V) : List V := letI := fixedOrder V; U.sort (· ≤ ·)

@[simp] theorem mem_listing {v : V} : v ∈ listing U ↔ v ∈ U := by simp [listing]
@[simp] theorem length_listing : (listing U).length = U.card := by simp [listing]
@[simp] theorem toFinset_listing [DecidableEq V] : (listing U).toFinset = U := by ext; simp

theorem listing_fin {n : ℕ} (U : Finset (Fin n)) : listing U = (List.finRange n).filter (· ∈ U) :=
  have sorted : (listing U).Pairwise (· < ·) :=
    (@List.SortedLT.pairwise _ _ (fixedOrder _).toPreorder (@Finset.sortedLT_sort _ (fixedOrder _) U)).imp
      fixedOrder_lt_fin.1
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h h'.not_gt) sorted ((List.pairwise_lt_finRange _).filter _)
    ((List.perm_ext_iff_of_nodup (sorted.imp ne_of_lt) ((List.nodup_finRange _).filter _)).2 (by simp))

end Pke
