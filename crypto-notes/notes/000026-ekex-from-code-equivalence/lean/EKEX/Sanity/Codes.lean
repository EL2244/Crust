import EKEX.Statements.Sanity
import EKEX.Run.Moves
import EKEX.Geometry.RandomCodes

/-! # Codes and commitments are what they should be -/

namespace EKEX
open Run

theorem echelonIsCanonical : EchelonIsCanonical := fun _ _ C _ =>
  ⟨fun h => h.2 ▸ h.1.echelon_eq.symm, fun h => h ▸ echelon_spec C⟩

/-- `IsEchelon E` says that each nonzero row leads on the diagonal, and that these rows are in reduced row echelon form. -/
theorem isEchelon_iff {p : ℕ} [Modulus p] {I : Type} [Coordinates I] (E : Matrix I I (ZMod p)) :
    letI := LinearOrder.lift' position (Coordinates.position_injective (I := I))
    IsEchelon E ↔ (∀ i, E i ≠ 0 → E.IsLeadingEntry i i) ∧ (E.submatrix ((↑) : {i // E i ≠ 0} → I) id).IsReducedRowEchelon := by
  let := LinearOrder.lift' position (Coordinates.position_injective (I := I))
  refine ⟨fun h => ?_, fun ⟨lead, h⟩ i => or_iff_not_imp_left.2 fun hi => ?_⟩
  · have row (i : {i // E i ≠ 0}) := (h i).resolve_left i.2
    have lead (i : {i // E i ≠ 0}) : E.IsLeadingEntry i i := ⟨(row i).2.1, (row i).1.trans_ne one_ne_zero⟩
    refine ⟨fun i hi => lead ⟨i, hi⟩, fun a b less j zero => ?_, fun i c hc => ?_, fun a b c less hc => ?_⟩
    · exact (lead b).1 j ((not_lt.1 fun lt => (lead a).2 (zero a lt)).trans_lt less)
    · obtain rfl := (lead i).unique hc
      exact (row i).1
    · obtain rfl := (lead b).unique hc
      exact (row b).2.2 a (Subtype.coe_lt_coe.2 less).ne
  · refine ⟨h.eq_one (i := ⟨i, hi⟩) (lead i hi), (lead i hi).1, fun k other => ?_⟩
    by_cases zero : E k = 0
    · exact congrFun zero i
    · exact h.eq_zero_of_ne_of_isLeadingEntry (show (⟨k, zero⟩ : {i // E i ≠ 0}) ≠ ⟨i, hi⟩ by simpa) (lead i hi)

theorem instancesExist : InstancesExist := fun N k P mem _ =>
  have all : ∀ t ∈ triples, 2 * t.2.1 ≤ t.1 := by decide +kernel
  (Geometry.mem_support_randomCode ((all (N, k, P) mem).trans (Fintype.card_fin N).ge)).1

theorem movesActOnOpenings : MovesActOnOpenings := fun I J _ _ z t => by
  refine ⟨fun C L => Set.ext fun y => ?_, fun C => Set.ext fun y => ?_⟩
  · rw [map_commit L fun _ => by simp, mem_coset, push, LinearCode.dual_dual, Submodule.mem_map, ← (Equiv.subRight z).exists_congr_right]
    refine exists_congr fun x => and_congr mem_coset.symm ?_
    rw [Equiv.subRight_apply, map_sub, ← add_sub_add_right_eq_sub _ _ t, sub_left_inj]
  · rw [delete_commit, Set.mem_ofPred_eq, mem_coset, mem_coset, mem_dual_restrict]
    exact iff_of_eq (congrArg (· ∈ C.dual) (by ext (_ | _) <;> simp))

end EKEX
