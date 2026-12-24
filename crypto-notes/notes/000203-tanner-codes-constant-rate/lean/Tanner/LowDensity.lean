import Tanner.Hypergraph
import Shared.Algebra.Codes.Dual

/-!
# Tanner codes are low-density parity-check codes

Their parity checks are those of the local codes, each placed around its vertex.
-/

namespace Tanner
open Fintype LinearCode Matrix

variable {F Ω : Type} [Field F] [Fintype Ω] {w : ℕ}

/-- A set that is covered by the values of a function is no larger than its domain. -/
private theorem ncard_le_card_of_subset_range {α β : Type} [Fintype α] [Finite β] {S : Set β} (f : α → β)
    (h : S ⊆ Set.range f) : S.ncard ≤ card α :=
  (Set.ncard_le_ncard h).trans ((Finite.card_range_le f).trans_eq Nat.card_eq_fintype_card)

/-- The parity checks may be indexed by any finite set. -/
theorem IsLowDensity.of_parityCheck {J : Type} [Fintype J] (A : Matrix J Ω F) (rows : ∀ j, {ω | A j ω ≠ 0}.ncard ≤ w)
    (columns : ∀ ω, {j | A j ω ≠ 0}.ncard ≤ w) : IsLowDensity (ofParityCheck A) w := by
  let e := (equivFin J).symm
  refine ⟨card J, A.submatrix e id, Submodule.ext fun f => ?_, fun j => rows (e j), fun ω => le_trans ?_ (columns ω)⟩
  · simp only [mem_ofParityCheck, funext_iff]
    exact e.surjective.forall
  · exact Set.ncard_le_ncard_of_injOn e (fun _ h => h) e.injective.injOn

/-- Every code has a square parity-check matrix. -/
theorem exists_square_parityCheck (C : LinearCode F Ω) : ∃ B : Matrix Ω Ω F, ∀ f, f ∈ C ↔ ∀ j, B j ⬝ᵥ f = 0 := by
  obtain ⟨B, hB, -⟩ := exists_parityCheck C (Nat.add_sub_cancel' (dim_le_card C))
  obtain ⟨e, he⟩ : ∃ e : Fin (card Ω - C.dim) → Ω, e.Injective :=
    ⟨_, (equivFin Ω).symm.injective.comp (Fin.castLE_injective (Nat.sub_le _ _))⟩
  refine ⟨Function.extend e (fun j ω => B j ω) (0 : Ω → Ω → F), fun f => ?_⟩
  refine (SetLike.ext_iff.1 hB f).symm.trans ⟨fun h j => ?_, fun h => funext fun j => ?_⟩
  · by_cases used : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := used
      rw [he.extend_apply]
      exact congrFun (mem_ofParityCheck.1 h) i
    · rw [Function.extend_apply' _ _ _ used]
      exact zero_dotProduct f
  · exact (congrArg (· ⬝ᵥ f) (he.extend_apply (fun j ω => B j ω) 0 j)).symm.trans (h (e j))

/-- Let the vertices be named by a part in `ι` and an edge, and let every step be injective. Then a check involves at
most `|T|` symbols, and a symbol lies in at most `|ι| |T|²` checks. -/
theorem isLowDensity_tannerCode {ι T : Type} [Fintype ι] [Fintype T] (around : ι × Ω → T → Ω)
    (C : ι × Ω → LinearCode F T) (injective : ∀ i t, Function.Injective fun ω => around (i, ω) t) :
    IsLowDensity (tannerCode around C) (max (card T) (card ι * card T ^ 2)) := by
  classical
  choose B hB using fun v => exists_square_parityCheck (C v)
  let A : Matrix ((ι × Ω) × T) Ω F := .of fun j ω => ∑ t, if around j.1 t = ω then B j.1 j.2 t else 0
  have incident {j ω} (ne : A j ω ≠ 0) : ∃ t, around j.1 t = ω :=
    by_contra fun no => ne (Finset.sum_eq_zero fun t _ => ite_eq_right fun h => no ⟨t, h⟩)
  have syndrome (f : Ω → F) (j) : (A *ᵥ f) j = B j.1 j.2 ⬝ᵥ fun t => f (around j.1 t) := by
    simp only [A, mulVec, dotProduct, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  have code : tannerCode around C = ofParityCheck A := Submodule.ext fun f => by
    simp only [mem_tannerCode, hB, mem_ofParityCheck, funext_iff, syndrome, Prod.forall, Pi.zero_apply]
  refine code ▸ .of_parityCheck A (fun j => le_max_of_le_left ?_) fun ω => le_max_of_le_right ?_
  · exact ncard_le_card_of_subset_range (around j.1) fun _ => incident
  · have : Nonempty Ω := ⟨ω⟩
    let check (x : ι × T × T) := ((x.1, Function.invFun (fun ω' => around (x.1, ω') x.2.1) ω), x.2.2)
    refine (ncard_le_card_of_subset_range check fun ⟨⟨i, ω'⟩, k⟩ ne => ?_).trans (by simp [sq])
    obtain ⟨t, ht⟩ := incident ne
    exact ⟨(i, t, k), congrArg (fun x => ((i, x), k))
      ((congrArg _ ht.symm).trans (Function.leftInverse_invFun (injective i t) ω'))⟩

end Tanner
