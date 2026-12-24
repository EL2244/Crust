import LinearLength.Background.Codes

/-!
# The matroid union theorem, for codes

Several codes compete for the same positions, and the code `L v` may use those in `A v`. The theorem says when they can
be given disjoint information sets of a large total size. The proof is Rado's: as long as two codes may use the same
position, one of them can give it up.
-/

noncomputable section

namespace LinearLength
open Finset Function LinearCode
open Tanner (TakesAllValues)

variable {V E F : Type} [Fintype V] [Fintype E] [DecidableEq E] [Field F]
  {L : V → LinearCode F E} {A : V → Finset E} {k : ℕ}

/-- The dimension of a restriction is submodular. -/
theorem dim_restricted_submodular (T : LinearCode F E) {X Y U I : Finset E} (union : U ⊆ X ∪ Y) (inter : I ⊆ X ∩ Y) :
    (restricted T U).dim + (restricted T I).dim ≤ (restricted T X).dim + (restricted T Y).dim := by
  have on_both : T.vanishingOn X ⊓ T.vanishingOn Y ≤ T.vanishingOn U := fun β ⟨onX, onY⟩ =>
    ⟨onX.1, fun e he => (mem_union.1 (union he)).elim (onX.2 e) (onY.2 e)⟩
  have on_either : T.vanishingOn X ⊔ T.vanishingOn Y ≤ T.vanishingOn I :=
    sup_le (fun β onX => ⟨onX.1, fun e he => onX.2 e (mem_inter.1 (inter he)).1⟩)
      fun β onY => ⟨onY.1, fun e he => onY.2 e (mem_inter.1 (inter he)).2⟩
  have nullity := dim_restricted_add_dim_vanishingOn T
  linarith [Submodule.finrank_sup_add_finrank_inf_eq (T.vanishingOn X) (T.vanishingOn Y),
    Submodule.finrank_mono on_both, Submodule.finrank_mono on_either, nullity X, nullity Y, nullity U, nullity I]

/-- Deleting any set `D` of positions leaves the codes a total dimension of at least `k - |D|`. -/
def RadoCondition (L : V → LinearCode F E) (A : V → Finset E) (k : ℕ) : Prop :=
  ∀ D : Finset E, k ≤ #D + ∑ v, (restricted (L v) (A v \ D)).dim

/-- Of any two codes, one can give up the position `e`. -/
theorem RadoCondition.give_up [DecidableEq V] (rado : RadoCondition L A k) {u w : V} (distinct : u ≠ w) (e : E) :
    ∃ v, (v = u ∨ v = w) ∧ RadoCondition L (update A v ((A v).erase e)) k := by
  -- Otherwise each has a set `D` that objects, and this set does not contain `e`.
  by_contra! neither
  have objection (t : V) (ht : t = u ∨ t = w) :
      ∃ D : Finset E, e ∉ D ∧ #D + ∑ v, (restricted (L v) (update A t ((A t).erase e) v \ D)).dim < k := by
    obtain ⟨D, fails⟩ := not_forall.1 (neither t ht)
    refine ⟨D, fun deleted => fails ((rado D).trans_eq (congrArg _ (sum_congr rfl fun v _ => ?_))), not_le.1 fails⟩
    rw [show update A t ((A t).erase e) v \ D = A v \ D by grind]
  obtain ⟨D, notMem, fails⟩ := objection u (.inl rfl)
  obtain ⟨D', notMem', fails'⟩ := objection w (.inr rfl)
  -- By submodularity, the condition would fail for their intersection, or for their union together with `e`.
  have submodular := sum_le_sum fun v (_ : v ∈ univ) => dim_restricted_submodular (L v)
    (X := update A u ((A u).erase e) v \ D) (Y := update A w ((A w).erase e) v \ D')
    (U := A v \ (D ∩ D')) (I := A v \ insert e (D ∪ D')) (by grind) (by grind)
  rw [sum_add_distrib, sum_add_distrib] at submodular
  linarith [rado (D ∩ D'), rado (insert e (D ∪ D')), card_insert_le e (D ∪ D'), card_union_add_card_inter D D']

/-- So the sets can be shrunk until they are disjoint. -/
theorem RadoCondition.exists_disjoint (rado : RadoCondition L A k) :
    ∃ B ≤ A, Pairwise (Disjoint on B) ∧ RadoCondition L B k := by
  classical
  induction A using WellFoundedLT.induction with | _ A shrink
  by_cases disjoint : Pairwise (Disjoint on A)
  · exact ⟨A, le_rfl, disjoint, rado⟩
  obtain ⟨u, w, distinct, e, in_u, in_w⟩ : ∃ u w, u ≠ w ∧ ∃ e, e ∈ A u ∧ e ∈ A w := by
    simpa [Pairwise, onFun, not_disjoint_iff] using disjoint
  obtain ⟨v, which, still⟩ := rado.give_up distinct e
  have smaller : update A v ((A v).erase e) < A :=
    update_lt_self_iff.2 (erase_ssubset (by obtain rfl | rfl := which <;> assumption))
  obtain ⟨B, subset, good⟩ := shrink _ smaller still
  exact ⟨B, subset.trans smaller.le, good⟩

/-- **The matroid union theorem.** There are disjoint sets `I v ⊆ A v`, of total size at least `k`, such that the words
of `L v` take all possible values on `I v`. -/
theorem matroid_union (rado : RadoCondition L A k) :
    ∃ I ≤ A, Pairwise (Disjoint on I) ∧ k ≤ ∑ v, #(I v) ∧ ∀ v, TakesAllValues (L v) (I v) := by
  obtain ⟨B, allowed, disjoint, rado⟩ := rado.exists_disjoint
  choose I subset size all _ using fun v => exists_information_set (L v) (B v \ ∅)
  simp only [sdiff_empty] at subset
  exact ⟨I, fun v => (subset v).trans (allowed v), fun u w ne => (disjoint ne).mono (subset u) (subset w),
    by simpa only [size, card_empty, zero_add] using rado ∅, all⟩

end LinearLength
