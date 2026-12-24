import OneWayActions.Votes.Histories
import OneWayActions.Background.Queries

/-!
# An algorithm meets only finitely much of the table

There are infinitely many programs, and hence infinitely many thresholds. This file has the bookkeeping that lets every
experiment take place in a finite probability space.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical

variable {H : Hashing} {α : Type}

/-- The entries on which the answer to a query can depend. -/
def Query.entries (q : H.Query) : Finset H.Query := insert q ((H.upTo q.size).image .encode)

theorem oracle_congr {F F' : Table H.Query} (valid : F.Valid) (valid' : F'.Valid) {q : H.Query}
    (same : ∀ i ∈ q.entries, F' i = F i) : oracle F' q = oracle F q := by
  have own := same q (Finset.mem_insert_self _ _)
  have short (z) (le : H.length z ≤ q.size) : F' (.encode z) = F (.encode z) :=
    same _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (H.mem_upTo.2 le)))
  cases q with
  | encode z => exact congrArg (Answer.mk · ∅) own
  | vote w =>
    refine oracle_vote_congr own (fun y input z => ?_) fun z wins => short z (wins.1 z rfl)
    constructor <;> rintro rfl
    · exact (short z ((valid' (.encode z)).ge.trans (w.length_le_size input))).symm
    · exact short z ((valid (.encode z)).ge.trans (w.length_le_size input))

/-- At each valid table, finitely many entries determine the value of `f`. -/
def DependsFinitely (f : Table H.Query → α) : Prop :=
  ∀ F : Table H.Query, F.Valid → ∃ K : Finset H.Query, ∀ F' : Table H.Query, F'.Valid → (∀ i ∈ K, F' i = F i) → f F' = f F

theorem dependsFinitely_run (M : H.Alg α) : DependsFinitely fun F => M.run (oracle F) := fun F valid =>
  ⟨(M.asked (oracle F)).toFinset.biUnion Query.entries, fun _ valid' same => QueryAlg.run_congr fun q asked =>
    oracle_congr valid valid' fun i mem => same i (Finset.mem_biUnion.2 ⟨q, List.mem_toFinset.2 asked, mem⟩)⟩

theorem DependsFinitely.ex (μ : Law α) {f : α → Table H.Query → ℝ} (h : ∀ a, DependsFinitely (f a)) :
    DependsFinitely fun F => μ.ex (f · F) := fun F valid => by
  choose K hK using fun a => h a F valid
  exact ⟨μ.support.biUnion K, fun F' valid' same => μ.ex_congr_support fun a ha =>
    hK a F' valid' fun i mem => same i (Finset.mem_biUnion.2 ⟨a, ha, mem⟩)⟩

/-- An *arena* is the finite set of entries that an experiment draws. It consists of queries of size at most `q`, and has all
the encodings of that size. -/
structure IsArena (V : Finset H.Query) (q : ℕ) : Prop where
  size_le : ∀ i ∈ V, i.size ≤ q
  encode_mem : ∀ z, H.length z ≤ q → .encode z ∈ V

/-- Whatever the table, the algorithm asks only queries in `V`. -/
def StaysIn (M : H.Alg α) (V : Finset H.Query) : Prop := ∀ F : Table H.Query, F.Valid → ∀ i ∈ M.asked (oracle F), i ∈ V

/-- Each query has finitely many possible answers, so only finitely many queries can be asked. -/
theorem exists_staysIn (M : H.Alg α) : ∃ V, StaysIn M V := by
  induction M with
  | ret a => exact ⟨∅, fun _ _ => by simp⟩
  | ask q k ih =>
    choose V stays using ih
    refine ⟨insert q ((redraw q.entries blank).support.biUnion fun F => V (oracle F q)), fun F valid i asked => ?_⟩
    rcases List.mem_cons.1 asked with rfl | later
    · exact Finset.mem_insert_self _ _
    have mem : (fun i => if i ∈ q.entries then F i else blank i) ∈ (redraw q.entries blank).support :=
      mem_support_redraw.2 ⟨fun i h => by simpa [h] using valid i, fun i h => ite_eq_right h⟩
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, mem, ?_⟩)
    rw [oracle_congr valid (valid_blank.redraw mem) fun i h => ite_eq_left h]
    exact stays _ F valid i later

/-- Finitely many algorithms have a common arena. -/
theorem exists_arena {ι : Type} [Finite ι] (M : ι → H.Alg α) {q : ℕ} (cost : ∀ i, (M i).CostsAtMost Query.size q) :
    ∃ V, IsArena V q ∧ ∀ i, StaysIn (M i) V := by
  have := Fintype.ofFinite ι
  choose V stays using fun i => exists_staysIn (M i)
  refine ⟨(Finset.univ.biUnion V ∪ (H.upTo q).image .encode).filter (Query.size · ≤ q),
    ⟨fun i mem => (Finset.mem_filter.1 mem).2, fun z le => ?_⟩, fun j F valid i asked => ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (H.mem_upTo.2 le)), le⟩
  · have mem := Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, stays j F valid i asked⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ mem, cost_le_of_asked (cost j) asked⟩

end OneWayActions.Hashing
