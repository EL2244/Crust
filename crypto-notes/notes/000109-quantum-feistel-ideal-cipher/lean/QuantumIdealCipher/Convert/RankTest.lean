import QuantumIdealCipher.Chains.Rank
import QuantumIdealCipher.Convert.Views

/-! # Testing the rank of a table

The equality tests on triples of cells determine which sets of cells generate the table, and so its rank. The analysis
of the universal simulator uses this test. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Closure Sim
variable {net : Network} {s n : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}

/-- According to the tags and the outcomes of the tests, at most `n` occupied cells generate all of them. -/
def RankTest (tag : Fin s → Option net.roundShape.Tag) (linked : Fin s × Fin s × Fin s → Bool) (n : ℕ) : Prop :=
  ∃ Q : Fin s → Bool, {k | Q k}.ncard ≤ n ∧ (∀ k, Q k → (tag k).isSome) ∧
    ∀ k, (tag k).isSome → (grow (places tag linked))^[s] Q k

variable {cell : Fin s → Option (net.Round V)} {place : Places net s} {cycle : Fin s → Option (Cycle F)}

omit [Module F2 V] in
/-- A set of entries takes up as many cells as it has members. -/
theorem ncard_cells (lists : ListsCycles cell place cycle) {Q : Fin s → Bool} {A : Set (net.Round V)}
    (sub : A ⊆ contents cell) (flags : ∀ k, Q k ↔ ∃ w ∈ A, cell k = some w) : {k | Q k}.ncard = A.ncard := by
  have injective : Set.InjOn cell {k | Q k} := by
    intro k flagged k' _ same
    obtain ⟨w, -, holds⟩ := (flags k).1 flagged
    exact lists.cell_once k k' w holds (same ▸ holds)
  rw [← Set.ncard_image_of_injective A (Option.some_injective _), ← injective.ncard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨k, flagged, rfl⟩
    obtain ⟨w, mem, holds⟩ := (flags k).1 flagged
    exact ⟨w, mem, holds.symm⟩
  · rintro _ ⟨w, mem, rfl⟩
    obtain ⟨k, holds⟩ := sub mem
    exact ⟨k, (flags k).2 ⟨w, mem, holds⟩, holds⟩

omit [Module F2 V] in
/-- The rank of a table, in terms of its cells. -/
theorem rankAtMost_iff_cells (lists : ListsCycles cell place cycle) (finite : (contents cell).Finite)
    (saturated : Saturated F (contents cell)) : RankAtMost F (contents cell) n ↔
      ∃ Q : Fin s → Bool, {k | Q k}.ncard ≤ n ∧ (∀ k, Q k → (cell k).isSome) ∧
        ∀ k, (cell k).isSome → (grow place)^[s] Q k := by
  classical
  simp only [Option.isSome_iff_exists]
  constructor
  · rintro ⟨A, -, size, generates⟩
    have sub : A ⊆ contents cell := generates ▸ subset_generated
    have flags (k) : decide (∃ w ∈ A, cell k = some w) ↔ ∃ w ∈ A, cell k = some w := decide_eq_true_iff
    refine ⟨_, (ncard_cells lists sub flags).trans_le size, fun k flagged => ?_, fun k ⟨w, holds⟩ => ?_⟩
    · exact ((flags k).1 flagged).imp fun _ => And.right
    · exact (lists.iterate_grow sub saturated flags k).2 ⟨w, generates.ge ⟨k, holds⟩, holds⟩
  · rintro ⟨Q, size, occupied, generates⟩
    let A := {w | ∃ k, Q k ∧ cell k = some w}
    have sub : A ⊆ contents cell := fun _ ⟨k, _, holds⟩ => ⟨k, holds⟩
    have flags (k) : Q k ↔ ∃ w ∈ A, cell k = some w :=
      ⟨fun flagged => (occupied k flagged).imp fun w holds => ⟨⟨k, flagged, holds⟩, holds⟩,
        fun ⟨w, ⟨k', flagged, holds'⟩, holds⟩ => lists.cell_once _ _ _ holds' holds ▸ flagged⟩
    refine ⟨A, finite.subset sub, ncard_cells lists sub flags ▸ size,
      Set.Subset.antisymm (generated_subset sub saturated) fun w ⟨k, holds⟩ => ?_⟩
    obtain ⟨w', mem, holds'⟩ := (lists.iterate_grow sub saturated flags k).1 (generates k ⟨w, holds⟩)
    exact Option.some.inj (holds'.symm.trans holds) ▸ mem

theorem rankTest_iff {T : Table net.roundShape s V} {R : Set (net.Round V)} {linked : Fin s × Fin s × Fin s → Bool}
    (holds : T.Holds R) (sound : R ⊆ F.entries) (saturated : Saturated F R) (few : (cycles F R).ncard ≤ s)
    (tests : ∀ a b c, linked (a, b, c) ↔ link (fun p => T.2 (a, p)) (fun p => T.2 (b, p)) (fun p => T.2 (c, p)) = 0) :
    RankTest T.1.1 linked n ↔ RankAtMost F R n := by
  have finite : R.Finite := holds.elim fun l ⟨_, _, same⟩ => same ▸ l.finite_toSet
  simp only [Table.word_eq holds] at tests
  have once := Table.cell_once holds
  obtain rfl := Table.contents_cell holds
  obtain ⟨cycle, lists⟩ := exists_listsCycles (F := F) sound once tests (cycles_finite finite) few
  rw [rankAtMost_iff_cells lists finite saturated, ← Table.tag_cell T]
  simp only [RankTest, Option.isSome_map]

end QuantumIdealCipher.Convert
