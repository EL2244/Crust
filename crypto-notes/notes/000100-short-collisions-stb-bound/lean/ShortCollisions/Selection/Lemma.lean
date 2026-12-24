import ShortCollisions.Selection.Assembly
import ShortCollisions.Selection.Permutation

/-!
# The selection lemma

A selector cannot have a strong preference for many of the offline answers, because otherwise the oracle could be compressed. Bob
receives the table with some entries erased, and Alice receives those entries.

* `Evidence`, `Covering`, `Conversation`: Bob executes the selector, asking Alice at the holes. From a few short conversations he
  learns which vertices it would have noticed, and these include all that it prefers. This is the paper's covering lemma.
* `Gambling`: for a uniform oracle, he cannot profit by betting on the erased answers.
* `OneHole`, `Tilting`, `Compression`: if many answers are preferred, he does profit. This is the compression lemma.
* `Levels`, `Assembly`: heavy edges make the conversations longer, but are found sooner, and the two effects cancel.

The oracle enters only through `Table.Hides`, which `Table` proves for functions and `Permutation` for permutations.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {V : Type} [Fintype V] [Nonempty V] {S T : ℕ} {L : ℝ}

/-- **The selection lemma for a random function.** -/
theorem hardToSelect_function {X : Type} [Fintype X] (range : SelectionRange (card X) (card V) S T L) :
    (randomFunction X V).HardToSelect S T L :=
  (Selection.functionTable_hides T (one_pos.trans_le range.one_le)).hardToSelect range

/-- **The selection lemma for a random permutation** with enough labels. -/
theorem hardToSelect_permutation {G : Type} [Fintype G] [Nonempty G] (range : SelectionRange (2 * (card G * card V)) (card V) S T L)
    (labels : 2 ^ 10 * L * T ≤ card G) : (randomPermutation G V).HardToSelect S T L :=
  (Selection.permutationTable_hides range.one_le range.vertices labels).hardToSelect
    { range with queries := (Nat.cast_le.2 (by rw [card_prod]; omega)).trans range.queries }

end ShortCollisions
