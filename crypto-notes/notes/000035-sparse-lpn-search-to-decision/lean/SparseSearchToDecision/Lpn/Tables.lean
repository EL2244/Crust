import Shared.Complexity.Definitions.Encoding
import SparseSearchToDecision.Background.Probability
import SparseSearchToDecision.Background.Subsets

/-!
# Data that the algorithm handles

The advice consists of small tables, which the algorithm can enumerate. The samples are cut into blocks three times:
into halves, a half into batches, and a batch into lists.
-/

noncomputable section
namespace SparseSearchToDecision.Lpn
open Complexity Finset Function

variable {α β : Type} {d r M N : ℕ}

/-- The first member of a set in the order of the codes, or `otherwise` if the set is empty. -/
def firstOf [Coded β] (s : Finset β) (otherwise : β) : β := (sorted s).head?.getD otherwise

theorem firstOf_mem [Coded β] {s : Finset β} (nonempty : s.Nonempty) (otherwise : β) : firstOf s otherwise ∈ s := by
  obtain ⟨y, mem⟩ := nonempty
  obtain ⟨head, tail, starts⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (mem_sorted.2 mem))
  rw [← mem_sorted, firstOf, starts]
  exact List.mem_cons_self

/-! ## Small tables -/

/-- A partial function with at most `d` values, as the set of its pairs. -/
abbrev Table (α β : Type) (d : ℕ) : Type := {pairs : Finset (α × β) // #pairs ≤ d}

namespace Table

/-- The arguments for which the table has a value. -/
def domain [DecidableEq α] (t : Table α β d) : Finset α := t.1.image fun p => p.1

/-- The value at `i`, or `otherwise` if there is none. -/
def get [DecidableEq α] [Coded α] [Coded β] (t : Table α β d) (otherwise : β) (i : α) : β :=
  (firstOf {p ∈ t.1 | p.1 = i} (i, otherwise)).2

/-- The values of a function on a small set form a table. -/
theorem exists_agree [DecidableEq α] [Coded α] [Coded β] (f : α → β) {S : Finset α} (small : #S ≤ d) (otherwise : β) :
    ∃ t : Table α β d, t.domain = S ∧ ∀ i ∈ S, t.get otherwise i = f i := by
  classical
  refine ⟨⟨S.image fun i => (i, f i), card_image_le.trans small⟩, by ext; simp [domain], fun i mem => ?_⟩
  have single : {p ∈ S.image fun i => (i, f i) | p.1 = i} = {(i, f i)} := by
    rw [filter_image, filter_eq', ite_eq_left mem, image_singleton]
  rw [get, single, mem_singleton.1 (firstOf_mem (singleton_nonempty _) _)]

theorem card_le (α β : Type) [Fintype α] [Fintype β] (d : ℕ) :
    Fintype.card (Table α β d) ≤ (Fintype.card (α × β) + 1) ^ d := by
  classical
  rw [Fintype.card_subtype]
  exact card_small_sets_le d

end Table

/-! ## Blocks of samples -/

/-- The first `r` blocks of `M` members of a sequence. -/
def blocks (fits : r * M ≤ N) (Z : Fin N → α) (block : Fin r) (i : Fin M) : α :=
  Z (Fin.castLE fits (finProdFinEquiv (block, i)))

/-- Blocks of independent samples are independent. -/
theorem iid_map_blocks (μ : Law α) (fits : r * M ≤ N) :
    (μ.iid (Fin N)).map (blocks fits) = (μ.iid (Fin M)).iid (Fin r) :=
  iid_map_array μ ((Fin.castLE_injective fits).comp finProdFinEquiv.injective)

/-- The two halves of a sequence of independent samples are independent. -/
theorem iid_map_halves (μ : Law α) (fits : 2 * M ≤ N) :
    ((μ.iid (Fin N)).map fun Z => (blocks fits Z 0, blocks fits Z 1)) = (μ.iid (Fin M)).prod (μ.iid (Fin M)) := by
  refine (congrArg (·.map fun halves => (halves 0, halves 1)) (iid_map_blocks μ fits)).trans ?_
  generalize μ.iid (Fin M) = ν
  simp only [Law.iid]
  rw [Law.pi_finCons, Law.bind_map]
  exact ν.bind_congr fun first => congrArg (·.map (Prod.mk first)) (Law.pi_map_apply (fun _ : Fin 1 => ν) 0)

end SparseSearchToDecision.Lpn
