import FregeModP.Matchings.Good
import FregeModP.Matchings.Order
import FregeModP.Matchings.Rewriting
/-!
# A chain with too few unmatched columns

The two combinatorial facts in Lemma 8.3. The rows of such a chain cannot all be sent into the unmatched columns before
its end, and every other way to send them into its own and later columns is lighter.
-/
noncomputable section
namespace FregeModP.Rewriting
open Finset
variable {m n : ℕ} {row col : Cell m n → ℕ} {μ σ K : Finset (Cell m n)} {e x last : Cell m n}

/-- The two coordinates of a cell, in either order. This is how we say "by symmetry". -/
inductive Axes : (row col : Cell m n → ℕ) → Prop
  | straight : Axes (·.1) (·.2)
  | transposed : Axes (·.2) (·.1)

namespace Axes
variable (axes : Axes row col)
include axes

theorem eq_of_matching (hσ : IsMatching σ) (he : e ∈ σ) (hx : x ∈ σ) (share : row e = row x ∨ col e = col x) :
    e = x := by
  have := hσ e he x hx
  cases axes <;> grind

theorem exists_vertex : ∃ v : Cell m n → Vertex m n, ∀ e x, x ∈ cellsAt (v e) ↔ row x = row e := by
  cases axes
  · exact ⟨fun e => .inl e.1, fun e x => by simp [Fin.ext_iff]⟩
  · exact ⟨fun e => .inr e.2, fun e x => by simp [Fin.ext_iff]⟩

theorem le_of_chain (chain : IsCellChain K) (he : e ∈ K) (hx : x ∈ K) (le : row e ≤ row x) : col e ≤ col x := by
  obtain rfl | ne := eq_or_ne e x
  · exact le_rfl
  · rcases chain he hx ne with ⟨_, _⟩ | ⟨_, _⟩ <;> cases axes <;> beta_reduce at le ⊢ <;> omega

theorem not_readBefore (le : row e ≤ row x ∧ col e ≤ col x) : ¬ReadBefore x e := by
  cases axes <;> grind [ReadBefore]

end Axes

/-- The other cells in the rows of the chain `K` that lie in its columns or beyond its `last` cell. These columns are
the paper's set T. -/
def alternatives (row col : Cell m n → ℕ) (K : Finset (Cell m n)) (last : Cell m n) : Finset (Cell m n) :=
  {x | x ∉ K ∧ (∃ e ∈ K, row e = row x) ∧ ((∃ e ∈ K, col e = col x) ∨ col last ≤ col x)}

theorem mem_alternatives : x ∈ alternatives row col K last ↔
    x ∉ K ∧ (∃ e ∈ K, row e = row x) ∧ ((∃ e ∈ K, col e = col x) ∨ col last ≤ col x) := by
  simp only [alternatives, mem_filter, mem_univ, true_and]

/-- A matching that avoids the alternatives would send the rows of `K` into the set `U` of earlier unmatched columns,
which is too small. -/
theorem blocked (axes : Axes row col) (hμ : IsMatching μ) (sub : K ⊆ μ) {v : Cell m n → Vertex m n}
    (hv : ∀ e x, x ∈ cellsAt (v e) ↔ row x = row e) {U : Finset ℕ}
    (hU : ∀ x, col x < col last → (∀ y ∈ μ, col y ≠ col x) → col x ∈ U) (few : #U < #K) :
    Blocked μ K (alternatives row col K last) v := by
  intro ν hν contains moved
  have sent (e : K) : ∃ x ∈ ν, row x = row e ∧ col x ∈ U := by
    obtain ⟨x, hx, hxν⟩ := moved e e.2
    simp only [mem_sdiff, hv, mem_insert, not_or] at hx
    obtain ⟨sameRow, ne, avoids⟩ := hx
    have new : x ∉ μ := fun hxμ => ne (axes.eq_of_matching hμ hxμ (sub e.2) (.inl sameRow))
    have outside : ¬((∃ y ∈ K, col y = col x) ∨ col last ≤ col x) := fun h =>
      avoids (mem_alternatives.2 ⟨fun h => new (sub h), ⟨e, e.2, sameRow.symm⟩, h⟩)
    refine ⟨x, hxν, sameRow, hU x (not_le.1 (not_or.1 outside).2) fun y hy sameColumn => ?_⟩
    have hyν : y ∈ ν := contains (mem_sdiff.2 ⟨hy, fun h => outside (.inl ⟨y, h, sameColumn⟩)⟩)
    exact new (axes.eq_of_matching hν hyν hxν (.inr sameColumn) ▸ hy)
  choose x mem sameRow inU using sent
  refine few.not_ge (card_le_card_of_injective (f := fun e => ⟨col (x e), inU e⟩) fun e e' same => ?_)
  have eq := axes.eq_of_matching hν (mem e) (mem e') (.inr (congrArg Subtype.val same))
  exact Subtype.ext (axes.eq_of_matching hμ (sub e.2) (sub e'.2) (.inl (by rw [← sameRow, eq, sameRow])))

/-- Dropping cells of a chain, or replacing them by alternatives, makes a matching lighter. -/
theorem lighter (axes : Axes row col) (sub : K ⊆ μ) (chain : IsCellChain K) (ends : ∀ e ∈ K, col e ≤ col last)
    (hσ : IsMatching σ) (contains : μ \ K ⊆ σ) (within : σ ⊆ μ ∪ alternatives row col K last) (misses : ¬K ⊆ σ) :
    Lighter σ μ := by
  -- Take the first cell of the chain that is missing. Every change lies below it and to its right.
  obtain ⟨e, he, first⟩ := exists_min_image (K \ σ) row (sdiff_nonempty.2 misses)
  obtain ⟨heK, heσ⟩ := mem_sdiff.1 he
  have missing (y) (hy : y ∈ K) (hyσ : y ∉ σ) : row e ≤ row y ∧ col e ≤ col y :=
    have le := first y (mem_sdiff.2 ⟨hy, hyσ⟩)
    ⟨le, axes.le_of_chain chain heK hy le⟩
  have new (x) (hx : x ∈ σ) (hxμ : x ∉ μ) : row e ≤ row x ∧ col e ≤ col x := by
    have displaced (y) (hy : y ∈ K) (share : row y = row x ∨ col y = col x) :=
      missing y hy fun hyσ => hxμ (axes.eq_of_matching hσ hyσ hx share ▸ sub hy)
    obtain ⟨-, ⟨y, hy, sameRow⟩, column⟩ := mem_alternatives.1 ((mem_union.1 (within hx)).resolve_left hxμ)
    refine ⟨sameRow ▸ (displaced y hy (.inl sameRow)).1, ?_⟩
    rcases column with ⟨z, hz, sameColumn⟩ | beyond
    exacts [sameColumn ▸ (displaced z hz (.inr sameColumn)).2, (ends e heK).trans beyond]
  refine ⟨e, sub heK, heσ, fun x before => ⟨fun hx => ?_, fun hx => ?_⟩⟩ <;> by_contra changed
  · exact axes.not_readBefore (new x hx changed) before
  · have hxK : x ∈ K := not_not.1 fun h => changed (contains (mem_sdiff.2 ⟨hx, h⟩))
    exact axes.not_readBefore (missing x hxK changed) before

end FregeModP.Rewriting
