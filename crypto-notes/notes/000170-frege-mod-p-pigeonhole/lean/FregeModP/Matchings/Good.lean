import FregeModP.Definitions.Ranks
/-! # Good matchings and their gap (Definition 8.2) -/
noncomputable section
namespace FregeModP
open Finset
variable {m n g : ℕ} {μ ν K : Finset (Cell m n)} {e e' : Cell m n}

/-- The cell `e` has a smaller row and a smaller column than `e'`. -/
abbrev Precedes (e e' : Cell m n) : Prop := e.1 < e'.1 ∧ e.2 < e'.2

/-- In a chain, the columns increase with the rows. -/
abbrev IsCellChain (K : Finset (Cell m n)) : Prop := IsChain Precedes (K : Set (Cell m n))

/-- The paper's ℓ(μ): the length of the longest chain in `μ`. -/
def longestChain (μ : Finset (Cell m n)) : ℕ := ((μ : Set (Cell m n)).chainHeight Precedes).toNat

/-- The length of the longest chain in `μ` that ends at the cell `e`. -/
def height (μ : Finset (Cell m n)) (e : Cell m n) : ℕ := longestChain {e' ∈ μ | Precedes e' e} + 1

def freeRows (μ : Finset (Cell m n)) : Finset (Fin m) := {i | ∀ e ∈ μ, e.1 ≠ i}

def freeColumns (μ : Finset (Cell m n)) : Finset (Fin n) := {j | ∀ e ∈ μ, e.2 ≠ j}

/-- A matching is good if each cell of height h has at least h unmatched rows and h unmatched columns before it. -/
structure Good (μ : Finset (Cell m n)) : Prop where
  matching : IsMatching μ
  rows : ∀ e ∈ μ, height μ e ≤ #{i ∈ freeRows μ | i < e.1}
  columns : ∀ e ∈ μ, height μ e ≤ #{j ∈ freeColumns μ | j < e.2}

/-- The number of columns that are left when the cells of each height have been given an unmatched column. -/
def gap (μ : Finset (Cell m n)) : ℕ := n - #μ - longestChain μ

open Classical in
/-- The good matchings with gap at least `g`. -/
def goodMatchings (m n g : ℕ) : Finset (Finset (Cell m n)) := {μ | Good μ ∧ g ≤ gap μ}

theorem mem_goodMatchings : μ ∈ goodMatchings m n g ↔ Good μ ∧ g ≤ gap μ := by simp [goodMatchings]

theorem mem_freeRows {i : Fin m} : i ∈ freeRows μ ↔ ∀ e ∈ μ, e.1 ≠ i := by
  simp only [freeRows, mem_filter, mem_univ, true_and]

theorem mem_freeColumns {j : Fin n} : j ∈ freeColumns μ ↔ ∀ e ∈ μ, e.2 ≠ j := by
  simp only [freeColumns, mem_filter, mem_univ, true_and]

theorem IsMatching.card_free (h : IsMatching μ) : #(freeRows μ) + #μ = m ∧ #(freeColumns μ) + #μ = n := by
  have count {k : ℕ} (f : Cell m n → Fin k) (injective : Set.InjOn f μ) {free : Finset (Fin k)}
      (mem : ∀ {i}, i ∈ free ↔ ∀ e ∈ μ, f e ≠ i) : #free + #μ = k := by
    obtain rfl : free = (μ.image f)ᶜ := by ext i; simp only [mem, mem_compl, mem_image, not_exists, not_and]
    rw [← card_image_of_injOn injective, card_compl_add_card, Fintype.card_fin]
  exact ⟨count Prod.fst (fun e he x hx same => Prod.ext same ((h e he x hx).1 same)) mem_freeRows,
    count Prod.snd (fun e he x hx same => Prod.ext ((h e he x hx).2 same) same) mem_freeColumns⟩

theorem coe_longestChain (μ : Finset (Cell m n)) : longestChain μ = (μ : Set (Cell m n)).chainHeight Precedes :=
  ENat.natCast_toNat (Set.chainHeight_ne_top_of_finite _ _ μ.finite_toSet)

theorem card_le_longestChain (sub : K ⊆ μ) (chain : IsCellChain K) : #K ≤ longestChain μ := by
  simpa [← coe_longestChain] using Set.encard_le_chainHeight_of_isChain _ _ (coe_subset.2 sub) chain

theorem exists_longestChain (μ : Finset (Cell m n)) : ∃ K ⊆ μ, IsCellChain K ∧ #K = longestChain μ := by
  obtain ⟨K, sub, eq, chain⟩ := Set.exists_isChain_of_le_chainHeight _ (coe_longestChain μ).le
  lift K to Finset (Cell m n) using K.toFinite
  exact ⟨K, sub, chain, by simpa using eq⟩

theorem longestChain_mono (sub : ν ⊆ μ) : longestChain ν ≤ longestChain μ := by
  simpa [← coe_longestChain] using Set.chainHeight_mono Precedes _ _ (coe_subset.2 sub)

/-- A chain as long as the height of a cell ends at that cell. -/
theorem exists_chain_ending_at (he : e ∈ μ) :
    ∃ K ⊆ μ, IsCellChain K ∧ #K = height μ e ∧ e ∈ K ∧ ∀ e' ∈ K, e' = e ∨ Precedes e' e := by
  obtain ⟨K, sub, chain, eq⟩ := exists_longestChain {e' ∈ μ | Precedes e' e}
  have before (e') (h : e' ∈ K) : e' ∈ μ ∧ Precedes e' e := mem_filter.1 (sub h)
  refine ⟨insert e K, insert_subset he fun e' h => (before e' h).1, ?_, ?_, mem_insert_self e K,
    fun e' h => (mem_insert.1 h).imp_right fun h => (before e' h).2⟩
  · rw [IsCellChain, coe_insert]
    exact chain.insert fun e' h _ => .inr (before e' h).2
  · rw [card_insert_of_notMem fun h => lt_irrefl _ (before e h).2.1, eq, height]

theorem height_le_longestChain (he : e ∈ μ) : height μ e ≤ longestChain μ := by
  obtain ⟨K, sub, chain, eq, -⟩ := exists_chain_ending_at he
  exact eq ▸ card_le_longestChain sub chain

/-- The height increases along a chain. So the cells of one height run like an antidiagonal. -/
theorem height_lt_height (he : e ∈ μ) (h : Precedes e e') : height μ e < height μ e' := by
  obtain ⟨K, sub, chain, eq, -, before⟩ := exists_chain_ending_at he
  refine eq ▸ Nat.lt_succ_of_le (card_le_longestChain (fun a ha => mem_filter.2 ⟨sub ha, ?_⟩) chain)
  rcases before a ha with rfl | ha
  exacts [h, ⟨ha.1.trans h.1, ha.2.trans h.2⟩]

end FregeModP
