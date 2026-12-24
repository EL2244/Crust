import FregeModP.Definitions.Ranks
/-!
# An order on matchings

The paper orders matchings by a weight, which grows when a cell moves to a smaller row or column. We take the
lexicographic order, as if each cell outweighed all later ones together. It has the same extreme cases, and needs no
rearrangement inequality.
-/
namespace FregeModP
variable {m n : ℕ} {σ τ μ : Finset (Cell m n)}

/-- The cell `x` comes before `e` when the board is read row by row. -/
def ReadBefore (x e : Cell m n) : Prop := x.1 < e.1 ∨ x.1 = e.1 ∧ x.2 < e.2

/-- `σ` is lighter than `μ` if the first cell in which they differ belongs to `μ`. -/
def Lighter (σ μ : Finset (Cell m n)) : Prop := ∃ e ∈ μ, e ∉ σ ∧ ∀ x, ReadBefore x e → (x ∈ σ ↔ x ∈ μ)

/-- A set of cells as a word of bits, read row by row. -/
def bitWord (μ : Finset (Cell m n)) : Lex (Fin m ×ₗ Fin n → Bool) := toLex fun e => ofLex e ∈ μ

theorem bitWord_injective : (@bitWord m n).Injective :=
  fun _ _ same => Finset.ext fun e => decide_eq_decide.1 (congrFun (toLex_inj.1 same) (toLex e))

/-- The lighter of two matchings is the one whose word is lexicographically smaller. -/
theorem lighter_iff : Lighter σ μ ↔ bitWord σ < bitWord μ := by
  change _ ↔ ∃ e : Cell m n, (∀ x : Cell m n, toLex x < toLex e → decide (x ∈ σ) = decide (x ∈ μ)) ∧
    decide (e ∈ σ) < decide (e ∈ μ)
  simp only [Lighter, ReadBefore, Prod.Lex.toLex_lt_toLex, decide_eq_decide, Bool.lt_iff, decide_eq_true_eq,
    decide_eq_false_iff_not]
  exact exists_congr fun e => by tauto

theorem Lighter.wellFounded : WellFounded (@Lighter m n) :=
  Subrelation.wf lighter_iff.1 (InvImage.wf bitWord wellFounded_lt)

theorem Lighter.exists_heaviest {ι : Type} {S : Set ι} {μ : ι → Finset (Cell m n)} (distinct : μ.Injective)
    (nonempty : S.Nonempty) : ∃ i ∈ S, ∀ j ∈ S, j ≠ i → Lighter (μ j) (μ i) := by
  have := Finite.of_injective μ distinct
  obtain ⟨i, hi, heaviest⟩ := S.exists_max_image (bitWord ∘ μ) S.toFinite nonempty
  exact ⟨i, hi, fun j hj ne => lighter_iff.2 ((heaviest j hj).lt_of_ne ((bitWord_injective.comp distinct).ne ne))⟩

end FregeModP
