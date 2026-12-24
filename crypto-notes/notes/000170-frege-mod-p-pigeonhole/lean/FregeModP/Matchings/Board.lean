import FregeModP.Background.Degrees
import FregeModP.Background.Clauses
/-! # The functions x_σ and u_v on a board, and their degrees -/
noncomputable section
namespace FregeModP
open Finset Submodule
variable {p m n k : ℕ} {σ τ : Finset (Cell m n)} {e e' : Cell m n} {v : Vertex m n}

instance : Fintype (Matching m n) := Fintype.ofFinite _

@[simp] theorem mem_cellsAt_inl {i : Fin m} : e ∈ cellsAt (.inl i) ↔ e.1 = i := mem_row

@[simp] theorem mem_cellsAt_inr {j : Fin n} : e ∈ cellsAt (.inr j) ↔ e.2 = j := mem_column

theorem IsMatching.subset (h : IsMatching τ) (sub : σ ⊆ τ) : IsMatching σ :=
  fun e he e' he' => h e (sub he) e' (sub he')

/-- A matching has at most one cell at each vertex. -/
theorem IsMatching.eq_of_cellsAt (h : IsMatching σ) (he : e ∈ σ) (he' : e' ∈ σ) (hv : e ∈ cellsAt v)
    (hv' : e' ∈ cellsAt v) : e = e' := by
  have := h e he e' he'
  cases v <;> simp only [mem_cellsAt_inl, mem_cellsAt_inr] at hv hv' <;> grind

@[simp] theorem monomial_apply (μ : Matching m n) : monomial p σ μ = if σ ⊆ μ.1 then 1 else 0 := indicator_apply ..

theorem monomial_mul (σ τ : Finset (Cell m n)) : monomial p σ * monomial p τ = monomial p (σ ∪ τ) := by
  simp only [monomial, union_subset_iff, indicator_and]

@[simp] theorem monomial_empty : monomial p (∅ : Finset (Cell m n)) = 1 := funext fun μ => by simp

/-- The sum of some variables at one vertex indicates that one of their cells is in the matching. -/
theorem sum_monomial (h : σ ⊆ cellsAt v) :
    ∑ e ∈ σ, monomial p {e} = indicator p fun μ : Matching m n => ∃ e ∈ σ, e ∈ μ.1 := by
  funext μ
  simp only [Finset.sum_apply, monomial_apply, singleton_subset_iff, indicator_apply]
  exact sum_ite_zero _ _ (fun e he e' he' hμ hμ' => μ.2.eq_of_cellsAt hμ hμ' (h he) (h he')) 1

theorem unmatched_apply (μ : Matching m n) : unmatched p v μ = if ∀ e ∈ μ.1, e ∉ cellsAt v then 1 else 0 := by
  rw [unmatched, sum_monomial subset_rfl, ← indicator_not, indicator_apply]
  exact if_congr (by grind) rfl rfl

theorem monomial_mem (h : #σ ≤ k) : monomial p σ ∈ (board p m n).B k := subset_span ⟨σ, h, rfl⟩

theorem monomial_mul_unmatched_mem (h : #σ < k) : monomial p σ * unmatched p v ∈ (board p m n).I k :=
  subset_span ⟨σ, v, h, rfl⟩

theorem unmatched_mem (v : Vertex m n) : unmatched p v ∈ (board p m n).I 1 := by
  simpa using monomial_mul_unmatched_mem (p := p) (σ := ∅) (v := v) (k := 1) (by simp)

instance board_filtered : (board p m n).Filtered where
  one_mem := by simpa using monomial_mem (p := p) (σ := (∅ : Finset (Cell m n))) (k := 0) le_rfl
  I_le_B k := span_le.2 <| by
    rintro _ ⟨σ, v, h, rfl⟩
    simp only [unmatched, mul_sub, mul_one, mul_sum, monomial_mul]
    exact sub_mem (monomial_mem h.le) (sum_mem fun e _ => monomial_mem ((card_union_le _ _).trans h))
  B_mono _ _ h := span_mono fun _ ⟨σ, hσ, e⟩ => ⟨σ, hσ.trans h, e⟩
  I_mono _ _ h := span_mono fun _ ⟨σ, v, hσ, e⟩ => ⟨σ, v, hσ.trans_le h, e⟩
  B_mul_B j k := (span_mul_span ..).trans_le <| span_le.2 <| Set.mul_subset_iff.2 <| by
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
    exact monomial_mul (p := p) σ τ ▸ monomial_mem ((card_union_le σ τ).trans (by omega))
  B_mul_I j k := (span_mul_span ..).trans_le <| span_le.2 <| Set.mul_subset_iff.2 <| by
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, v, hτ, rfl⟩
    rw [← mul_assoc, monomial_mul]
    exact monomial_mul_unmatched_mem ((card_union_le σ τ).trans_lt (by omega))

end FregeModP
