import Shared.Cryptography.Noise.Basic

/-! # Renaming equations and unknowns, and cutting the equations into two blocks -/

noncomputable section
namespace Cryptography.Noise
open Complexity Matrix Function

variable {R ι ι' κ κ' Ω : Type} [Ring R] [Finite R] [Bits R] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : ℕ} {ε : ℝ} {ρ : Law Ω} {s : Ω → κ → R}

theorem indist_reindex {e : Ω → ι → R} (h : noisySample ρ s e ≈[S, ε] unif _) {f : ι' → ι} (hf : Injective f) (g : κ' ≃ κ) :
    noisySample ρ (fun ω => s ω ∘ g) (fun ω => e ω ∘ f) ≈[S, ε] unif _ := by
  refine (congrArg₂ (Indist S ε) ?_ ?_).mp
    (h.map_proj (f := fun p => (p.1.submatrix f g, fun i => p.2 (f i))) (by fun_prop))
  · refine ρ.bind_congr fun ω => Eq.trans (law_congr fun A => ?_) (law_comp (law_submatrix hf g.injective) _)
    exact congrArg (Prod.mk _) (funext fun i => congrArg (· + e ω (f i)) (Equiv.sum_comp g fun j => A (f i) j * s ω j).symm)
  · refine (law_pair (fun A : Matrix ι κ R => A.submatrix f g) fun v : ι → R => v ∘ f).trans ?_
    rw [law_submatrix hf g.injective, law_subvector hf, unif_prod_unif]

/-- Two blocks of equations with independent uniform matrices and the same secret. -/
def twoBlocks (ρ : Law Ω) (s : Ω → κ → R) (e : Ω → ι → R) (e' : Ω → ι' → R) :
    Law ((Matrix ι κ R × (ι → R)) × Matrix ι' κ R × (ι' → R)) :=
  ρ.bind fun ω => (unif (Matrix ι κ R)).bind fun A => law fun A' : Matrix ι' κ R =>
    ((A, A *ᵥ s ω + e ω), A', A' *ᵥ s ω + e' ω)

theorem indist_twoBlocks {e : Ω → ι ⊕ ι' → R} (h : noisySample ρ s e ≈[S, ε] unif _) :
    twoBlocks ρ s (fun ω => e ω ∘ .inl) (fun ω => e ω ∘ .inr) ≈[S, ε] unif _ := by
  have halves : (law fun A : Matrix (ι ⊕ ι') κ R => (A.submatrix .inl id, A.submatrix .inr id)) = unif _ :=
    law_additive (fun _ _ => rfl) fun p => ⟨of (Sum.elim p.1 p.2), rfl⟩
  refine (congrArg₂ (Indist S ε) ?_ ?_).mp (h.map_proj (f := fun p =>
    ((p.1.submatrix .inl id, fun i => p.2 (.inl i)), p.1.submatrix .inr id, fun i => p.2 (.inr i))) (by fun_prop))
  · exact ρ.bind_congr fun ω =>
      (law_comp halves fun p => ((p.1, p.1 *ᵥ s ω + e ω ∘ .inl), p.2, p.2 *ᵥ s ω + e ω ∘ .inr)).trans (law_prod _)
  · exact law_additive (fun _ _ => rfl) fun p => ⟨(of (Sum.elim p.1.1 p.2.1), Sum.elim p.1.2 p.2.2), rfl⟩

end Cryptography.Noise
