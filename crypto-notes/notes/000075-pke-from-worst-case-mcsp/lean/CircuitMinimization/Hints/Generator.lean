import CircuitMinimization.Labels
import CircuitMinimization.Sums.Generator
import Foundations.Program.Closure

/-! # The pseudorandom labels are a generator -/

noncomputable section
namespace CircuitMinimization
open Pke Finset Function

/-- The key lists the circuits, in a code that the small program Val evaluates, and the seed lists the points. -/
theorem PseudorandomLabels.generator {n s J L e S lam t : ℕ} (labels : PseudorandomLabels n s J L) {Val : V e × V n → F2}
    (program : HasProg Val S) (circuit : HasCirc Val S) (covers : ∀ f : V n → F2, HasCirc f s → ∃ code, ∀ x, Val (code, x) = f x)
    (keys : J * e ≤ lam) (seeds : J * n ≤ t) (size : J * (S + 1) + 1 ≤ t) : Nonempty (Generator lam t L) := by
  obtain ⟨a⟩ : Nonempty (Fin J × Fin e ↪ Fin lam) := Embedding.nonempty_of_card_le (by simpa using keys)
  obtain ⟨b⟩ : Nonempty (Fin J × Fin n ↪ Fin t) := Embedding.nonempty_of_card_le (by simpa using seeds)
  choose code evaluates using fun ω τ => covers _ (labels.small ω τ)
  have read (τ : Fin J) : IsProj fun p : V lam × V t => (fun i => p.1 (a (τ, i)), fun i => p.2 (b (τ, i))) := by fun_prop
  refine ⟨labels.Ω, fun ω => extend a (fun i => code ω i.1 i.2) 0, fun ω r => extend b (fun i => labels.point ω r i.1 i.2) 0,
    fun _ p => ∑ τ, Val (fun i => p.1 (a (τ, i)), fun i => p.2 (b (τ, i))),
    fun _ => (HasCirc.sum univ fun τ _ => circuit.comp_proj (read τ)).mono (by simp; omega),
    fun _ _ => (HasProg.sum_const univ fun τ _ => program.comp_affine (read τ).isAffine).mono (by simp; nlinarith), ?_⟩
  simp only [a.injective.extend_apply, b.injective.extend_apply, evaluates]
  exact labels.random.weaken (view := fun X r => extend b (fun i => X r i.1 i.2) 0) (t := 0)
    (IsProj.localCirc (.pi fun r => .extend b (by fun_prop) (.const 0))) injective_id (by omega)

end CircuitMinimization
