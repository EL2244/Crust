import Toolkit.Background
/-! Hybrid arguments in which different steps have different sources. -/
namespace Toolkit.ReducesFrom
variable {B : Operations} {ι X Y X' : Type} [Layout X] [Layout Y] [Layout X'] {U : ι → Type} [∀ i, Layout (U i)]
  {P : ∀ i, (U i → Law Bool) → ℝ} {Q : (X → Law Y) → ℝ} {N N' c d : ℕ} {f g : (ι → ℝ) → ℝ} {μ ν ν' : Law X}

/-- Round up the steps and the bound. -/
theorem le (r : ReducesFrom B P Q N c f) (programs : N = N') (steps : c ≤ d) (bound : ∀ ε, f ε ≤ g ε) :
    ReducesFrom B P Q N' d g := by
  subst programs
  obtain ⟨which, W, runs, advantage⟩ := r
  exact ⟨which, W, fun j => (runs j).le le_rfl steps, fun D ε small => (advantage D ε small).trans (bound ε)⟩

/-- No solver tells a distribution from itself. -/
theorem same (μ : Law X) : ReducesFrom B P (Decision.mk μ μ).adv 0 0 fun _ => 0 :=
  ⟨Fin.elim0, (·.elim0), (·.elim0), fun D _ _ => by simp [Decision.adv]⟩

/-- A reduction from one of the sources. -/
theorem single {bound : ℝ → ℝ} (i : ι) (r : Reduces B (P i) Q N 1 c bound) : ReducesFrom B P Q N c fun ε => bound (ε i) :=
  let ⟨W, runs, advantage⟩ := r
  ⟨fun _ => i, W, runs, fun D ε small => advantage D (ε i) small⟩

/-- Two steps of a hybrid argument: take the programs of both, and add the bounds. -/
theorem add (r : ReducesFrom B P (Decision.mk μ ν).adv N c f) (r' : ReducesFrom B P (Decision.mk ν ν').adv N' c g) :
    ReducesFrom B P (Decision.mk μ ν').adv (N + N') c fun ε => f ε + g ε := by
  obtain ⟨which, W, runs, advantage⟩ := r
  obtain ⟨which', W', runs', advantage'⟩ := r'
  -- Each program is listed together with its source.
  let all : Fin (N + N') → Σ i, (X → Law Bool) → U i → Law Bool :=
    Fin.append (fun j => ⟨which j, W j⟩) fun j => ⟨which' j, W' j⟩
  have forall_iff (E : (Σ i, (X → Law Bool) → U i → Law Bool) → Prop) :
      (∀ j, E (all j)) ↔ (∀ j, E ⟨which j, W j⟩) ∧ ∀ j, E ⟨which' j, W' j⟩ := by
    simp only [Fin.forall_fin_add, all, Fin.append_left, Fin.append_right]
  refine ⟨fun j => (all j).1, fun j => (all j).2, (forall_iff fun w => Calls B w.2 1 c).2 ⟨runs, runs'⟩, fun D ε small => ?_⟩
  obtain ⟨first, second⟩ := (forall_iff fun w => P w.1 (w.2 D) ≤ ε w.1).1 small
  exact (Decision.adv_triangle μ ν ν' D).trans (add_le_add (advantage D ε first) (advantage' D ε second))

/-- Distributions that look alike still do after a program is applied to them. -/
theorem thenMap {next : X → Law X'} (r : ReducesFrom B P (Decision.mk μ ν).adv N c f) (program : Program B next d) :
    ReducesFrom B P (Decision.mk (μ >>= next) (ν >>= next)).adv N (c + d) f := by
  obtain ⟨which, W, runs, advantage⟩ := r
  refine ⟨which, fun j D => W j fun x => next x >>= D, fun j => ?_, fun D ε small => ?_⟩
  · exact ((runs j).comp (.pre program)).le le_rfl (by omega)
  · exact (Decision.adv_comp ⟨μ, ν⟩ next D).ge.trans (advantage _ ε small)

end Toolkit.ReducesFrom
