import PolyMultipliers.CompilerAssembly
/-! The polynomial commitment. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B K F I W M Q : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra B F] [Fintype I]
  [Fintype W] [Fintype M] [Fintype Q] {Dom : Finset B} {s μ k r As : ℕ}

lemma FirstRound.imp {Ch : Type} [Fintype Ch] {Off : Set (Fin s → M → Dom → K)}
    {z : Ch → Fin s → W → K[X]} {N : ℕ} {P P' : (W → M → Dom → B) → Finset Dom → Prop} {ε ε' : ℝ}
    (h : FirstRound Off z N As P ε) (hP : ∀ U S, As ≤ #S → P U S → P' U S) (hε : ε ≤ ε') :
    FirstRound Off z N As P' ε' := fun U₀ hU U =>
  ((Pr_mono fun _ hn h' => hn fun g hg S hS hA => hP U S hA (h' g hg S hS hA)).trans
    (h U₀ hU U)).trans hε

theorem split_monomial (B : Type) [Field B] (hμ : 0 < μ) :
    ∃ σ : Split B B (Fin μ) μ, σ.sg = X ^ μ ∧ ∀ u, (σ.b u : B[X]) = X ^ (u : ℕ) :=
  ⟨⟨X ^ μ, monic_X_pow μ, natDegree_X_pow μ, hμ, degreeLT.basis B μ⟩, rfl, fun u => by simp⟩

theorem commitment_knowledge [FiniteDimensional B F] (σ : Split B B I μ) {H w : ℕ} {Ch : Type}
    [Fintype Ch] {Off : Set (Fin s → Unit → Dom → K)} {z : Ch → Fin s → Fin w → K[X]} {N : ℕ}
    {ε₁ εq : ℝ≥0} {pts : Q → Set Dom} {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (A : Solver (μ * H) r Dom (Fin w) Unit) (pr : Projection B H) (hH : 0 < H)
    (h1 : FirstRound Off z N As (CommonDenom (μ * H) r) ε₁)
    (hq : LastRound pts (max As (μ * H + (finrank B F - 1) * μ + r) - 1) εq) :
    (compile Off ε₁ z N (fun _ (st : F × F) => second (.done st)
      (fun st => {h | h.eval (aeval st.1 σ.sg) = st.2}) H ((H + r - 1 : ℕ) / #Z) Z
      (μ * H + (finrank B F - 1) * μ)
      (fun st ζ p => ∑ u, aeval st.1 (σ.b u : B[X]) * aeval ζ (σ.cmp p u))
      fun st ζ i => aeval σ.sg (rep B ζ (st.1 ^ (μ * H * i.1)))) εq pts
      fun U S => some fun j : (Fin w × Unit) × I => pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)).Knowledge
      fun st f => ∑ i, st.1 ^ (μ * H * i.1) * aeval st.1 (σ.asm fun u => f (i, u)) = st.2 := by
  refine compile_knowledge (L := B) (ω := fun φ => some fun j : (Fin w × Unit) × I =>
    pr.pr (σ.cmpRat (φ j.1) j.2)) A h1 (fun _ st => ?_) (by omega) hq
  have := second_projected σ hH (r := r) (π := .done st) (Z := Z)
    (Adm := fun st : F × F => {h | h.eval (aeval st.1 σ.sg) = st.2})
    (fun (o : F × F) ζ h => realises_product σ (hZ ζ h) (fun i : Fin w × Unit => o.1 ^ (μ * H * i.1))
      fun u => aeval o.1 (σ.b u : B[X])) (Nat.sub_le_sub_right (le_max_right As _) 1) pr
    (Rel := fun f => ∑ i, st.1 ^ (μ * H * i.1) * aeval st.1 (σ.asm fun u => f (i, u)) = st.2)
    fun f hf h => hf (Eq.trans ?_ h)
  · simpa only [finrank_self, one_mul] using this
  · rw [fold_eval, Fintype.sum_prod_type (α₂ := I)]
    simp only [Split.asm, map_sum, map_mul, mul_sum, mul_assoc, aeval_algHom_apply]
end PolyMultLevels
