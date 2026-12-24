import RowLevels.NamingAndPinning
/-! The hypotheses of compiled_knowledge can be met; completeness. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace RandModGeneral.GeneralFormProofs
open ClaimLayer
open PolyMultLevels (Split Table Realises S1 Proto)
variable {B₀ B K W L G V I O Ξ Ω : Type} [Field B₀] [Field B] [Field K] [Algebra B₀ B] [Algebra B₀ K]
  [Algebra B K] [IsScalarTower B₀ B K] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V] [Fintype I]
  [Fintype Ξ] [Fintype Ω] {s dd μ H As r j₀ β c k δ : ℕ}

theorem realise_exists (σ : Split B₀ B I μ) (ζ : Theta B₀ K) (ω : W × I → K) :
    ∃ (Φ : B[X] → K) (a : W → B[X]), ∀ u : W → B, Realises σ ζ.1 ω (finrank B₀ B * finrank B K * μ) Φ
      fun i => a i + aeval σ.sg (minpoly B₀ ζ.1) * C (u i) := by
  have : Module.Finite B₀ K := Module.Finite.of_finite
  obtain ⟨τ, hτ⟩ := Module.Projective.exists_dual_ne_zero B₀ (one_ne_zero (α := B))
  obtain ⟨bs, hb⟩ := PolyMultLevels.exists_dual σ (τ := τ) fun e => hτ (by simp [e])
  have h := PolyMultLevels.realises_dual σ ((Field.primitive_element_iff_minpoly_natDegree_eq B₀ ζ.1).2 ζ.2) hb ω
  exact ⟨fun p => aeval ζ.1 (σ.lam τ p), σ.multiplier bs ω ζ.1, fun u => ⟨h.add, h.semi, fun i => natDegree_add_le_of_degree_le
    ((h.deg i).trans (by rw [finrank_mul_finrank]; omega))
    ((natDegree_mul_C_le _ _).trans ((family σ).deg ζ).le), fun i v => by
      rw [add_mul, h.add, h.weight, mul_assoc, h.semi, minpoly.aeval, zero_mul, add_zero]⟩⟩

theorem split_exists (sg : B[X]) (h1 : sg.Monic) (h2 : sg.natDegree = μ) (h3 : 0 < μ) :
    ∃ σ : Split B₀ B (Fin (finrank B₀ (degreeLT B μ))) μ, σ.sg = sg := by
  have : Finite (degreeLT B μ) := Finite.of_equiv _ (degreeLTEquiv B μ).toEquiv.symm
  have : Module.Finite B₀ (degreeLT B μ) := Module.Finite.of_finite
  exact ⟨⟨sg, h1, h2, h3, finBasis _ _⟩, rfl⟩

theorem compiled_knowledge_complete (x : First B K W L G V s dd) (σ : Split B₀ B I μ)
    (hδ : δ = finrank B₀ B * finrank B K * μ) {π : Proto O} {ω : O → W × I → K} {Adm : O → Set K[X]}
    {Φ : O → Ξ → Theta B₀ K → B[X] → K} {a : O → Ξ → Theta B₀ K → W → B[X]}
    (hR : ∀ e ξ ζ, Realises σ ζ.1 (ω e) δ (Φ e ξ ζ) (a e ξ ζ)) (f : Table B₀ (W × I) H)
    (hπ : π.Complete fun e => PolyMultLevels.fold (ω e) (fun j => (f j : B₀[X])) ∈ Adm e) (o : Coin1 K V s) :
    ∃ y : Rg o.1, π.Complete fun e => ∃ h : degreeLT K H, ∀ t : Ξ × Theta B₀ K × (Rg o.1 →ₗ[B] B), ∃ z : B[X],
      (h.1 ∈ Adm e ∧ z.degree < (μ * H + δ : ℕ) ∧ Φ e t.1 t.2.1 z = h.1.eval t.2.1.1) ∧
      ∀ b, (Mod o.1).eval (algebraMap B K b) ≠ 0 →
        Agrees (AdjoinRoot.root _) (x.ψ o) y (aeval σ.sg (minpoly B₀ t.2.1.1)) (a e t.1 t.2.1) t.2.2 z b
          fun i => (σ.asm fun u => f (i, u)).eval b := by
  have hf : ∀ j, (f j : B₀[X]).degree < H := fun j => mem_degreeLT.1 (f j).2
  refine ⟨dot (AdjoinRoot.root _) (x.ψ o) fun i => σ.asm fun u => f (i, u), hπ.mono fun e he =>
    ⟨⟨_, mem_degreeLT.2 (PolyMultLevels.fold_deg (ω e) hf)⟩, fun t => ?_⟩⟩
  have R := hR e t.1 t.2.1
  obtain ⟨a1, a2⟩ := ClaimLayer.LayerProofs.honest_agrees (t := AdjoinRoot.root (Mod o.1)) (ψ := x.ψ o)
    (fun i => σ.asm fun u => f (i, u)) (fun i => σ.asm_deg fun u => hf _) (hδ ▸ ((family σ).deg t.2.1).le) R.deg t.2.2
  refine ⟨_, ⟨he, a1, ?_⟩, fun b hb => a2 b ((ClaimLayer.LayerProofs.free_iff _ _).2 hb)⟩
  rw [zOf, R.add, R.semi, minpoly.aeval, zero_mul, add_zero]
  exact R.apply_asm fun j => f j
end RandModGeneral.GeneralFormProofs
