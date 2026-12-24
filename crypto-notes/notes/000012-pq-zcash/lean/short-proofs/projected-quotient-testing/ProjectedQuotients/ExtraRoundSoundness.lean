import ProjectedQuotients.StaggeredCompiledIop
import ProjectedQuotients.PolynomialCommitmentReading
/-! The soundness statement with the extra round. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto LastRound Split IsGenerator)
variable {B K W ι Out St Or Wit Qs : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]
  [Fintype ι] [Fintype Qs] {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)]
  [∀ o, Module B[X] (R' o)] [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)] {Dom : Finset B}
  {d As r r₀ c' e' : ℕ} {x : Or → ι → B} {U : Or → ι → W → B} {𝒜 : Finset K} {E : Ends W R'}
  {π : 𝒜 × (W → K) → K → K → degreeLT B d → St → Proto Out} {ε₁ εγ₁ εγ₂ εq : ℝ≥0}
  {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom}

section
variable (h1 : ∀ a, NamesStaggered d (x a) (U a) 𝒜 As r r₀ c' e' ε₁ εγ₁ εγ₂) (hgap : ∀ o', Gap B (R' o') c')
  (hdim : ∀ o', finrank B (R' o') ≤ e') (hπ : ∀ o v γ₀ g₁ st, SoundFF d r₀ E Rd (Rel st) (π o v γ₀ g₁ st))
include h1 hgap hdim hπ
lemma commitStaggered_named : (commitStaggered d x U 𝒜 E π ε₁ εγ₁ εγ₂).RBR fun p => ∃ φs, p.Named As φs Rd Rel := by
  refine fun a => ⟨_, h1 a, fun o ho v => ⟨_, not_not.1 ho v, fun γ₀ hγ m => ?_⟩⟩
  obtain ⟨φs, hc, hφ⟩ := not_not.1 hγ m.1
  refine (Proto.rbr_bind _ _).2 ?_
  have key : (π o v γ₀ m.1 m.2).RBR fun o' => ∀ φ ∈ φs, nrm d φ ≤ r₀ → E.ok o' →
      defect (E.ψ o') (E.v o') φ = 0 → ∃ w ∈ Rd φ, Rel m.2 w := by
    by_cases h : ∃ φ ∈ φs, nrm d φ ≤ r₀ ∧ ¬ ∃ w ∈ Rd φ, Rel m.2 w
    · obtain ⟨φ, h2, h3, h4⟩ := h
      refine (hπ o v γ₀ m.1 m.2 φ (hc φ h2).1 h3 h4).mono fun o' h5 φ' h6 _ h7 h8 => ?_
      obtain rfl : φ = φ' := Option.mem_unique h2 h6
      exact (h5.elim (fun h => h h7) fun h => h h8).elim
    · exact Proto.rbr_of_forall (fun o' φ h2 h3 _ _ => by_contra fun h4 => h ⟨φ, h2, h3, h4⟩) _
  refine key.mono fun o' ho' => ⟨_, hφ (R' o') (hgap o') (hdim o') (E.ψ o') (E.v o'), fun γ hγ g =>
    ⟨φs, fun hok S h1 h2 h3 => ?_⟩⟩
  obtain ⟨φ, h4, h8, h9, h5, h6⟩ := not_not.1 hγ g S h2 h3 fun p hp => (mem_filter.1 (h1 hp)).2
  exact ⟨φ, h4, (hc φ h4).1, ho' φ h4 h8.1 hok h9, h5, h6⟩

theorem staggered_columns (hq : LastRound pts (As - 1) εq) :
    (commitStaggered d x U 𝒜 E π ε₁ εγ₁ εγ₂).RBR fun p => p.Columns As Rd Rel εq pts :=
  (commitStaggered_named h1 hgap hdim hπ).mono fun _ ⟨_, h⟩ => h.columns hq

theorem staggered_knowledge (hq : LastRound pts (As - 1) εq) :
    ((commitStaggered d x U 𝒜 E π ε₁ εγ₁ εγ₂).bind (points As Rd εq pts)).Knowledge Rel :=
  (Proto.rbr_bind _ _).2 ((commitStaggered_named h1 hgap hdim hπ).mono fun _ ⟨_, h⟩ => (h.last hq).mono
    fun _ h2 h3 => h2.1 ▸ (h2.2 h3).2)
end

theorem fold_dim {B₀ F I : Type} [Field B₀] [Field F] [Algebra B₀ B] [Algebra B₀ F] [Finite F] [Fintype I] {μ : ℕ}
    (σ : Split B₀ B I μ) (ζ : F) : finrank B (FoldMod σ ζ) ≤ finrank B₀ F * μ := by
  have : Module.Finite B₀ F := .of_finite
  have := (AdjoinRoot.powerBasis (σ.aeval_ne (minpoly.ne_zero (IsIntegral.of_finite B₀ ζ)))).finrank
  refine (le_of_eq this).trans ?_
  rw [AdjoinRoot.powerBasis_dim, PolyMultLevels.natDegree_aeval, σ.deg]
  exact Nat.mul_le_mul_right _ (minpoly.natDegree_le ζ)
end ProjQuotientTest
