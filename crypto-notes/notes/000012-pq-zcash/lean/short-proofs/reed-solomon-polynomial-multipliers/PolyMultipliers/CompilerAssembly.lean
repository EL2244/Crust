import PolyMultipliers.TableProtocols
/-! Assembly of the compiler with its inner protocols. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B₀ B K F L I W M R Ch Q O St Wit : Type} [Field B₀] [Field B] [Field K] [Field F] [Field L]
  [Algebra B K] [Algebra B L] [Fintype I] [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q]
  {Dom : Finset B} {s t μ : ℕ} {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0}
  {z : Ch → Fin s → W → K[X]} {N k r As Θ : ℕ} {pts : Q → Set Dom}

lemma SoundForFractions.mono {Θ' : ℕ} {ω : (R → RatFunc B) → Option Wit} {Rel : Wit → Prop}
    {π : Proto (Final R L)} (h : SoundForFractions k r Θ ω Rel π) (hΘ : Θ ≤ Θ') :
    SoundForFractions k r Θ' ω Rel π := fun φ h1 h2 => (h φ h1 h2).mono fun _ ho =>
  ho.imp_right fun ⟨E, a, b, c⟩ => ⟨E, a, b.trans hΘ, c⟩

lemma lastRound_strata' {str : Fin t → Finset Dom}
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) (Θ : ℕ) :
    LastRound (stratified str) Θ ((((Θ : ℝ≥0) / t) ^ t / ∏ q, (#(str q) : ℝ≥0) : ℝ≥0) : ℝ) := by
  simpa using lastRound_strata str hd Θ

lemma lastRound_distinct' (t Θ : ℕ) :
    LastRound (fun x : powersetCard t (univ : Finset Dom) => (x.1 : Set Dom)) Θ
      (((Θ.choose t : ℝ≥0) / (#Dom).choose t : ℝ≥0) : ℝ) := by
  simpa using lastRound_distinct t Θ

theorem compile_knowledge' {π : Ch → St → Proto (Final (W × M) L)}
    {ω : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop} (A : Solver k r Dom W M)
    (h1 : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st, SoundForFractions k r Θ ω (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (compile Off ε₁ z N π εq pts fun U S => ω (A.fracs U S)).Knowledge Rel :=
  compile_knowledge A h1 (fun χ st => (hπ χ st).mono (le_max_right _ _)) (le_max_left _ _) hq

theorem commit_columns' {π : Ch → St → Proto (Final (W × M) L)} {εq : ℝ}
    {ω : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
    (h1 : FirstRound Off z N As (fun U S => CommonDenom k r U S ∧ UniqueFrac k r U S) ε₁)
    (hπ : ∀ χ st, SoundForFractions k r Θ ω (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (commit Off ε₁ z N π).RBR fun p => p.Columns k r ω Rel εq pts :=
  commit_columns h1 (fun χ st => (hπ χ st).mono (le_max_right _ _)) (le_max_left _ _) hq

section
variable [Algebra B₀ B] [Algebra B₀ F] [FiniteDimensional B₀ B] (σ : Split B₀ B I μ) {H d : ℕ}
  {π : St → Proto O} {y : O → (W × M) × I → F} {Adm : O → Set F[X]} {Z : Finset F}
  {Rel : St → Table B₀ ((W × M) × I) H → Prop}

theorem second_compiled (A : Solver (μ * H) r Dom W M) (hH : 0 < H)
    (h1 : FirstRound Off z N As (CommonDenom (μ * H) r) ε₁)
    (s1 : ∀ st, S1 (Rel st) (π st) y Adm) (s2 : ∀ st, S2 B₀ (π st) y)
    {Φ : O → F → B[X] → F} {Mu : O → F → W × M → B[X]}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ))
    (hq : LastRound pts (max As (μ * H + d + r) - 1) εq) :
    (compile Off ε₁ z N (fun _ st => second (π st) Adm H
      ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z (μ * H + d) Φ Mu) εq pts
      fun U S => σ.table H (A.fracs U S)).Knowledge Rel :=
  compile_knowledge A h1 (fun _ st => second_fractions σ hH hR (by omega) (s1 st) (s2 st))
    (by omega) hq

theorem dual_knowledge [FiniteDimensional B₀ F] {τ : B →ₗ[B₀] B₀} {bs : I → B[X]}
    (hb : σ.IsDual τ bs) (hZ : ∀ ζ ∈ Z, IsGenerator B₀ ζ) (A : Solver (μ * H) r Dom W M) (hH : 0 < H)
    (h1 : FirstRound Off z N As (CommonDenom (μ * H) r) ε₁)
    (s1 : ∀ st, S1 (Rel st) (π st) y Adm) (s2 : ∀ st, S2 B₀ (π st) y)
    (hq : LastRound pts (max As (μ * H + finrank B₀ F * μ - 1 + r) - 1) εq) :
    (compile Off ε₁ z N (fun _ st => second (π st) Adm H
      ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z (μ * H + finrank B₀ F * μ - 1)
      (fun _ ζ p => aeval ζ (σ.lam τ p)) fun o => σ.multiplier bs (y o)) εq pts
      fun U S => σ.table H (A.fracs U S)).Knowledge Rel := by
  rw [padded_degree_eq σ] at hq ⊢
  exact second_compiled σ A hH h1 s1 s2 (fun o ζ h => realises_dual σ (hZ ζ h) hb (y o)) hq

theorem second_all_complete {e : ℕ} {εζ : ℝ≥0} {Φ : O → F → B[X] → F} {Mu : O → F → W × M → B[X]}
    {ext : (W → M → Dom → B) → Finset Dom → Option Wit}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ))
    (hz : ∀ χ a i, (z χ a i).natDegree ≤ e) (hN : μ * H + e ≤ N)
    (f₀ : Fin s → M → K[X]) (h₀ : ∀ a c, (f₀ a c).degree < N) (hOff : (fun a c => ev (f₀ a c)) ∈ Off)
    (st : St) (f : Table B₀ ((W × M) × I) H)
    (hπ : (π st).Complete fun o => fold (y o) (fun j => (f j : B₀[X])) ∈ Adm o) :
    (compile Off ε₁ z N (fun _ st => second (π st) Adm H εζ Z (μ * H + d) Φ Mu) εq pts
      ext).Complete fun o => o.st = st ∧ o.accept :=
  compile_complete hz hN f₀ h₀ hOff (fun i => σ.asm fun u => f (i, u))
    (fun _ => σ.asm_deg fun _ => mem_degreeLT.1 (f _).2) st fun _ =>
      second_inner_complete σ hR f hπ
end

end PolyMultLevels
