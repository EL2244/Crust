import SharpSplitMain
import PinListTestFormula

/-! The sharper bound with the formula of `base_bound_gen` and the sharper split term. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono)

def pinP2 (q η n κ a t0 D : ℕ) (mm : ℕ → ℕ → ℕ) (ee τ mu al e0 : ℚ) (Em : ℕ → ℚ → ℚ)
    (mq : ℕ → ℕ) (sp : ℕ → ℚ) : ℚ :=
  epsPin2 q n κ a t0 (q ^ η) (fun σ u => LaFitted q n κ a σ u (mm σ u))
    (fun σ u => min τ (wt0 n (q ^ η) ee σ u)) (ee / τ / (q ^ η) ^ D) e0 Em mu al mq sp

variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K]
  {η κ a t0 D D' s0 : ℕ} {mm : ℕ → ℕ → ℕ} {ee τ mu al : ℚ}

theorem sharp_bound_gen (P : Par (Fintype.card F) η (Fintype.card ι) κ a t0 D D' s0 mm ee τ mu al)
    {Ω : Type} [Fintype Ω] {ξ : Ω → J → K} {φ : Ω → J → R → K} {δm e0 Em}
    (H : SGen F ξ φ D δm e0 Em) (hδ : κ + 2 * t0 ≤ δm + 2) (x : ι → F) (v : ι → R → F)
    (mq : ℕ → ℕ) {sp : ℕ → ℚ} (sp0 : ∀ ρ, 0 ≤ sp ρ)
    (hS : ∀ ρ < t0, SplitAt κ a mq ρ → ∀ T : Finset ι, Tr x T → T.card = κ + mq ρ →
      Pr (fun ω => SpT x v κ T (mq ρ) ρ (ξ ω) (φ ω)) ≤ sp ρ) :
    PinOK (Fin η → F) ξ φ x v κ a D' s0
      (pinP2 (Fintype.card F) η (Fintype.card ι) κ a t0 D mm ee τ mu al e0 Em mq sp)
      (projP (Fintype.card F) η (Fintype.card ι) κ a t0 D' s0 ee mu al) := by
  have c : (Fintype.card (Fin η → F) : ℚ) = Fintype.card F ^ η := by simp
  have hQ : (1 : ℚ) ≤ Fintype.card F ^ η := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have := seeded_deep_pin_sharp x v κ a t0 ξ φ (Fin η → F) s0 H hδ P.hD P.hD' P.ha (classBound_mm x v mm P.hm) P.hmu
    P.hal (by rw [c]; exact wts_cap hQ P.he t0 D P.hmu P.h1 P.h2 P.h3) mq sp0 hS
  rw [c] at this
  refine this.mono le_rfl ?_
  unfold epsProj projP
  gcongr
  exact wt_ee hQ P.he _ _ _

/-- with the u0 clause -/
theorem sharp_bound_gen_u (u0 : ℕ) (P : Par (Fintype.card F) η (Fintype.card ι) κ a t0 D D' s0 mm ee τ mu al)
    {Ω : Type} [Fintype Ω] {ξ : Ω → J → K} {φ : Ω → J → R → K} {δm e0 Em}
    (H : SGen F ξ φ D δm e0 Em) (hδ : κ + 2 * t0 ≤ δm + 2) (x : ι → F) (v : ι → R → F)
    (mq : ℕ → ℕ) {sp : ℕ → ℚ} (sp0 : ∀ ρ, 0 ≤ sp ρ)
    (hS : ∀ ρ < t0, SplitAt κ a mq ρ → ∀ T : Finset ι, Tr x T → T.card = κ + mq ρ →
      Pr (fun ω => SpT x v κ T (mq ρ) ρ (ξ ω) (φ ω)) ≤ sp ρ) :
    PinOKu u0 (Fin η → F) ξ φ x v κ a D' s0
      (pinP2 (Fintype.card F) η (Fintype.card ι) κ a t0 D mm ee τ mu al e0 Em mq sp)
      (projP (Fintype.card F) η (Fintype.card ι) κ a t0 D' s0 ee mu al +
        wt0 (Fintype.card ι) (Fintype.card F ^ η) ee 0 (u0 + 1)) := by
  have c : (Fintype.card (Fin η → F) : ℚ) = Fintype.card F ^ η := by simp
  have hQ : (1 : ℚ) ≤ Fintype.card F ^ η := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have := seeded_deep_pin_u x v κ a t0 ξ φ u0 (Fin η → F) s0 H hδ P.hD P.hD' P.ha (classBound_mm x v mm P.hm) P.hmu
    P.hal (by rw [c]; exact wts_cap hQ P.he t0 D P.hmu P.h1 P.h2 P.h3) mq sp0 hS
  rw [c] at this
  refine this.mono le_rfl (add_le_add ?_ (wt_wt0 (by positivity) P.he _ _ _))
  unfold epsProj projP
  gcongr
  exact wt_ee hQ P.he _ _ _
end SampledLists
#print axioms SampledLists.sharp_bound_gen
#print axioms SampledLists.sharp_bound_gen_u
