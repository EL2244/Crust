import Shared.Probability.Basic
/-!
# Rates that are close to their ideal values

The solver has only one instance `ω`, so the rate at which its runs accept depends on `ω`. The rate is
*accurate* if, apart from rare failures, it varies no more than a mean of very many independent runs.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
variable {Ω Ω' Sel ν : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {r : Ω → ℝ} {p ε fail : ℝ}

/-- Up to a mean difference of `fail`, `r` estimates `p` as well as `1 / ε` samples would. -/
def Accurate (ε fail : ℝ) (r : Ω → ℝ) (p : ℝ) : Prop :=
  ∃ r' : Ω → ℝ, (unif Ω).ex (fun ω => |r ω - r' ω|) ≤ fail ∧
    (unif Ω).ex (fun ω => (r' ω - p) ^ 2) ≤ ε * (p * (1 - p))

/-- The instance may be drawn in any way that makes it uniform. -/
theorem Accurate.comp (h : Accurate ε fail r p) (g : Ω' → Ω)
    (uniform : ∀ φ : Ω → ℝ, (unif Ω').ex (fun ω => φ (g ω)) = (unif Ω).ex φ) :
    Accurate ε fail (fun ω => r (g ω)) p := by
  obtain ⟨r', close, variance⟩ := h
  rw [← uniform] at close variance
  exact ⟨fun ω => r' (g ω), close, variance⟩

/-- All selections have accurate rates, for one fixed set of errors. Resampling an error brings the ideal
rate back to `α`, and resampling any other column leaves it as it is. -/
structure AccurateRates (ε fail α : ℝ) (error : ν → Prop) (ideal : Sel → ℝ) (rate : Sel → Ω → ℝ)
    (resampled : Sel → Ω → ν → ℝ) : Prop where
  rate_mem : ∀ σ ω, 0 ≤ rate σ ω ∧ rate σ ω ≤ 1
  resampled_mem : ∀ σ ω j, 0 ≤ resampled σ ω j ∧ resampled σ ω j ≤ 1
  accurate : ∀ σ, Accurate ε fail (rate σ) (ideal σ)
  accurate_error : ∀ σ j, error j → Accurate ε fail (resampled σ · j) α
  accurate_other : ∀ σ j, ¬ error j → Accurate ε fail (resampled σ · j) (ideal σ)

end ShannonKEM.KEM.Solver
