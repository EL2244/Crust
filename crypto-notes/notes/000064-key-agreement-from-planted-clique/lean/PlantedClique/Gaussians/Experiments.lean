import Shared.Probability.Gaussian.Linear
import Shared.Probability.Measure.Distance
import Shared.Probability.Basic

/-!
# Experiments with real random numbers

`Random α` is short for Mathlib's `ProbabilityMeasure α`. We use it like a `Law`: an experiment is a chain of `bind`s,
and `ex` and `pr` are its means and probabilities. All operations are Mathlib's, under the names that they have for a
`Law`, except that our `bind` and `map` give a probability measure for every function. So an experiment is written down
without proofs, and only the rules for it ask for measurability. This file teaches `fun_prop` to supply these proofs,
from Mathlib's theorems on Markov kernels.
-/

noncomputable section

namespace PlantedClique

open MeasureTheory
open ProbabilityTheory (Kernel IsMarkovKernel)
open scoped ENNReal

/-- A probability distribution, not necessarily of finite support. -/
abbrev Random (α : Type) [MeasurableSpace α] : Type := ProbabilityMeasure α

namespace Random

variable {α β γ ι : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Fintype ι]

/-- The mean of a real function. -/
def ex (μ : Random α) (φ : α → ℝ) : ℝ := ∫ a, φ a ∂μ

/-- The probability of an event. -/
def pr (μ : Random α) (E : α → Prop) : ℝ := μ.toMeasure.real {a | E a}

/-- The distribution that always gives `a`. -/
protected def pure (a : α) : Random α := diracProba a

/-- Two independent samples. -/
def prod (μ : Random α) (ν : Random β) : Random (α × β) := ProbabilityMeasure.prod μ ν

/-- Independent samples, one from each `μ i`. -/
def pi (μ : ι → Random α) : Random (ι → α) := ProbabilityMeasure.pi μ

/-- Independent samples from `μ`. -/
abbrev iid (μ : Random α) (ι : Type) [Fintype ι] : Random (ι → α) := pi fun _ => μ

/-- A measurable family of distributions, as a Markov kernel. -/
def kernel {f : α → Random β} (hf : Measurable f) : Kernel α β := ⟨fun a => f a, measurable_subtype_coe.comp hf⟩

instance {f : α → Random β} (hf : Measurable f) : IsMarkovKernel (kernel hf) := ⟨fun a => (f a).prop⟩

open Classical in
/-- Draw `a` from `μ`, and then draw from `f a`. This is meaningful only if `f` is measurable, and the rules that
compute with it ask for that. -/
protected def bind (μ : Random α) (f : α → Random β) : Random β :=
  if hf : Measurable f then ⟨μ.toMeasure.bind (kernel hf), inferInstance⟩ else f μ.nonempty.some

/-- The distribution of `f a`, for `a` drawn from `μ`. -/
def map (μ : Random α) (f : α → β) : Random β := μ.bind fun a => .pure (f a)

/-! ## The underlying measures -/

theorem ext {μ ν : Random α} (h : μ.toMeasure = ν.toMeasure) : μ = ν := ProbabilityMeasure.toMeasure_injective h

theorem measurable_iff {μ : γ → Random α} : Measurable μ ↔ Measurable fun c => (μ c).toMeasure :=
  ⟨measurable_subtype_coe.comp, fun h => h.subtype_mk (h := fun c => (μ c).prop)⟩

@[fun_prop] theorem measurable_pure {f : γ → α} (hf : Measurable f) : Measurable fun c => Random.pure (f c) :=
  measurable_iff.2 (Measure.measurable_dirac.comp hf)

theorem toMeasure_bind (μ : Random α) {f : α → Random β} (hf : Measurable f := by fun_prop) :
    (μ.bind f).toMeasure = μ.toMeasure.bind fun a => f a := congrArg ProbabilityMeasure.toMeasure (dite_eq_left hf)

theorem toMeasure_bind_apply (μ : Random α) {f : α → Random β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.bind f).toMeasure s = ∫⁻ a, (f a).toMeasure s ∂μ := by
  rw [μ.toMeasure_bind hf, Measure.bind_apply hs (measurable_iff.1 hf).aemeasurable]

theorem lintegral_bind (μ : Random α) {f : α → Random β} (hf : Measurable f) {φ : β → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ b, φ b ∂μ.bind f = ∫⁻ a, ∫⁻ b, φ b ∂f a ∂μ := by
  rw [μ.toMeasure_bind hf, Measure.lintegral_bind (measurable_iff.1 hf).aemeasurable hφ.aemeasurable]

theorem toMeasure_map (μ : Random α) {f : α → β} (hf : Measurable f := by fun_prop) :
    (μ.map f).toMeasure = μ.toMeasure.map f :=
  (μ.toMeasure_bind (measurable_pure hf)).trans (Measure.bind_dirac_eq_map _ hf)

theorem toMeasure_prod (μ : Random α) (ν : Random β) : (μ.prod ν).toMeasure = μ.toMeasure.prod ν := rfl

theorem toMeasure_pi (μ : ι → Random α) : (pi μ).toMeasure = .pi fun i => μ i := rfl

/-! ## Measurability -/

@[fun_prop] theorem measurable_bind {μ : γ → Random α} {f : γ → α → Random β} (hμ : Measurable μ)
    (hf : Measurable fun p : γ × α => f p.1 p.2) : Measurable fun c => (μ c).bind (f c) :=
  measurable_iff.2 <| Measure.measurable_measure.2 fun s hs => by
    simp only [fun c => (μ c).toMeasure_bind_apply (f := f c) (hf.comp measurable_prodMk_left) hs]
    exact ((kernel hf).measurable_coe hs).lintegral_kernel_prod_right' (κ := kernel hμ)

@[fun_prop] theorem measurable_map {μ : γ → Random α} {f : γ → α → β} (hμ : Measurable μ)
    (hf : Measurable fun p : γ × α => f p.1 p.2) : Measurable fun c => (μ c).map (f c) :=
  measurable_bind hμ (measurable_pure hf)

@[fun_prop] theorem measurable_prod {μ : γ → Random α} {ν : γ → Random β} (hμ : Measurable μ) (hν : Measurable ν) :
    Measurable fun c => (μ c).prod (ν c) :=
  measurable_iff.2 (ProbabilityMeasure.measurable_fun_prod.comp (hμ.prodMk hν))

/-- For independent samples it is enough to look at boxes, whose probabilities are products. -/
@[fun_prop] theorem measurable_pi {μ : γ → ι → Random α} (hμ : ∀ i, Measurable fun c => μ c i) :
    Measurable fun c => pi (μ c) := by
  refine measurable_iff.2 (.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi ?_)
  rintro _ ⟨s, hs, rfl⟩
  simp only [toMeasure_pi, Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun i _ => (kernel (hμ i)).measurable_coe (hs i trivial)

@[fun_prop] theorem measurable_ex {μ : γ → Random α} {φ : γ → α → ℝ} (hμ : Measurable μ)
    (hφ : Measurable fun p : γ × α => φ p.1 p.2) : Measurable fun c => (μ c).ex (φ c) :=
  (hφ.stronglyMeasurable.integral_kernel_prod_right' (κ := kernel hμ)).measurable

@[fun_prop] theorem measurable_pr {μ : γ → Random α} {E : γ → α → Prop} (hμ : Measurable μ)
    (hE : Measurable fun p : γ × α => E p.1 p.2) : Measurable fun c => (μ c).pr (E c) :=
  ((kernel hμ).measurable_kernel_prodMk_left hE.setOf).ennreal_toReal

@[fun_prop] theorem measurable_law_ex {Ω : Type} (μ : Law Ω) {φ : γ → Ω → ℝ} (hφ : ∀ ω, Measurable fun c => φ c ω) :
    Measurable fun c => μ.ex (φ c) := by
  simp only [Law.ex_eq_sum_support]
  fun_prop

end Random

/-! ## Gaussians and spheres -/

variable (I J : Type) [Fintype I] [Fintype J]

/-- Independent standard Gaussians. -/
def gaussian : Random (I → ℝ) := ⟨stdGaussian I, inferInstance⟩

/-- A matrix of independent standard Gaussians. -/
def gaussianMatrix : Random (Matrix I J ℝ) := (gaussian (I × J)).map fun g => .of fun i j => g (i, j)

/-- A uniform unit vector. -/
def sphere : Random (I → ℝ) := ⟨uniformSphere I, inferInstance⟩

@[simp] theorem toMeasure_gaussian : (gaussian I).toMeasure = stdGaussian I := rfl

/-- So the tactic `integrable_by_growth` applies to functions of Gaussians. -/
instance : HasExpMoments (gaussian I).toMeasure := hasExpMoments_stdGaussian

end PlantedClique
