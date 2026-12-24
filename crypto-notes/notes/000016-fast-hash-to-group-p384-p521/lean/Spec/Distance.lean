import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Distributions on finite types -/
namespace HashToGroup

variable {α β Ω : Type}

noncomputable abbrev uniform (α : Type) [Fintype α] [Nonempty α] : PMF α := PMF.uniformOfFintype α

/-- Statistical distance. -/
noncomputable def distance [Fintype α] (μ ν : PMF α) : ℝ := (∑ a, |(μ a).toReal - (ν a).toReal|) / 2

/-- The distance of f(a), for uniform a, from uniform. -/
noncomputable def bias [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α → β) : ℝ :=
  distance ((uniform α).map f) (uniform β)

/-- The number of preimages. -/
noncomputable def preimages (f : α → β) (y : β) : ℕ := {a | f a = y}.ncard

/-- The number of pairs of inputs with the same output. -/
noncomputable def collisions (f : α → β) : ℕ := {c : α × α | f c.1 = f c.2}.ncard

/-- The probability that a try is accepted. -/
noncomputable def success [Fintype Ω] [Nonempty Ω] (attempt : Ω → Option α) : ℝ :=
  ((uniform Ω).map (fun ω => (attempt ω).isSome) true).toReal

/-- Accepted coins correspond one to one to the elements of S. -/
def Exact (attempt : Ω → Option α) (S : Set α) : Prop :=
  (∀ ω a, attempt ω = some a → a ∈ S) ∧ ∀ a ∈ S, ∃! ω, attempt ω = some a

/-- The distance of the output of an inverse on a uniform target from uniform. Failure is a further outcome. -/
noncomputable def inverseBias [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype Ω] [Nonempty Ω]
    (invert : β → Ω → Option α) : ℝ :=
  distance ((uniform (β × Ω)).map fun c => invert c.1 c.2) ((uniform α).map some)

/-- The distance of an output from the uniform law on a set. Failure is a further outcome. -/
noncomputable def biasOn [Fintype α] [Fintype Ω] [Nonempty Ω] (invert : Ω → Option α) (S : Set α) : ℝ :=
  (∑ o, |((uniform Ω).map invert o).toReal - o.elim 0 (S.indicator fun _ => 1 / (S.ncard : ℝ))|) / 2

end HashToGroup
