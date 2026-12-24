import Shared.Probability.Entropy.Definitions

/-!
# Almost uniform variables, and seeded extractors
-/

noncomputable section

variable {Ω α σ β ζ : Type*} [Finite σ] [Nonempty σ] [Finite β] [Nonempty β]

/-- The random variable `A` is `ε`-close to uniform given `Z`: the pair `(A, Z)` is within statistical distance `ε`
of `(U, Z)`, where `U` is uniform and independent of `Z`. -/
def Law.UniformGiven (μ : Law Ω) (A : Ω → β) (Z : Ω → ζ) (ε : ℝ) : Prop :=
  Close ε (μ.map fun ω => (A ω, Z ω)) ((unif β).prod (μ.map Z))

/-- A strong `(k, ε)`-extractor: for every source of min-entropy `k` and an independent uniform seed, the output is
`ε`-close to uniform given the seed. It asks nothing if `2 ^ k` exceeds the number of elements of `α`. -/
def IsStrongExtractor (Ext : α → σ → β) (k ε : ℝ) : Prop :=
  ∀ X : Law α, X.HasMinEntropy k → (X.prod (unif σ)).UniformGiven (fun (x, s) => Ext x s) (fun (_, s) => s) ε
