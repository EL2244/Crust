import Mathlib
import Shared.ProofSystems.Resolution
import Shared.ProofSystems.ParityResolution
import Shared.ProofSystems.RandomCNF
/-!
# Definitions

CNFs, resolution, resolution over parities (Res(⊕)) and random CNFs are defined in `Shared.ProofSystems`. A refutation
is a list of lines, each of which may be used any number of times, and its size is the length of the list. This file has
the few further terms that the statements use.
-/
noncomputable section
namespace DenseCNF
open ProofSystems Filter Topology
variable {V : Type}

/-! ## Size -/

/-- Every Res(⊕) refutation of `Φ`, whatever its shape or depth, has at least `S` lines. -/
def NeedsSize (Φ : List (LinearClause V)) (S : ℝ) : Prop :=
  ∀ lines, ParityResolution.Refutation Φ lines → S ≤ lines.length

/-- Every resolution refutation of `Φ` has at least `S` lines. -/
def NeedsResolutionSize (Φ : CNF V) (S : ℝ) : Prop :=
  ∀ lines, Resolution.Refutation Φ lines → S ≤ lines.length

/-- `Φ` has a Res(⊕) refutation with at most `S` lines. -/
def HasRefutation (Φ : List (LinearClause V)) (S : ℝ) : Prop :=
  ∃ lines, ParityResolution.Refutation Φ lines ∧ lines.length ≤ S

/-- `Φ` has a resolution refutation with at most `S` lines. -/
def HasResolutionRefutation (Φ : CNF V) (S : ℝ) : Prop :=
  ∃ lines, Resolution.Refutation Φ lines ∧ lines.length ≤ S

/-- The lines form a tree of resolution steps, listed from its root, so that no line is used more than once.
Weakening is part of each step. -/
inductive TreeLike (Φ : CNF V) : List (Clause V) → Prop
  | leaf {C} : Resolution.Infers Φ [] C → TreeLike Φ [C]
  | node {A B C left right} : Resolution.Infers Φ [A, B] C → TreeLike Φ (A :: left) → TreeLike Φ (B :: right) →
      TreeLike Φ (C :: (A :: left ++ B :: right))

/-- `Φ` has a tree-like resolution refutation with at most `S` lines. -/
def HasTreeLikeRefutation (Φ : CNF V) (S : ℝ) : Prop :=
  ∃ lines, Resolution.Refutation Φ lines ∧ TreeLike Φ lines ∧ lines.length ≤ S

/-! ## Random formulas -/

/-- With probability `1 - o(1)`, a random `k`-CNF with `n` variables and `m n` clauses has the property `P n`. -/
def AlmostAll (k : ℕ) (m : ℕ → ℕ) (P : ∀ n, CNF (Fin n) → Prop) : Prop :=
  Tendsto (fun n => RandomCNF.prob n k (m n) (P n)) atTop (𝓝 1)

/-- The paper's `t`, which measures how far `m` clauses fall short of `n ^ (k - 1)`. For `k = 3` it is `n² / m`. -/
def sparsity (k n m : ℕ) : ℝ := ((n : ℝ) ^ (k - 1) / m) ^ (1 / (k - 2) : ℝ)

/-! ## Rank -/

/-- The sum of the variables `vs`, as a vector of coefficients modulo 2. -/
def form [DecidableEq V] (vs : List V) : V → ZMod 2 := fun v => vs.count v

/-- The space spanned by the left sides of the equations of `C`. -/
def span [DecidableEq V] (C : LinearClause V) : Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ e ∈ C, form e.1 = f}

/-- The number of linearly independent left sides in the clauses of `R`, taken together. -/
def rank [DecidableEq V] (R : List (LinearClause V)) : ℕ := Module.finrank (ZMod 2) (span R.flatten)

/-! ## Formulas that are not random -/

/-- The majority of five bits. -/
def majority (bits : Fin 5 → Bool) : Bool := 3 ≤ (List.ofFn bits).count true

/-- `Φ` is `F ∘ Maj₅`: each variable `v` of `F` is replaced by the majority of the bits `(v, 0), …, (v, 4)`, and each
resulting constraint is written as a CNF in any way. -/
def IsLift (F : CNF V) (Φ : CNF (V × Fin 5)) : Prop :=
  ∃ write : Clause V → CNF (V × Fin 5), Φ = F.flatMap write ∧
    ∀ C ∈ F, ∀ x, (write C).Holds x ↔ C.Holds fun v => majority fun i => x (v, i)

/-- The pigeon `i`, whose hole has the binary digits `(i, 0), …, (i, ℓ - 1)`, is not in this hole. -/
def notIn {m : ℕ} (ℓ : ℕ) (i : Fin m) (hole : ℕ) : Clause (Fin m × Fin ℓ) :=
  (List.finRange ℓ).map fun t => ((i, t), !hole.testBit t)

/-- The binary pigeonhole principle: no two of `m` pigeons are in the same one of `2 ^ ℓ` holes. -/
def binaryPigeonhole (m ℓ : ℕ) : CNF (Fin m × Fin ℓ) :=
  (List.finRange m).flatMap fun i => ((List.finRange m).filter (i < ·)).flatMap fun j =>
    (List.range (2 ^ ℓ)).map fun hole => notIn ℓ i hole ++ notIn ℓ j hole

end DenseCNF
