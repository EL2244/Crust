import EssentialCovers.Definitions
import Shared.ProofSystems.Expansion

/-!
# What is proved

The statements come in the order of the paper. Nothing is assumed: the theorems of the companion note 000214 are imported with their
proofs. The paper works over `ℝ`, and remarks that any field of characteristic zero would do. Most statements here allow any field
in which their proof works.
-/

open Finset

namespace EssentialCovers

/-! ## Section 1: the smallest essential cover -/

/-- **Theorem 1.1.** For `n ≥ 1`, the least size of an essential cover of `{0, 1}ⁿ` is `⌈n/2⌉ + 1`. -/
def SmallestCover : Prop :=
  ∀ n ≥ 1, IsLeast {m | ∃ C : Finset (Equation ℝ n), IsEssentialCover C ∧ #C = m} (⌈(n : ℚ) / 2⌉₊ + 1)

/-- The same theorem, with hyperplanes as affine subspaces. -/
def SmallestArrangement : Prop :=
  ∀ n ≥ 1, IsLeast {m | ∃ 𝓗 : Finset (AffineSubspace ℝ (Fin n → ℝ)), IsEssentialArrangement 𝓗 ∧ #𝓗 = m} (⌈(n : ℚ) / 2⌉₊ + 1)

/-- The same theorem, with the three conditions written out for `m` equations `a j ⬝ᵥ y = b j`: every vertex satisfies one of them,
each has a vertex that satisfies it alone, and every variable has a nonzero coefficient. -/
def SmallestSystem : Prop :=
  ∀ n ≥ 1, IsLeast {m | ∃ (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ), (∀ y ∈ cube ℝ n, ∃ j, a j ⬝ᵥ y = b j) ∧
    (∀ j, ∃ y ∈ cube ℝ n, ∀ l, a l ⬝ᵥ y = b l ↔ l = j) ∧ ∀ i, ∃ j, a j i ≠ 0} (⌈(n : ℚ) / 2⌉₊ + 1)

/-- **The upper bound.** The construction of Linial and Radhakrishnan is an essential cover of that size, over any field. -/
def PairingIsEssential : Prop :=
  ∀ (K : Type) [Field K], ∀ n ≥ 1, IsEssentialCover (pairing K n) ∧ #(pairing K n) = ⌈(n : ℚ) / 2⌉₊ + 1

/-! ## Section 2: a crowded set grows until it is the whole cover -/

/-- **Lemma 2.1.** In characteristic zero, every cover of a cube contains a crowded set. Equations may be constant, and the cube
may be a point. -/
def CoverHasCrowdedSet : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (C : Finset (Equation K n)), IsCover C → ∃ J ⊆ C, J.Nonempty ∧ Crowded J

/-- **The lower bound.** In characteristic zero, if `m` equations cover a cube with no redundancy, then they involve at most
`2m - 2` variables. -/
def IrredundantCoverIsCrowded : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (C : Finset (Equation K n)), IsCover C → (∀ D ⊂ C, ¬ IsCover D) → Crowded C

/-- **The bound of Sauermann and Xu.** The lower bound also holds if, for each vertex and each variable, some equation holds
at the vertex and involves the variable. Equations may be redundant. -/
def NondegenerateCover : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], ∀ n ≥ 1, ∀ C : Finset (Equation K n),
    (∀ y ∈ cube K n, ∀ i, ∃ e ∈ C, e.Holds y ∧ e.coeff i ≠ 0) → ⌈(n : ℚ) / 2⌉₊ + 1 ≤ #C

/-! ## Section 3: why two variables for each hyperplane -/

open ProofSystems in
/-- **Tarsi's lemma.** If a list of clauses cannot be satisfied, but every proper sublist can, then it has more clauses than
variables. A `CNF` is a list of clauses (`Shared.ProofSystems.CNF`), and `Φ.vars` is the set of variables that occur in them. -/
def Tarsi : Prop :=
  ∀ (V : Type) [DecidableEq V] (Φ : CNF V),
    ¬ Φ.Satisfiable → (∀ Ψ : CNF V, Ψ.Sublist Φ → Ψ ≠ Φ → Ψ.Satisfiable) → #Φ.vars < Φ.length

/-- The equations cover the cube exactly when their product is zero at every vertex. -/
def CoverIffProductVanishes : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (C : Finset (Equation K n)), IsCover C ↔ ∀ y ∈ cube K n, MvPolynomial.eval y (product C) = 0

/-- If even one term with `m` different variables survives in the product of `m` equations, then some vertex is uncovered. -/
def SurvivingTermSuffices : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (C : Finset (Equation K n)) (v : C ↪ Fin n), Survives C v → ∃ y ∈ cube K n, ∀ e ∈ C, ¬ e.Holds y

/-- If no coefficient is negative, then every term with a different variable from each equation survives. -/
def NoCancellation : Prop :=
  ∀ (n : ℕ) (C : Finset (Equation ℝ n)), (∀ e ∈ C, ∀ i, 0 ≤ e.coeff i) → ∀ v, IsMatching C v → Survives C v

/-- **Saxton's theorem.** The least size of an essential cover with no negative coefficient is `n + 1`. -/
def Saxton : Prop :=
  ∀ n ≥ 1, IsLeast {m | ∃ C : Finset (Equation ℝ n), IsEssentialCover C ∧ (∀ e ∈ C, ∀ i, 0 ≤ e.coeff i) ∧ #C = m} (n + 1)

/-- **The limit of what cancellation can do.** In characteristic zero, when no set of equations is crowded, some term with a
different variable from each equation survives. -/
def TermSurvivesUnlessCrowded : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (C : Finset (Equation K n)), (∀ J ⊆ C, ¬ Crowded J) →
    ∃ v, IsMatching C v ∧ Survives C v

/-- Theorem 1.1 holds over every field of characteristic zero. -/
def CharacteristicZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    ∀ n ≥ 1, IsLeast {m | ∃ C : Finset (Equation K n), IsEssentialCover C ∧ #C = m} (⌈(n : ℚ) / 2⌉₊ + 1)

/-- It fails modulo a prime `p`: the `p` equations `y 0 + ⋯ + y (n - 1) = c` are an essential cover for every `n ≥ p - 1`.
That is fewer than `⌈n/2⌉ + 1` once `n ≥ 2p - 1`. -/
def ModuloPrimes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ n ≥ p - 1,
    let C : Finset (Equation (ZMod p) n) := univ.image sumEquation
    IsEssentialCover C ∧ #C = p

end EssentialCovers
