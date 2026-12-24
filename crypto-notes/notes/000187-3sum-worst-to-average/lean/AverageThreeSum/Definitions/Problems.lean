import AverageThreeSum.Definitions.Algorithms

/-! # The problems, in the worst case and on random inputs -/

noncomputable section
namespace AverageThreeSum
open scoped BigOperators

/-! ## Lists and graphs -/

/-- Three different positions of a list, in increasing order. -/
abbrev Triple (n : ℕ) : Type := {I : Fin 3 → Fin n // I 0 < I 1 ∧ I 1 < I 2}

/-- The sum of the three entries of the list `h` at `I`. -/
def tripleSum (Γ : Type) [AddCommGroup Γ] (n : ℕ) (h : Fin n → Γ) (I : Triple n) : Γ := ∑ t, h (I.val t)

/-- The same for a list of integers in `[-W, W]`. -/
def integerSum (W n : ℕ) (h : Fin n → Bounded W) : Triple n → ℤ := tripleSum ℤ n fun u => h u

/-- The pairs of parts of a graph with `k` parts. -/
abbrev Pair (k : ℕ) : Type := {p : Fin k × Fin k // p.1 < p.2}

instance {k : ℕ} {X : Type} [Written X] : Written (Pair k → X) :=
  ⟨_, fun w => write fun p p' : Fin k => if h : p < p' then some (w ⟨(p, p'), h⟩) else none⟩

/-- The complete graph with `k` parts of `n` vertices has a matrix of weights for each pair of parts. This is the weight
of the clique with the vertex `j p` in the part `p`. -/
def cliqueWeight (Γ : Type) [AddCommGroup Γ] (k n : ℕ) (w : Pair k → Fin n → Fin n → Γ) (j : Fin k → Fin n) : Γ :=
  ∑ p : Pair k, w p (j p.val.1) (j p.val.2)

/-- The same for integer weights in `[-W, W]`. -/
def integerWeight (W k n : ℕ) (w : Pair k → Fin n → Fin n → Bounded W) : (Fin k → Fin n) → ℤ :=
  cliqueWeight ℤ k n fun p u v => w p u v

/-! ## The worst case (Definition 5.1 and Section 7)

The constant `c` bounds the size of the numbers in an instance. The theorems hold for every `c`. -/

/-- Success is the least probability, over all inputs, that the whole output is correct. -/
abbrev worstCase {X Y : Type} [Written X] [Written Y] (correct : X → Y → Prop) : Problem where
  Input := X
  Output := Y
  success A := ⨅ x, (A x).pr (correct x)

abbrev decision {X : Type} [Written X] (yes : X → Prop) : Problem := worstCase fun x (answer : Bool) => answer ↔ yes x

/-- Do three entries of a list of integers add up to zero? -/
abbrev threeSum (c N : ℕ) : Problem := decision fun v => ∃ I, integerSum (N ^ c) N v I = 0

/-- The version with three lists, each of which contributes one entry. -/
abbrev threeListSum (c N : ℕ) : Problem := decision fun v : Fin 3 → Fin N → Bounded (N ^ c) =>
  ∃ i j k, (v 0 i + v 1 j + v 2 k : ℤ) = 0

/-- Do three entries of a list of bit vectors add up to zero? -/
abbrev threeXor (c N : ℕ) : Problem := decision fun v => ∃ I, tripleSum (Fin (c * Nat.clog 2 N) → ZMod 2) N v I = 0

abbrev threeListXor (c N : ℕ) : Problem := decision fun v : Fin 3 → Fin N → Fin (c * Nat.clog 2 N) → ZMod 2 =>
  ∃ i j k, v 0 i + v 1 j + v 2 k = 0

/-- Is there a `k`-clique of weight zero? -/
abbrev zeroWeightClique (k c N : ℕ) : Problem := decision fun w => ∃ j, integerWeight (N ^ c) k N w j = 0

/-- Which edges between the first two parts lie in a triangle of weight zero? -/
abbrev allEdgesTriangle (c N : ℕ) : Problem := worstCase fun w (answer : Fin N → Fin N → Bool) =>
  ∀ u v, answer u v ↔ ∃ z, integerWeight (N ^ c) 3 N w ![u, v, z] = 0

/-- A weighted directed graph: `G u v` is the weight of the edge from `u` to `v`, if there is one. -/
abbrev WeightedDigraph (W N : ℕ) : Type := Fin N → Fin N → Option (Bounded W)

/-- `Walk G u v d`: some walk from `u` to `v` has total weight `d`. -/
inductive Walk {W N : ℕ} (G : WeightedDigraph W N) (u : Fin N) : Fin N → ℤ → Prop
  | nil : Walk G u u 0
  | step {z v : Fin N} {d : ℤ} {w : Bounded W} : Walk G u z d → G z v = some w → Walk G u v (d + w)

/-- All-pairs shortest paths, in a graph without negative cycles. An infinite distance is reported as `none`. -/
abbrev shortestPaths (c N : ℕ) : Problem :=
  worstCase fun (G : WeightedDigraph (N ^ c) N) (distance : Fin N → Fin N → Option (Bounded (N * N ^ c))) =>
    (∀ u d, Walk G u u d → 0 ≤ d) → ∀ u v, match distance u v with
      | some d => IsLeast {d' | Walk G u v d'} d
      | none => ∀ d', ¬ Walk G u v d'

/-! ## Random inputs (Definitions 5.2 and 7.1, Remarks 6.10 and 7.4)

The definitions serve for lists and for graphs. An instance `h` gives each triple or clique `j` a sum, and `j` is a
*solution* if `sum h j = 0`. A search may give up, by answering `none`. Mathlib's `𝔼 j` is the mean over all `j`. -/

variable {X J Γ : Type} [Finite X] [Nonempty X] [Written X] [Fintype J] [Written J] [Zero Γ] (sum : X → J → Γ)

/-- An instance that is uniform subject to `j` being a solution. -/
def planted (j : J) : Law X := (unif X).cond fun h => sum h j = 0

/-- The probability that `A` outputs some solution, when the instance is drawn from `μ`. -/
def findsSolution (μ : Law X) (A : X → Law (Option J)) : ℝ :=
  μ.ex fun h => (A h).pr fun answer => ∃ j ∈ answer, sum h j = 0

/-- Non-planted search: find a solution in a uniform instance. -/
abbrev search : Problem where
  Input := X
  Output := Option J
  success A := findsSolution sum (unif X) A

/-- Find the solution in a uniform instance that has exactly one. -/
abbrev uniqueSearch : Problem where
  Input := X
  Output := Option J
  success A := findsSolution sum ((unif X).cond fun h => ∃! j, sum h j = 0) A

/-- Find any solution in a planted instance. -/
abbrev plantedSearch : Problem where
  Input := X
  Output := Option J
  success A := 𝔼 j, findsSolution sum (planted sum j) A

/-- Find the very solution that was planted. -/
abbrev plantedRecovery : Problem where
  Input := X
  Output := Option J
  success A := 𝔼 j, ((planted sum j).bind A).pr (· = some j)

/-- Tell a planted instance from a uniform one. -/
abbrev plantedDecision : Problem where
  Input := X
  Output := Bool
  success A := (𝔼 j, ((planted sum j).bind A).pr (· = true)) - ((unif X).bind A).pr (· = true)

variable [Written Γ] [Finite Γ]

/-- Given a uniform instance and the sum of a uniform `j`, list at most `length` guesses, among them `j`. -/
abbrev searchWithTarget (length : ℕ) : Problem where
  Input := X × Γ
  Output := Fin length → Option J
  success A := 𝔼 j, (unif X).ex fun h => (A (h, sum h j)).pr fun list => ∃ i, list i = some j

/-- Given a uniform instance, tell the sum of a uniform `j` from a uniform element. -/
abbrev decisionWithTarget : Problem where
  Input := X × Γ
  Output := Bool
  success A :=
    (𝔼 j, (unif X).ex fun h => (A (h, sum h j)).pr (· = true)) - ((unif (X × Γ)).bind A).pr (· = true)

end AverageThreeSum
