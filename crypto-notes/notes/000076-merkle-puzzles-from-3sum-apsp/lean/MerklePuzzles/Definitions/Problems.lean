import MerklePuzzles.Definitions.Algorithms

/-!
# The worst-case problems

The constant `c` bounds the size of the numbers in an instance. The theorems hold for every `c`.
-/

noncomputable section
namespace MerklePuzzles

/-- A computational problem at one length. -/
structure Problem where
  (Input Output : Type)
  [input : Written Input]
  [output : Written Output]
  /-- The inputs on which an algorithm has to work. -/
  valid : Input → Prop := fun _ => True
  correct : Input → Output → Prop

attribute [instance] Problem.input Problem.output

/-- On every valid input, the whole output of `A` is correct with probability at least 2/3. -/
def Problem.SolvedBy (P : Problem) (A : P.Input → Law P.Output) : Prop :=
  ∀ x, P.valid x → 2 / 3 ≤ (A x).pr (P.correct x)

/-- A circuit with at most `S` gates and no coins writes a correct output for every valid input. -/
def Problem.SolvedWithoutCoins (P : Problem) (S : ℝ) : Prop :=
  ∃ C, Complexity.HasCirc C ⌊S⌋₊ ∧ ∀ x, P.valid x → ∃ y, C (wires x) = wires y ∧ P.correct x y

/-- The problem of deciding whether `yes` holds. -/
abbrev Problem.decide {X : Type} [Written X] (yes : X → Prop) : Problem :=
  { Input := X, Output := Bool, correct x b := b = true ↔ yes x }

/-! ## Sums -/

/-- Given three lists of `N` integers, is there one in each such that the three add up to zero? -/
def threeSum (c N : ℕ) : Problem := .decide fun v : Fin 3 → Fin N → Bounded (N ^ c) =>
  ∃ i j k, (v 0 i + v 1 j + v 2 k : ℤ) = 0

/-- The same question for strings of `c ⌈log N⌉` bits, with XOR as the sum. -/
def threeXor (c N : ℕ) : Problem := .decide fun v : Fin 3 → Fin N → BitString (c * Nat.clog 2 N) =>
  ∃ i j k, ∀ l, (v 0 i l ^^ v 1 j l ^^ v 2 k l) = false

/-! ## Cliques and shortest paths -/

/-- A sum over all pairs `u < v`. -/
def pairSum {k : ℕ} (f : Fin k → Fin k → ℤ) : ℤ := ∑ u, ∑ v, if u < v then f u v else 0

/-- Weights on the complete graph with `k` parts of `n` vertices. For `p < p'`, the edge between the vertex `u` of the
part `p` and the vertex `v` of the part `p'` has the weight `w p p' u v`. -/
abbrev Weights (k n W : ℕ) : Type := Fin k → Fin k → Fin n → Fin n → Bounded W

/-- The total weight of the clique that has the vertex `v p` in each part `p`. -/
def cliqueWeight {k n W : ℕ} (w : Weights k n W) (v : Fin k → Fin n) : ℤ := pairSum fun p p' => w p p' (v p) (v p')

/-- Is there a `k`-clique of weight zero? -/
def zeroWeightClique (k c n : ℕ) : Problem := .decide fun w : Weights k n (n ^ c) => ∃ v, cliqueWeight w v = 0

/-- Which edges between the first two parts lie in a triangle of weight zero? -/
def allEdgesTriangle (c n : ℕ) : Problem where
  Input := Weights 3 n (n ^ c)
  Output := Fin n → Fin n → Bool
  correct w answer := ∀ u v, answer u v = true ↔ ∃ z, cliqueWeight w ![u, v, z] = 0

/-- Given two matrices `Y` and `Y'`, find the least of the sums `Y u z + Y' z v` for each `u` and `v`. -/
def minPlusProduct (c n : ℕ) : Problem where
  Input := (Fin n → Fin n → Bounded (n ^ c)) × (Fin n → Fin n → Bounded (n ^ c))
  Output := Fin n → Fin n → Bounded (2 * n ^ c)
  correct Y Z := ∀ u v, IsLeast (Set.range fun z => (Y.1 u z + Y.2 z v : ℤ)) (Z u v)

/-- A weighted directed graph: `G u v` is the weight of the edge from `u` to `v`, if there is one. -/
abbrev WeightedDigraph (n W : ℕ) : Type := Fin n → Fin n → Option (Bounded W)

/-- `Walk G u v d`: some walk from `u` to `v` has total weight `d`. -/
inductive Walk {n W : ℕ} (G : WeightedDigraph n W) (u : Fin n) : Fin n → ℤ → Prop
  | nil : Walk G u u 0
  | step {z v : Fin n} {d : ℤ} {w : Bounded W} : Walk G u z d → G z v = some w → Walk G u v (d + w)

/-- All-pairs shortest paths, in a graph without negative cycles. An infinite distance is reported as `none`. -/
def shortestPaths (c n : ℕ) : Problem where
  Input := WeightedDigraph n (n ^ c)
  Output := Fin n → Fin n → Option (Bounded (n * n ^ c))
  valid G := ∀ u d, Walk G u u d → 0 ≤ d
  correct G distance := ∀ u v, match distance u v with
    | some d => IsLeast {d' | Walk G u v d'} d
    | none => ∀ d', ¬ Walk G u v d'

/-! ## Cuts and constraints on two Boolean variables -/

/-- Integers of `N ^ c` bits. -/
abbrev Long (c N : ℕ) : Type := Bounded (2 ^ N ^ c)

/-- The weight of the assignment `x`, when the variables `u < v` contribute `f u v (x u) (x v)`. -/
def cspWeight (c N : ℕ) (f : Fin N → Fin N → Fin 2 → Fin 2 → Long c N) (x : Fin N → Fin 2) : ℤ :=
  pairSum fun u v => f u v (x u) (x v)

/-- The weight of the edges that cross the cut `x`. -/
def cutWeight (c N : ℕ) (w : Fin N → Fin N → Long c N) (x : Fin N → Fin 2) : ℤ :=
  pairSum fun u v => if x u ≠ x v then w u v else 0

/-- Given an instance and a target, does some assignment have exactly this weight? -/
def exactWeight (c N : ℕ) {X : Type} [Written X] (weight : X → (Fin N → Fin 2) → ℤ) : Problem :=
  .decide fun p : X × Long c N => ∃ x, weight p.1 x = p.2

/-- What is the largest weight of an assignment? -/
def maxWeight (c N : ℕ) {X : Type} [Written X] (weight : X → (Fin N → Fin 2) → ℤ) : Problem where
  Input := X
  Output := Bounded (N * N * 2 ^ N ^ c)
  correct f m := IsGreatest (Set.range (weight f)) m

def exactWeightCSP (c N : ℕ) : Problem := exactWeight c N (cspWeight c N)
def maxWeightCSP (c N : ℕ) : Problem := maxWeight c N (cspWeight c N)
def exactWeightCut (c N : ℕ) : Problem := exactWeight c N (cutWeight c N)
def maxCut (c N : ℕ) : Problem := maxWeight c N (cutWeight c N)

end MerklePuzzles
