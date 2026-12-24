import Mathlib
import Shared.Probability.Definitions
import Shared.Complexity.Definitions.Bits

/-!
# Planted cliques, planted subhypergraphs and signed counts

`Law α` is a finite probability distribution, and `HasCirc A S` says that a Boolean circuit with at most `S` gates of
fan-in two computes `A`.
-/

noncomputable section

namespace PlantedClique

open Complexity Filter
open scoped BigOperators

/-! ## Planted problems -/

/-- The sets of `k` out of `n` vertices. -/
abbrev Subsets (n k : ℕ) : Type := Set.powersetCard (Fin n) k

/-- A graph on `N` vertices as a circuit reads it, with one bit for each pair of them. -/
abbrev Graph (N : ℕ) : Type := Subsets N 2 → Bool

/-- The random graph in which every two vertices of `K` are joined, and every other edge is present with
probability 1/2. -/
def withClique (N : ℕ) (K : Finset (Fin N)) : Law (Graph N) :=
  Law.pi fun e => if e.1 ⊆ K then Law.pure true else coin (1 / 2)

/-- A uniform set `K` of `k` vertices is drawn, and then an instance from `μ K`. Some circuit of size `S` that reads the
instance outputs `K`, as one bit for each vertex, with probability at least `p`. -/
def Findable {n : ℕ} {V : Type} [Bits V] (μ : Finset (Fin n) → Law V) (k S : ℕ) (p : ℝ) : Prop :=
  ∃ A : V → Fin n → Bool, HasCirc A S ∧ p ≤ 𝔼 K : Subsets n k, (μ K).pr fun G => ∀ v, A G v ↔ v ∈ K.1

/-- **Assumption 1.1.** For every function κ with 1 ≤ κ(N) = o(√N), every constant C and all large N, no circuit of
size N^C finds a planted clique of size κ(N) with probability 0.9. -/
def PlantedCliqueAssumption : Prop :=
  ∀ κ : ℕ → ℕ, (∀ N, 1 ≤ κ N) → (fun N => (κ N : ℝ)) =o[atTop] (fun N => √N) →
    ∀ C : ℕ, ∀ᶠ N in atTop, ¬Findable (withClique N) (κ N) (N ^ C) 0.9

/-- **Definition 10.1.** Each set of `P` vertices receives an independent sign, of mean `θ` inside `K` and of mean 0
elsewhere. The bit `true` is the sign +1. -/
def withDenseSubhypergraph (P n : ℕ) (θ : ℝ) (K : Finset (Fin n)) : Law (Subsets n P → Bool) :=
  Law.pi fun e => if e.1 ⊆ K then coin ((1 + θ) / 2) else coin (1 / 2)

/-! ## Signed counts -/

/-- A bit as a sign. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- **Definition 7.1.** A pattern is a graph on the nodes 0, ..., v in which node 0 is adjacent to all others. -/
structure Pattern (v : ℕ) : Type where
  graph : SimpleGraph (Fin (v + 1))
  universal : graph.IsUniversal 0

open Classical in
/-- The edges of a pattern, each written with its smaller end first. -/
def Pattern.edges {v : ℕ} (H : Pattern v) : Finset (Fin (v + 1) × Fin (v + 1)) := {e | e.1 < e.2 ∧ H.graph.Adj e.1 e.2}

/-- The signed count of a pattern with an `m × m` matrix on each edge. It is a sum over one index for each node,
divided by m^((v+1)/2), which for `v ≥ 1` is its standard deviation on uniform signs. -/
def Pattern.count {v m : ℕ} (H : Pattern v) (z : H.edges → Fin m → Fin m → ℝ) : ℝ :=
  (∑ i : Fin (v + 1) → Fin m, ∏ e : H.edges, z e (i e.1.1) (i e.1.2)) / √((m : ℝ) ^ (v + 1))

/-- **Definition 10.8.** The pattern is `C`-hard at `m`: on matrices of uniform signs, no circuit of size `m ^ C` has
correlation above `1 / m ^ C` with its signed count. The paper's randomized tests are mixtures of such circuits. They
answer 0 or 1 and not a sign, which halves their correlation, so our notion is slightly stricter. -/
def Pattern.IsHard {v : ℕ} (H : Pattern v) (C m : ℕ) : Prop :=
  ∀ f : (H.edges → Fin m → Fin m → Bool) → Bool, HasCirc f (m ^ C) →
    |(unif _).ex fun z => sign (f z) * H.count fun e i j => sign (z e i j)| ≤ 1 / (m : ℝ) ^ C

end PlantedClique
