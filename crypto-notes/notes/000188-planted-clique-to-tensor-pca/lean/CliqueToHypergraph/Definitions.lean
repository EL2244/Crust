import Mathlib
import Shared.Probability.Gaussian.Definitions
import Shared.Complexity.Definitions.Bits

/-!
# The three planted problems

Planted clique, planted dense subhypergraph and tensor PCA, and what it means for a circuit to solve each.

From the shared library: a `Law` is a probability distribution with finite support, with probabilities `pr` and means
`ex`, and `HasCirc f W` says that a Boolean circuit with at most `W` gates of fan-in two computes `f`.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Filter

/-! ## Finding a hidden set -/

/-- A uniformly random set of `s` among `n` vertices, for `s ≤ n`. -/
def uniformSubset (n s : ℕ) : Law (Finset (Fin n)) := (unif (Finset (Fin n))).cond fun S => S.card = s

/-- Draw a uniform set `S` of `s` vertices, and then an input from `hide S`. Some circuit of size `W`, with one output
bit for each vertex, outputs exactly `S` with probability at least `p`. -/
def Findable {Input : Type} [Bits Input] (n s : ℕ) (hide : Finset (Fin n) → Law Input) (W : ℕ) (p : ℝ) : Prop :=
  ∃ find : Input → Fin n → Bool, HasCirc find W ∧
    p ≤ (uniformSubset n s).ex fun S => (hide S).pr fun x => ∀ v, find x v ↔ v ∈ S

/-! ## Planted clique -/

/-- A set of `P` among `n` vertices. -/
abbrev Edge (P n : ℕ) : Type := Set.powersetCard (Fin n) P

/-- A hypergraph as a circuit reads it, with one bit for each set of `P` vertices. The bit `true`, or the sign +1,
stands for a hyperedge. -/
abbrev Hypergraph (P n : ℕ) := Edge P n → Bool

/-- A graph has one bit for each pair of vertices. -/
abbrev Graph (N : ℕ) := Hypergraph 2 N

/-- A uniformly random graph, in which every two vertices of `X` have then been joined. -/
def withClique {N : ℕ} (X : Finset (Fin N)) : Law (Graph N) :=
  (unif (Graph N)).map fun G e => G e || e.1 ⊆ X

/-- For all large `N`, no circuit of polynomial size finds a planted clique of size `κ N` with probability 0.9. -/
def CliquesAreHard (κ : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∀ᶠ N in atTop, ¬ Findable N (κ N) withClique (N ^ C) 0.9

/-- **Assumption 1.1.** Planted cliques of every size `o(√N)` are hard to find. -/
def PlantedCliqueAssumption : Prop :=
  ∀ κ : ℕ → ℕ, (∀ N, 1 ≤ κ N) → ((fun N => (κ N : ℝ)) =o[atTop] fun N => √N) → CliquesAreHard κ

/-! ## Planted dense subhypergraph (Definition 1.4) -/

/-- A random sign of mean `m ∈ [-1, 1]`. -/
def randomSign (m : ℝ) : Law Bool := coin ((1 + m) / 2)

/-- Each set of `P` vertices receives an independent sign, of mean `θ` inside `S` and of mean 0 elsewhere. -/
def withDenseSubhypergraph {n : ℕ} (P : ℕ) (θ : ℝ) (S : Finset (Fin n)) : Law (Hypergraph P n) :=
  Law.pi fun e => randomSign (if e.1 ⊆ S then θ else 0)

/-! ## Tensor PCA (Definition 1.2) -/

/-- An array of order `P` and dimension `n`. -/
abbrev Tensor (P n : ℕ) (Entry : Type) := (Fin P → Fin n) → Entry

/-- The tensor `strength · x ⊗ ⋯ ⊗ x + noise`. -/
def spiked {P n : ℕ} (strength : ℝ) (x : Fin n → ℝ) (noise : Tensor P n ℝ) : Tensor P n ℝ :=
  fun I => strength * (∏ l, x (I l)) + noise I

/-- A number in binary: a bit that says whether it is negative, and `W` digits on each side of the point. -/
abbrev Numeral (W : ℕ) := Bool × (Fin (2 * W) → Bool)

/-- The sign and the digits of a real number. Digit `j` has the place value `2 ^ j / 2 ^ W`. -/
def Numeral.of (W : ℕ) (t : ℝ) : Numeral W := (t < 0, fun j => ⌊|t| * 2 ^ W⌋₊.testBit j)

/-- The number that a numeral stands for. -/
def Numeral.value {W : ℕ} (b : Numeral W) : ℝ :=
  (if b.1 then -1 else 1) * ∑ j, if b.2 j then 2 ^ j.val / 2 ^ W else 0

/-- The vector `z` is an acceptable answer when the signal is the unit vector `x`. The norm is Euclidean. -/
def Overlaps {n : ℕ} (x z : Fin n → ℝ) : Prop := z ≠ 0 ∧ 0.9 * ‖WithLp.toLp 2 z‖ ≤ |x ⬝ᵥ z|

/-- Draw a uniform unit vector `x` and a tensor of independent standard Gaussians. Some circuit of size `W`, which reads
the spiked tensor and writes a vector in binary, finds an acceptable answer with probability at least `p`. -/
def PcaSolvable (P n : ℕ) (strength : ℝ) (W : ℕ) (p : ℝ) : Prop :=
  ∃ solve : Tensor P n (Numeral W) → Fin n → Numeral W, HasCirc solve W ∧
    p ≤ ((uniformSphere (Fin n)).prod (stdGaussian (Fin P → Fin n))).real
      {(x, noise) | Overlaps x fun v => (solve (fun I => .of W (spiked strength x noise I)) v).value}

end CliqueToHypergraph
