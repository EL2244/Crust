import ShallowCiphers.Definitions
import ThreeXors.Paper.StatementsInFull

/-! # The generalized hint problem and the universal one

Part II lets the map of a hint problem read a public parameter, and asks for only one hidden bit. One map, which reads its
parameter as a circuit, can then stand for all others.

The format of that parameter is the only definition that we take from the companion paper (note 000018). A `Description n s m` is a string
that describes a circuit with n inputs, s inner wires and m outputs, and `run` evaluates the circuit. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter
open ThreeXors.Paper (Description)

/-- The generalized hint problem of ψ and q is solved in size Z with advantage η (Definition 7.1(a)). The solver sees the
parameter `p.1` and a table that is planted at the hidden bits `p.2`. -/
def HintSolved {R I P : Type} [Bits R] [Finite I] [Bits P] [Finite P] [Nonempty P] (ψ : R × (I → F2) → I → P) (q : I)
    (Z : ℕ) (η : ℝ) : Prop :=
  Solved (fun p : R × (I → F2) => (planted (ψ p) p.2).map fun Y => (p.1, Y)) (fun p => p.2 q) Z η

/-- The universal map runs a circuit with n³ inner wires on the n hidden bits, and cuts its output into n labels. -/
def universalMap (n : ℕ) (p : Description n (n ^ 3) (n * n) × Str n) : Fin n → Str n :=
  fun q j => p.1.run p.2 (finProdFinEquiv (q, j))

/-- The hint problem is (u, L)-hard (Definition 7.1(b)): no solver of size 2^L finds the first of 2^u hidden bits
with advantage 2^-L for all descriptions and all hidden bits. -/
def HintProblemIsHardAt (u L : ℕ) : Prop := ¬HintSolved (universalMap (2 ^ u)) 0 (2 ^ L) (1 / 2 ^ L)

/-- HH(γ) (Definition 7.1(c)). -/
def UniversalHintProblemIsHard (γ : ℝ) : Prop := ∀ᶠ u : ℕ in atTop, HintProblemIsHardAt u ⌊(u : ℝ) ^ γ⌋₊

end ShallowCiphers
