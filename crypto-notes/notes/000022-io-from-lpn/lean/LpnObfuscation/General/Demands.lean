import Shared.Cryptography.ExtraGates.Definitions
import Shared.Complexity.Bits.Basic
import Shared.LinearAlgebra.Definitions.Matrices

/-! # What the obfuscator asks of a hard problem (Sections 2 and 8)

The obfuscator of Three XORs contains no hard problem. Its security proof asks for three objects, none of which has a
public key: a pseudorandom matrix with low rank at two scales, a cipher with shallow decryption, and a form of circular
security.

Attackers are circuits that may use an arbitrary set `G` of extra gates. The empty set gives ordinary circuits, and a
well chosen one stands in for quantum circuits. So one proof serves for both. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Finset

variable (G : GateSet)

/-- `μ` is pseudorandom at level `L`: attackers of size `2 ^ L` tell it from uniform with advantage at most `2 ^ -L`. -/
def LooksUniform {X : Type} [Bits X] [Finite X] [Nonempty X] (L : ℕ) (μ : Law X) : Prop :=
  μ ≈[G; 2 ^ L, 1 / 2 ^ L] unif X

/-! ## Low rank at two scales -/

abbrev Row (n : ℕ) : Type := Str n × Str n

/-- A matrix of bits with `4 ^ n` rows and `2 ^ n` columns. -/
abbrev Table (n : ℕ) : Type := Matrix (Row n) (Str n) F2

/-- A block is a piece of one column with at most `2 ^ f` entries, folded into a rectangle. Its rows are those that
arise from `corner` by varying two groups of bits, one for each side of the rectangle. -/
structure Block (n f : ℕ) where
  column : Str n
  corner : Row n
  (left right : Finset (Fin n))
  disjoint : Disjoint left right
  small : #left + #right ≤ f

namespace Block
variable {n f : ℕ} (B : Block n f)

/-- The row in which the two groups of bits have the values `y₁` and `y₂`. -/
def row (y₁ : B.left → F2) (y₂ : B.right → F2) : Row n :=
  (B.corner.1, fun i => if h : i ∈ B.left then y₁ ⟨i, h⟩ else if h : i ∈ B.right then y₂ ⟨i, h⟩ else B.corner.2 i)

/-- The entries of `N` in the block, as a matrix. -/
def of (N : Table n) : Matrix (B.left → F2) (B.right → F2) F2 := .of fun y₁ y₂ => N (B.row y₁ y₂) B.column

end Block

/-- `M` is the sum of a part that has rank at most `k` as a whole, and a part that has rank at most `J` in every block. -/
def LowRankAtTwoScales {n : ℕ} (f k J : ℕ) (M : Table n) : Prop :=
  ∃ F N : Table n, M = F + N ∧ F.rank ≤ k ∧ ∀ B : Block n f, (B.of N).rank ≤ J

/-- Some pseudorandom matrix always has low rank at two scales. -/
def HasTwoScaleMatrix (n f k J L : ℕ) : Prop :=
  ∃ θ : Law (Table n), LooksUniform G L θ ∧ ∀ M ∈ θ.support, LowRankAtTwoScales f k J M

/-! ## A shallow cipher -/

/-- `HasFormula f s d`: the function `f` is a formula in sums and products of input bits and constants, with at most `s`
leaves and at most `d` nested products. -/
inductive HasFormula {X : Type} [Bits X] : (X → F2) → ℕ → ℕ → Prop
  | input {f} : f ∈ inputs X → HasFormula f 1 0
  | add {f g s t d} : HasFormula f s d → HasFormula g t d → HasFormula (fun x => f x + g x) (s + t) d
  | mul {f g s t d} : HasFormula f s d → HasFormula g t d → HasFormula (fun x => f x * g x) (s + t) (d + 1)
  | mono {f s t d e} : HasFormula f s d → s ≤ t → d ≤ e → HasFormula f t e

/-- Decryption of one bit is a formula of size `s` and multiplicative depth `d`. A key and `M` ciphertexts can be drawn
together so that the ciphertexts and their decryptions are jointly pseudorandom. -/
def HasShallowCipher (M s d L : ℕ) : Prop :=
  ∃ (K C : Type) (_ : AddCommGroup K) (_ : Bits K) (_ : LinearBits K) (_ : Finite K)
    (_ : AddCommGroup C) (_ : Bits C) (_ : LinearBits C) (_ : Finite C)
    (decrypt : K × C → F2) (draw : Law (K × (Fin M → C))),
    len K + len C ≤ s ∧ HasFormula decrypt s d ∧
      LooksUniform G L (draw.map fun (k, c) => (c, fun a => decrypt (k, c a)))

/-! ## Circular security -/

section
variable {R V P : Type} [Bits R] [Finite V] [Bits P] [Finite P] [Nonempty P]

/-- Two labels for each bit `c v`. The one that the bit selects is `ℓ v`, and the other is uniform. -/
def planted (c : V → F2) (ℓ : V → P) : Law (V → F2 → P) :=
  law fun (other : V → P) v b => if b = c v then ℓ v else other v

/-- The generalized hint problem of `φ` is solved at level `L` (Definition 8.3). One probabilistic circuit of size
`2 ^ L` sees the parameter `ρ` and both labels of every hidden bit, where the selected labels are `φ (ρ, c)`. It finds
the bit `c v₀` with advantage `2 ^ -L`, for all `ρ` and `c`. -/
def HintSolved (φ : R × (V → F2) → V → P) (v₀ : V) (L : ℕ) : Prop :=
  ∃ solver : Law (R × (V → F2 → P) → F2), (∀ A ∈ solver.support, HasCircWith G A (2 ^ L)) ∧
    ∀ ρ c, 1 / 2 + 1 / 2 ^ L ≤ solver.ex fun A => (planted c (φ (ρ, c))).pr fun Y => A (ρ, Y) = c v₀

end

/-- Some generalized hint problem is hard at level `L`. It has at most `M` hidden bits and labels of `M` bits, and its
map and its parameter together have size at most `s`. -/
def HasCircularSecurity (M s L : ℕ) : Prop :=
  ∃ (R : Type) (_ : AddCommGroup R) (_ : Bits R) (_ : LinearBits R) (v T : ℕ)
    (φ : R × Str (v + 1) → Fin (v + 1) → Str M),
    v + 1 ≤ M ∧ HasCirc φ T ∧ T + len R ≤ s ∧ ¬HintSolved G φ 0 L

end LpnObfuscation
