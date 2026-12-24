import UnconditionalEncryption.Construction

/-!
# The parameters (Table 1)

One execution may use about `R = n / ℓ` gates. Words have at most `p` bits. Look-ups are cheap when a party makes a fraction
`1 / p⁵` of them, so `H` is about `p⁵`. The puzzles then have about `p⁷⁵` cells and are solved with at most about `p³⁰⁰`
gates, which fits into `R = p⁴⁰⁰`. The size that is left over goes into the look-ups.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Matrix

/-- The paper's `p`, the bound on the word length. -/
def maxWordLength (n ℓ : ℕ) : ℕ := ⌊(n / ℓ : ℝ) ^ (1 / 400 : ℝ)⌋₊

/-- The word lengths are the powers of two between `log (n / ℓ)` and `p`. The lower bound says that one of them is hard, but
not which, so the scheme uses them all. -/
def IsWordLength (n ℓ p w : ℕ) : Prop := w.isPowerOfTwo ∧ n ≤ 2 ^ w * ℓ ∧ w ≤ p

/-- The paper's `g`: an address is this many bits longer than a word. -/
def extraAddressBits (c₀ : ℕ) : ℕ := Nat.clog 2 (1024 * c₀)

/-- The paper's `ν`: the largest power of two with `k N ν ⌈log p⌉² ≤ n`. -/
def bitsPerCell (n p k N : ℕ) : ℕ := 2 ^ Nat.log 2 (n / (k * N * Nat.clog 2 p ^ 2))

/-- The paper's `log H`: the parties read one cell in `H`, for the least power of two `H ≥ (2p)⁵`. -/
def sparsity (p : ℕ) : ℕ := Nat.clog 2 ((2 * p) ^ 5)

/-- The design has the parameters of Table 1. Here `c₀` is the constant of Lemma 14.1. -/
structure Design.IsStandard {ℓ : ℕ} (D : Design ℓ) (c₀ n p : ℕ) : Prop where
  protocol : D.protocol.IsStandard (sparsity p)
  k_pow : D.k.isPowerOfTwo
  k_le : D.k ≤ c₀ * ℓ
  /-- Every parity of the pad involves at least `3ℓ` key bits. -/
  resilient : ∀ a : Str ℓ, a ≠ 0 → 3 * ℓ ≤ hammingNorm (a ᵥ* D.G)
  padCircuit : HasCirc (fun κ : Str D.k => D.G *ᵥ κ) (c₀ * ℓ)
  /-- Every word length has exactly one layout. -/
  w_injective : Function.Injective fun j => (D.layout j).w
  w_iff : ∀ w, (∃ j, (D.layout j).w = w) ↔ IsWordLength n ℓ p w
  v_eq : ∀ j, (D.layout j).v = (D.layout j).w + extraAddressBits c₀
  /-- A cell has `ν / w` look-ups of word length `w`. -/
  perCell_eq : ∀ j, (D.layout j).perCell * (D.layout j).w = bitsPerCell n p D.k D.protocol.N
  /-- A group has as many look-ups as its database has words. -/
  groupSize_eq : ∀ j, (D.layout j).groupSize * (D.protocol.N * (D.layout j).perCell) = 2 ^ (D.layout j).v

/-- The circuits of `S` compute Construction 14.3, with the parameters of Table 1 for the size `n`. This is a class of schemes
that contains the paper's: any good puzzle systems, any map `G` as in Lemma 14.1, any order of the bits and any circuits will do. -/
def Scheme.IsStandard {ℓ : ℕ} (S : Scheme ℓ) (c₀ n : ℕ) : Prop :=
  ∃ D : Design ℓ, D.IsStandard c₀ n (maxWordLength n ℓ) ∧ Nonempty (Implementation D S)

end UnconditionalEncryption
