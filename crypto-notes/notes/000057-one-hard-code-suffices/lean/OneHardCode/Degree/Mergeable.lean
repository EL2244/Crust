import OneHardCode.Objects.Masks
import OneHardCode.Objects.MinRank

/-!
# Products of secrets, up to low rank

In the paper, a matrix of the class `P_d` is a public polynomial of degree `d` in a short secret string. So it is a `codeword`
whose coefficient vector lists the monomials of that string. The constructions use only three properties of the set `𝒮` of these
vectors, which are stated here and proved in the files `Halving` and `Merging`.
-/

noncomputable section
namespace OneHardCode
open Complexity Cryptography Fintype Filter
open scoped Kronecker

/-- The matrices `M i` can stand for the bits `x i` as the coefficients of any list of matrices, up to relative rank `θ`. -/
def Approximates {ι V : Type} [Fintype ι] [Fintype V] [DecidableEq V] (θ : ℝ) (x : ι → F2) (M : ι → Matrix V V F2) : Prop :=
  ∀ (m : Type) [Fintype m] (Γ : ι → Matrix m m F2),
    ((codeword Γ x ⊗ₖ (1 : Matrix V V F2) + ∑ i, Γ i ⊗ₖ M i).rank : ℝ) ≤ θ * card m * card V

variable {M : Type} [Fintype M]

/-- The set `𝒮` contains the strings of `r` bits, and is closed under products up to relative rank `2 ^ (-a)`. -/
structure Mergeable (𝒮 : Set (M → F2)) (r ω a : ℕ) (ε : ℝ) : Prop where
  linear : ∃ L : M → Str r, ∀ x : Str r, ∃ ψ ∈ 𝒮, x = codeword L ψ
  merge : Hides ε fun (ψ : 𝒮 × 𝒮) (F : M × M → M → Square ω) => ∃ ψ' ∈ 𝒮,
    Approximates (1 / 2 ^ a) (fun i : M × M => ψ.1.1 i.1 * ψ.2.1 i.2) fun i => codeword (F i) ψ'

/-- An element of `𝒮` can be hidden as the sum of at most `u` out of `n` public vectors. -/
def Sparsifiable (𝒮 : Set (M → F2)) (n u : ℕ) (ε : ℝ) : Prop :=
  ∃ (N : Type) (_ : Fintype N), card N ≤ n ∧
    Hides ε fun (ψ : 𝒮) (G : N → M → F2) => ∃ e, hammingNorm e ≤ u ∧ ψ.1 = codeword G e

/-- **Halving the degree.** At `k` bits of security, the rank can fall by `2 ^ a` for the price of `O(a)` index bits, as long as
the ratio `g` of `k` to `a` is a small power of `k`. -/
def Merges (C : ℕ) : Prop :=
  ∃ K : ℕ, ∀ᶠ k : ℕ in atTop, ∀ a g r : ℕ, a ≤ k → k ≤ g * a → g ^ K ≤ k → (4 * r) ^ C ≤ k ^ (C + 1) →
    ∃ (M : Type) (_ : Fintype M) (𝒮 : Set (M → F2)), card M ≤ 2 ^ (K * a) ∧ Mergeable 𝒮 r (K * a) a (2 ^ (K * a) / 2 ^ k)

end OneHardCode
