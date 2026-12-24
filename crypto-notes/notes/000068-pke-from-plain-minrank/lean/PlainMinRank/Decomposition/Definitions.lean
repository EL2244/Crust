import PlainMinRank.Stages

/-!
# What Proposition 10.1 assumes and gives

A tensor on a line of index bits is regarded as a family of matrices. The two ends of the line index the rows and the columns,
and the bits in between are the binary digits of the number of the member.
-/

noncomputable section
namespace PlainMinRank
open Complexity

variable {X H H' : Type}

/-- The family has rank at most `r` at the cut `s`: each member is the product of a matrix that depends only on the digits of its
index below `s`, and one that depends only on the others. -/
def FactorsAt (index : X → ℕ) (s r : ℕ) (E : X → Matrix H H' F2) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (L : ℕ → Matrix H κ F2) (R : ℕ → Matrix κ H' F2),
    Fintype.card κ ≤ r ∧ ∀ x, E x = L (index x % s) * R (index x / s)

/-- The sums of one term for each cut of a line of `n` bits, where each term has rank at most `r` at its own cut. -/
def narrow (index : X → ℕ) (n r : ℕ) : Set (X → Matrix H H' F2) :=
  {T | ∃ E : ℕ → X → Matrix H H' F2, (∀ c, FactorsAt index (2 ^ c) r (E c)) ∧ T = ∑ c ∈ Finset.range (n + 1), E c}

/-- **The conclusion of Proposition 10.1.** A family of `2 ^ n` matrices of side `D` that looks uniform, given `Γ`, is the sum of
narrow noise and of the combinations, with the public coefficients `Γ`, of only `K` uniform matrices. -/
def Tests.Decomposition (𝒟 : Tests) (ε : ℝ) (n D K r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (coefficients : Law (Fin (2 ^ n) → ι → F2)) (noise : Law (Fin (2 ^ n) → Mat D D)),
    Fintype.card ι ≤ K ∧ (∀ E ∈ noise.support, E ∈ narrow Fin.val n r) ∧
    𝒟.Pseudorandom ε ((coefficients.prod noise).prod (unif (ι → Mat D D))) (fun p => p.1.1)
      fun p θ => codeword p.2 (p.1.1 θ) + p.1.2 θ

/-- **The hypotheses of Proposition 10.1,** for tensors on `w = F ν` bits. None of the numbers needs to be a constant. -/
structure Tests.CanDecompose (𝒟 : Tests) (ε : ℝ) (ρ lam c M F ν z : ℕ) : Prop where
  valid : 1 ≤ ρ ∧ 1 ≤ lam ∧ 2 ≤ c ∧ 2 ≤ M ∧ 2 ≤ F
  pads : ∀ l d g, Even g → 8 * z ≤ g → 2 * ρ * g ≤ d → 4 * lam * d ≤ ν → 6 * lam * d ≤ l → l ≤ F * ν →
    𝒟.FamilyPad ε (2 ^ l) (2 ^ d) (2 ^ l) (2 ^ (2 * ρ * g)) (2 ^ (l - g)) (2 ^ (l - g))
  hints : ∀ k, 2 ≤ k → k ≤ 2 ^ ν → 𝒟.Hint ε M ((M * k) ^ c / 2) k
  fewInputs : 2 * M ≤ 2 ^ z
  small : 2 ^ 23 * c * F ^ 2 * lam ^ 2 * ρ ^ 2 * z ≤ ν
  large : 25 * lam * F * (F * ν) * Nat.clog 2 (100 * lam * F) ≤ z ^ 2

end PlainMinRank
