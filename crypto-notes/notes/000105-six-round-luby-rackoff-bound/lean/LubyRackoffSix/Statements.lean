import LubyRackoffSix.Definitions

/-!
# What is proved

A distinguisher is a `QueryAlg`: a decision tree that chooses each query after seeing the earlier answers, with no limit on
its computation. `QueryIndist q ε real ideal` says that every distinguisher with at most `q` queries has advantage at most
`ε`. Coins do not help a distinguisher, since the best ones can be fixed (for one user, `QueryIndist.randomized` in the shared
library). Divisions and subtractions are in the real numbers.
-/

namespace LubyRackoffSix
open Cryptography Function

/-! ## Six rounds -/

/-- **Theorem 1.1.** With `q ≤ N/24` forward and inverse queries, six rounds are told from a uniform permutation with
advantage at most `100 q²/N²`. -/
def SixRounds : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (q : ℕ), 24 * q ≤ halfSize G H →
    QueryIndist q (100 * q ^ 2 / halfSize G H ^ 2) (twoWayOracle (Ψ₆ G H)) (idealPermutation (G × H))

/-- **Theorem 1.1 for the usual network,** as the shared library defines it. Both halves lie in one abelian group, such as the
`n`-bit strings under XOR or the residues modulo `N`. -/
def SixRoundsAbelian : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (q : ℕ), 24 * q ≤ Fintype.card G →
    QueryIndist q (100 * q ^ 2 / Fintype.card G ^ 2)
      (law fun f : Fin 6 → G → G => bothWays (feistel f)) (idealPermutation (G × G))

/-- **The earlier bound is true** (Section 3). Patarin's bound `8q/N` on the advantage holds for all `q ≤ N/24`. -/
def EarlierBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (q : ℕ), 24 * q ≤ Fintype.card G →
    QueryIndist q (8 * q / Fintype.card G) (law fun f : Fin 6 → G → G => bothWays (feistel f)) (idealPermutation (G × G))

/-- **Theorem 1.1, with many users.** There are `q` queries in all, and at most `qmax ≤ N/24` go to any one user. In the ideal
world every user has an independent uniform permutation. -/
def SixRoundsMultiUser : Prop :=
  ∀ (G H U : Type) [Group G] [Group H] [Fintype G] [Fintype H] [Fintype U] [DecidableEq U] (q qmax : ℕ),
    24 * qmax ≤ halfSize G H →
    ∀ D : QueryAlg (U × Bool × (G × H)) (G × H) Bool,
      D.AtMost q → (∀ user, D.CostsAtMost (fun query => if query.1 = user then 1 else 0) qmax) →
      D.advantage (multiUserOracle U (Ψ₆ G H)) (idealCipher U (G × H)) ≤ 100 * q * qmax / halfSize G H ^ 2

/-! ## Every transcript -/

/-- **Theorem 5.2, six rounds.** Any `q` distinct inputs go to any `q` distinct outputs with probability at least
`(1 - 96ρ² - 2ρ²T/N) / M^q`, where `M` is the number of blocks and `ρ = q/N`. -/
def EveryTranscriptSix : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (q : ℕ), 24 * q ≤ halfSize G H →
    ∀ x y : Fin q → G × H, Injective x → Injective y →
      let ρ : ℝ := q / halfSize G H
      (1 - 96 * ρ ^ 2 - 2 * ρ ^ 2 * alikePairs x y / halfSize G H) / Fintype.card (G × H) ^ q ≤ transcriptProb (Ψ₆ G H) x y

/-- **Theorem 5.2, seven rounds.** The probability is at least `(1 - 97ρ²) / M^q`. -/
def EveryTranscriptSeven : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (q : ℕ), 24 * q ≤ halfSize G H →
    ∀ (x : Fin q → G × H) (y : Fin q → H × G), Injective x → Injective y →
      let ρ : ℝ := q / halfSize G H
      (1 - 97 * ρ ^ 2) / Fintype.card (G × H) ^ q ≤ transcriptProb (Ψ₇ G H) x y

/-! ## Fewer rounds and more rounds -/

/-- **Theorem 5.3(a).** Against chosen plaintexts, five rounds satisfy the same bound, whether they are compared with a
uniform function or with a uniform bijection. -/
def FiveRounds : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (q : ℕ), 24 * q ≤ halfSize G H →
    let ε : ℝ := 100 * q ^ 2 / halfSize G H ^ 2
    QueryIndist q ε (forwardOracle (Ψ₅ G H)) (randomOracle (G × H) (H × G)) ∧
      QueryIndist q ε (forwardOracle (Ψ₅ G H)) (forwardOracle (uniformBijection G H))

/-- **Theorem 5.3(b).** Against random known plaintexts, so do four rounds. `Close ε` bounds the statistical distance. -/
def FourRounds : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (q : ℕ), 24 * q ≤ halfSize G H →
    let ε : ℝ := 100 * q ^ 2 / halfSize G H ^ 2
    let real := knownPlaintexts q (forwardOracle (Ψ₄ G H))
    Close ε real (knownPlaintexts q (randomOracle (G × H) (G × H))) ∧
      Close ε real (knownPlaintexts q (forwardOracle (unif (Equiv.Perm (G × H)))))

/-- **Corollary 5.4.** For `6k` rounds the bound is raised to the power `k`. -/
def MultiplesOfSixRounds : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (q k : ℕ), 24 * q ≤ halfSize G H →
    QueryIndist q ((100 * q ^ 2 / halfSize G H ^ 2) ^ k) (twoWayOracle (cascade (Ψ₆ G H) k)) (idealPermutation (G × H))

/-! ## Where the theorem stops, and where the earlier proof does -/

/-- **The number of queries is optimal up to a constant** (Section 4). Both halves lie in one abelian group of order
`N ≥ 8`, such as the `n`-bit strings under XOR. With `4N` queries, a search through the keys tells six rounds from a uniform
permutation almost always. -/
def QueriesAreOptimal : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], 8 ≤ Fintype.card G →
    ∃ D : QueryAlg (Bool × (G × G)) (G × G) Bool, D.AtMost (4 * Fintype.card G) ∧
      1 - (1 / 4) ^ Fintype.card G ≤
        D.advantage (law fun f : Fin 6 → G → G => bothWays (feistel f)) (idealPermutation (G × G))

/-- **The bound for five rounds is tight up to the constant** (Section 4). Both halves lie in one group of order `N`. -/
def FiveRoundsAreTight : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (q : ℕ), 24 * q ≤ Fintype.card G →
    let ε : ℝ := q * (q - 1) / (5 * Fintype.card G ^ 2)
    ∃ D : QueryAlg (G × G) (G × G) Bool, D.AtMost q ∧
      ε ≤ D.advantage (forwardOracle (Ψ₅ G G)) (randomOracle (G × G) (G × G)) ∧
      ε ≤ D.advantage (forwardOracle (Ψ₅ G G)) (forwardOracle (uniformBijection G G))

/-- **Proposition A.1: the gap in the earlier proof.** Take the `q` plaintexts `V × {a} ∪ V' × {a'}` and fix the first round
function. The collision pattern of `q` independent uniform words is the pattern of the words `x₃`, for some choice of the
second round function, with probability at most about `exp(-q⁴/8N³)`. -/
def ImpossiblePatterns : Prop :=
  ∀ n : ℕ, let Word := Fin n → ZMod 2
  ∀ (V V' : Submodule (ZMod 2) Word) (q : ℕ), 2 * Nat.card V = q → 2 * Nat.card V' = q → V ⊔ V' = ⊤ →
    let N : ℝ := 2 ^ n
    let m : ℝ := q ^ 2 / (4 * N)
    m < N / 2 → ∀ (a a' : Word) (f₁ : Word → Word), a ≠ a' →
      let plaintext : V ⊕ V' → Word × Word := Sum.elim (fun v => (v, a)) fun v => (v, a')
      let x₃ (f₂ : Word → Word) (i : V ⊕ V') : Word := (feistelRound f₂ (feistelRound f₁ (plaintext i))).2
      ((unif (V ⊕ V' → Word)).pr fun balls => ∃ f₂, pattern balls = pattern (x₃ f₂)) ≤
        Real.exp (-(m * (2 * m - 1) / N) + m ^ 2 / (N - 2 * m) ^ 2)

end LubyRackoffSix
