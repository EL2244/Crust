import SixRounds.Definitions
import SixRounds.Attack
import SixRounds.Machine

/-!
# What is proved

`Str n` is the group of `n`-bit strings under XOR. The round functions of a Feistel network are one random oracle on the
triples (round, key, word). The permutations of the Even–Mansour cipher are `idealCipher (Fin r) W`, that is, an independent
random permutation for each round, which can be queried in both directions.

In `Simulates S C primitive q qS ε` and `Indifferentiable C primitive ideal q qS ε`, the last three arguments are the number of
the distinguisher's queries, the number of the simulator's queries, and the advantage. As in the paper, a simulator is told `q`.

The statements that speak of a `Program` bound its time on a Turing machine, those that speak of a `Machine` count operations on
words as the paper does, and those that speak of `Indifferentiable` count only queries.
-/

noncomputable section
namespace SixRounds
open Cryptography Complexity

/-! ## Six rounds -/

/-- **Six Feistel rounds make an ideal cipher** (Theorem 9.3). A simulator that runs in polynomial time and makes at most `2³⁷ q⁸`
queries keeps the advantage of every distinguisher with `q` queries at most `2³⁹ q⁸ / 2ⁿ`. -/
def SixRoundsSuffice : Prop :=
  ∃ σ : ∀ p : Params, FeistelProgram 6 p.κ p.n, Program.IsEfficient σ ∧
    ∀ p, Simulates (σ p).simulator feistel (randomOracle _ _) p.q (2 ^ 37 * p.q ^ 8) (2 ^ 39 * p.q ^ 8 / 2 ^ p.n)

/-- The same bounds hold for every number `r ≥ 6` of rounds, in time that is polynomial in `r` too (Corollary 9.4). -/
def MoreRoundsSuffice : Prop :=
  ∃ σ : ∀ p : Params, FeistelProgram p.r p.κ p.n, Program.IsEfficient σ ∧ ∀ p, 6 ≤ p.r →
    Simulates (σ p).simulator feistel (randomOracle _ _) p.q (2 ^ 37 * p.q ^ 8) (2 ^ 39 * p.q ^ 8 / 2 ^ p.n)

/-- **Five rounds are too few** (Coron, Patarin and Seurin). Their distinguisher makes at most twelve queries, and has advantage
nearly 1 against every simulator that makes few queries, however long that simulator runs. -/
def FiveRoundsFail : Prop :=
  ∀ r ≤ 5, ∀ κ n : ℕ, (attack r κ n).AtMost 12 ∧
    ∀ (S : Simulator (Fin r × Str κ × Str n) (Str n) _ _) (qS : ℕ),
      (∀ E ∈ (idealCipher (Str κ) (Str n × Str n)).support, ∀ s ∈ S.init.support, S.queries E (attack r κ n) s ≤ qS) →
      1 - 3 * (qS + 4) ^ 4 / 2 ^ n ≤ S.advantage feistel (randomOracle _ _) (idealCipher _ _) (attack r κ n)

/-- **The minimum is six** (Corollary 9.4). The key length `κ` is any polynomial, or any other function that can be written out in
unary in polynomial time. -/
def SixIsTheMinimum : Prop := ∀ κ : ℕ → ℕ, PolyTime κ → ∀ r, MakesIdealCipher r κ ↔ 6 ≤ r

/-! ## Ten rounds -/

/-- The advantage for ten Feistel rounds, when there are `N` words. -/
def tenRoundBound (N q t : ℕ) : ℝ := 750 * t ^ 2 * q ^ 2 / N + 16 * N / (t + 1).factorial * (4 * q ^ 2 / N) ^ (t + 1)

/-- **Ten Feistel rounds,** with words in any finite group, abelian or not (Theorem 9.5). -/
def TenRoundsInAnyGroup : Prop :=
  ∀ (K W : Type) [Finite K] [Finite W] [AddGroup W] (q t : ℕ), 3 ≤ t →
    Indifferentiable feistel (randomOracle (Fin 10 × K × W) W) (idealCipher K (W × W))
      q ((12 * t + 1) * q) (tenRoundBound (Nat.card W) q t)

/-- The same with the theorem's running time: one machine serves all groups, and takes `O(q²)` steps. The bounds hold for every
larger limit on its time as well. -/
def TenRoundsInQuadraticTime : Prop :=
  ∃ (M : Machine .key (.word ⊗ .word)) (C : ℕ), ∀ (A : Alphabet) (q t : ℕ), 3 ≤ t → ∀ time ≥ C * q ^ 2,
    Simulates (M.simulator A 10 q ((12 * t + 1) * q) time) feistel (randomOracle _ _)
      q ((12 * t + 1) * q) (tenRoundBound (Nat.card A.Word) q t)

/-- The bounds on the queries and the advantage hold with quasigroups in place of the group, one for each round query
(Remark 9.6). -/
def TenRoundsInAnyQuasigroup : Prop :=
  ∀ (K W : Type) [Finite K] [Finite W] [Nonempty W] (op : Fin 10 × K × W → W → Equiv.Perm W),
    (∀ z x, Function.Bijective fun y => op z y x) → ∀ q t : ℕ, 3 ≤ t →
    Indifferentiable (quasiFeistel op) (randomOracle (Fin 10 × K × W) W) (idealCipher K (W × W))
      q ((12 * t + 1) * q) (tenRoundBound (Nat.card W) q t)

/-- On bit strings, the simulator for ten rounds runs in polynomial time on a Turing machine. -/
def TenRoundsEfficiently : Prop :=
  ∃ σ : ∀ p : Params, FeistelProgram 10 p.κ p.n, Program.IsEfficient σ ∧ ∀ p, 3 ≤ p.t →
    Simulates (σ p).simulator feistel (randomOracle _ _) p.q ((12 * p.t + 1) * p.q) (tenRoundBound (2 ^ p.n) p.q p.t)

/-- **Ten rounds reach the birthday bound:** the simulator makes `O(n q)` queries, and the advantage is `O(n² q² / 2ⁿ)`. -/
def TenRoundsReachBirthdayBound : Prop :=
  ∃ (C : ℕ) (σ : ∀ p : Params, FeistelProgram 10 p.κ p.n), Program.IsEfficient σ ∧ ∀ p, 1 ≤ p.n →
    Simulates (σ p).simulator feistel (randomOracle _ _) p.q (C * p.n * p.q) (C * p.n ^ 2 * p.q ^ 2 / 2 ^ p.n)

/-- The bounds for a block of 256 bits. With six rounds, `2¹¹` queries give advantage at most 1/2, and the simulator may need
`2¹²⁵` queries. With ten, `2⁵⁵` queries give advantage at most 1/5, and the simulator makes at most 97 times as many. -/
def BlocksOf256Bits : Prop :=
  ∀ κ : ℕ,
    Indifferentiable feistel (randomOracle (Fin 6 × Str κ × Str 128) _) (idealCipher _ _) (2 ^ 11) (2 ^ 125) (1 / 2) ∧
    Indifferentiable feistel (randomOracle (Fin 10 × Str κ × Str 128) _) (idealCipher _ _) (2 ^ 55) (97 * 2 ^ 55) (1 / 5)

/-- Neither bound is at most 1/2 at a larger power of two, whatever `t` is (Table 1). -/
def NoLargerPowerOfTwo : Prop :=
  (∀ q : ℕ, 2 ^ 12 ≤ q → (1 / 2 : ℝ) < 2 ^ 39 * q ^ 8 / 2 ^ 128) ∧
    ∀ q t : ℕ, 2 ^ 56 ≤ q → 3 ≤ t → 1 / 2 < tenRoundBound (2 ^ 128) q t

/-! ## Eight rounds of Even–Mansour -/

/-- The advantage for eight Even–Mansour rounds, when there are `N` words. -/
def evenMansourBound (N q t : ℕ) : ℝ := 1000 * t ^ 2 * q ^ 2 / N + 12 * N / (t + 1).factorial * (9 * q ^ 2 / N) ^ (t + 1)

/-- **Eight Even–Mansour rounds,** in any finite group and with any key schedule whose inner round keys are injective
functions of the key (Theorem 9.8). -/
def EvenMansourInAnyGroup : Prop :=
  ∀ (K W : Type) [Finite K] [Nonempty K] [Finite W] [AddGroup W] (γ : Fin 9 → K → W),
    (∀ i, i ≠ 0 → i ≠ 8 → Function.Injective (γ i)) → ∀ q t : ℕ, 3 ≤ t →
    Indifferentiable (evenMansour γ) (idealCipher (Fin 8) W) (idealCipher K W)
      q ((18 * t + 2) * q) (evenMansourBound (Nat.card W) q t)

/-- The same with the theorem's running time. The machine recovers the key from an inner round key by `keyOf`, which is any left
inverse. -/
def EvenMansourInQuadraticTime : Prop :=
  ∃ (M : Machine .bit .word) (C : ℕ), ∀ A : Alphabet,
    (∀ i : Fin 9, i ≠ 0 → i ≠ 8 → ∀ k, A.keyOf i (A.roundKey i k) = k) → ∀ q t : ℕ, 3 ≤ t → ∀ time ≥ C * q ^ 2,
    Simulates (M.simulator A 8 q ((18 * t + 2) * q) time) (evenMansour fun i => A.roundKey i) (idealCipher _ _)
      q ((18 * t + 2) * q) (evenMansourBound (Nat.card A.Word) q t)

/-- On bit strings, when every round key is the key itself, the simulator runs in polynomial time on a Turing machine. -/
def EvenMansourEfficiently : Prop :=
  ∃ σ : ∀ p : Params, EvenMansourProgram 8 p.n, Program.IsEfficient σ ∧ ∀ p, 3 ≤ p.t →
    Simulates (σ p).simulator (evenMansour fun _ k => k) (idealCipher _ _)
      p.q ((18 * p.t + 2) * p.q) (evenMansourBound (2 ^ p.n) p.q p.t)

/-- **Eight Even–Mansour rounds with one key reach the birthday bound.** -/
def EvenMansourReachesBirthdayBound : Prop :=
  ∃ (C : ℕ) (σ : ∀ p : Params, EvenMansourProgram 8 p.n), Program.IsEfficient σ ∧ ∀ p, 1 ≤ p.n →
    Simulates (σ p).simulator (evenMansour fun _ k => k) (idealCipher _ _)
      p.q (C * p.n * p.q) (C * p.n ^ 2 * p.q ^ 2 / 2 ^ p.n)

/-! ## The choice of `t` -/

/-- The two choices after Theorem 9.5, for both bounds and any number `N` of words. With `n = log₂ N` and `t = max(3, ⌈n⌉)`, a
bound that says anything is `O(n² q² / N)`. For `q ≤ N^(1/2 - δ)`, the constant `t = max(3, ⌈1 / 2δ⌉)` gives `O(q² / N)`. -/
def ChoiceOfT : Prop :=
  ∀ bound ∈ [tenRoundBound, evenMansourBound],
    (∃ C : ℝ, ∀ N q : ℕ, 2 ≤ N → letI n := Real.logb 2 N
      min 1 (bound N q (max 3 ⌈n⌉₊)) ≤ C * n ^ 2 * q ^ 2 / N) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ N q : ℕ, 1 ≤ N → q ≤ (N : ℝ) ^ (1 / 2 - δ) →
      bound N q (max 3 ⌈1 / (2 * δ)⌉₊) ≤ C * q ^ 2 / N

/-! ## Adding rounds (Proposition 9.9, without its count of the time) -/

/-- More Feistel rounds are at least as good as fewer. -/
def AddingFeistelRounds : Prop :=
  ∀ (K W : Type) [Finite K] [Finite W] [AddGroup W] (r r' q qS : ℕ) (ε : ℝ), r ≤ r' →
    Indifferentiable feistel (randomOracle (Fin r × K × W) W) (idealCipher K (W × W)) q qS ε →
    Indifferentiable feistel (randomOracle (Fin r' × K × W) W) (idealCipher K (W × W)) q qS ε

/-- More Even–Mansour rounds are at least as good as fewer, whatever the further round keys are. -/
def AddingEvenMansourRounds : Prop :=
  ∀ (K W : Type) [Finite K] [Finite W] [AddGroup W] (γ : ℕ → K → W) (r r' q qS : ℕ) (ε : ℝ), r ≤ r' →
    Indifferentiable (evenMansour fun i => γ i) (idealCipher (Fin r) W) (idealCipher K W) q qS ε →
    Indifferentiable (evenMansour fun i => γ i) (idealCipher (Fin r') W) (idealCipher K W) q qS ε

end SixRounds
