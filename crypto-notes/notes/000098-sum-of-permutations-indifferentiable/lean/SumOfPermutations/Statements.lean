import SumOfPermutations.Definitions

/-!
# What is proved

For each construction one program serves all groups or lengths, all numbers `q` of queries and all values of `μ`, with
one constant `c` in its running time. Where there are no keys, the set of keys is `Unit`.
-/

namespace SumOfPermutations
open Real

/-! ## The front page

The first two statements use the usual notion, which counts only queries and lets the simulator depend on `q`. They can
be read without `Programs.lean`. -/

/-- **The XOR of two public permutations is indifferentiable from a random function,** with the bound of the
introduction. -/
def XorOfTwoPermutations : Prop :=
  ∀ n q : ℕ, 32 ≤ n → 128 * q ≤ 2 ^ n →
    (sumOfTwo (Bits n)).Indifferentiable q (2 * q + n) (2 * n * (q / 2 ^ n : ℝ) ^ (3 / 2 : ℝ) + 1000 * √q / 2 ^ n)

/-- At `n = 128`, the advantage stays below `0.1` up to `2 ^ 121` queries. -/
def At128Bits : Prop := ∀ q ≤ 2 ^ 121, (sumOfTwo (Bits 128)).Indifferentiable q (2 * q + 128) 0.095

/-- A simulator for `ℓ` permutations. A query names a permutation, a direction and a group element. -/
abbrev PermutationSimulator (ℓ : ℕ) := SimulatorProgram element element (.choice (Fin ℓ) ⊗ bit ⊗ element) element

/-- **The XOR is indifferentiable up to `2 ^ n / n ^ (2/3)` queries,** as the abstract says. One fast program serves all
lengths, and against it the advantage with that many queries tends to zero as `n` grows. -/
def AdvantageVanishes : Prop :=
  ∃ (S : PermutationSimulator 2) (c : ℝ), (∀ n : ℕ, 32 ≤ n → S.IsFast (Bits n) Unit n c) ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ q : ℕ, q ≤ (2 ^ n / n ^ (2 / 3 : ℝ) : ℝ) →
      S.Simulates (Bits n) Unit (sumOfTwo (Bits n)) q ε

/-! ## Two permutations -/

/-- The conclusion of Theorem 6.2, for the simulator `S` and the construction `C`. -/
def SimulatorProgram.MeetsMainBound {X Y Q R : Shape} (S : SimulatorProgram X Y Q R) (G K : Type) [AddGroup G] [Fintype G]
    [Finite (X.Value G K)] [Finite (Y.Value G K)] [Nonempty (Y.Value G K)]
    (C : Construction (X.Value G K) (Y.Value G K) (Q.Value G K) (R.Value G K)) (c : ℝ) : Prop :=
  let N : ℝ := Fintype.card G
  let n := logb 2 N
  S.IsFast G K n c ∧ ∀ q μ : ℕ, 1 ≤ q → q ≤ N / 128 → 2 ≤ μ → μ ≤ n → S.Simulates G K C q (bound 3 40 N q μ)

/-- **Theorem 6.2.** Two permutations of any finite group. As the abstract adds, each of the first `N / 128` answers
takes constant expected time. -/
def TwoPermutations : Prop :=
  ∃ (S : PermutationSimulator 2) (c : ℝ), ∀ (G : Type) [AddGroup G] [Fintype G], 2 ^ 32 ≤ Fintype.card G →
    S.MeetsMainBound G Unit (sumOfTwo G) c ∧ ∀ q, 128 * (q + 1) ≤ Fintype.card G → S.IsPrompt G Unit q c

/-- **Corollary 6.3.** A simulator that meets the main bound also meets the simpler bound, and its advantage at
`N / n ^ (2/3)` queries tends to zero, though very slowly, as `n` grows. That number is at most `N / 128` from `n = 1449` on,
where `3 / √(log n)` is below 1. The last line is the introduction's figure for `n = 128`. -/
def AlmostAllQueries : Prop :=
  ∀ {X Y Q R : Shape} (S : SimulatorProgram X Y Q R) (G K : Type) [AddGroup G] [Fintype G]
    [Finite (X.Value G K)] [Finite (Y.Value G K)] [Nonempty (Y.Value G K)] C c,
    2 ^ 32 ≤ Fintype.card G → S.MeetsMainBound G K C c →
    let N : ℝ := Fintype.card G
    let n := logb 2 N
    (∀ q : ℕ, q ≤ N / 128 → S.Simulates G K C q (2 * n * (q / N) ^ (3 / 2 : ℝ) + 1000 * √q / N)) ∧
    (1449 ≤ n → ∀ q : ℕ, q ≤ N / n ^ (2 / 3 : ℝ) → S.Simulates G K C q (3 / √(logb 2 n))) ∧
    (N = 2 ^ 128 → S.Simulates G K C (2 ^ 121) 0.095)

/-- **Corollary 13.1(a).** Any fixed number of summands. -/
def MoreSummands : Prop :=
  ∀ ℓ ≥ 2, ∃ (S : PermutationSimulator ℓ) (c : ℝ), ∀ (G : Type) [AddGroup G] [Fintype G], 2 ^ 32 ≤ Fintype.card G →
    S.MeetsMainBound G Unit (sumOfMany G ℓ) c

/-- **Corollary 13.1(b).** EDMD. -/
def EDMD : Prop :=
  ∃ (S : PermutationSimulator 2) (c : ℝ), ∀ (G : Type) [AddGroup G] [Fintype G], 2 ^ 32 ≤ Fintype.card G →
    S.MeetsMainBound G Unit (edmd G) c

/-- **Theorem 13.2(a).** An ideal cipher with any number of keys. The paper's extra factor `√2` is not needed. -/
def CipherWithTwoKeys : Prop :=
  ∃ (S : SimulatorProgram (key ⊗ element) element ((.choice (Fin 2) ⊗ key) ⊗ bit ⊗ element) element) (c : ℝ),
    ∀ (G K : Type) [AddGroup G] [Fintype G] [Finite K], 2 ^ 32 ≤ Fintype.card G → S.MeetsMainBound G K (keyedSumOfTwo G K) c

/-! ## One permutation -/

/-- A program over the strings of `m` bits holds a string of `n = m + 1` bits as its first bit and the rest. -/
abbrev string : Shape := .choice (ZMod 2) ⊗ element

/-- The conclusion of Theorem 6.4, for the simulator `S` and the construction `C`. -/
def SimulatorProgram.MeetsSingleBound {X Q : Shape} (S : SimulatorProgram X string Q string) (m : ℕ) (K : Type)
    [Finite (X.Value (Bits m) K)]
    (C : Construction (X.Value (Bits m) K) (ZMod 2 × Bits m) (Q.Value (Bits m) K) (ZMod 2 × Bits m)) (c : ℝ) : Prop :=
  let n := m + 1
  let N : ℝ := 2 ^ n
  S.IsFast (Bits m) K n c ∧
    ∀ q μ : ℕ, 1 ≤ q → q ≤ N / 256 → 2 ≤ μ → μ ≤ n → S.Simulates (Bits m) K C q (bound 9 80 N q μ + 2 * q / N)

/-- **Theorem 6.4.** One permutation, used twice. -/
def OnePermutation : Prop :=
  ∃ (S : SimulatorProgram element string (bit ⊗ string) string) (c : ℝ),
    ∀ m, 32 ≤ m + 1 → S.MeetsSingleBound m Unit (sumOfOne m) c

/-- **Theorem 13.2(b),** again without the factor `√2`. -/
def CipherWithOneKey : Prop :=
  ∃ (S : SimulatorProgram (key ⊗ element) string (key ⊗ bit ⊗ string) string) (c : ℝ),
    ∀ (K : Type) [Finite K] (m : ℕ), 32 ≤ m + 1 → S.MeetsSingleBound m K (keyedSumOfOne K m) c

/-! ## What no simulator can do, however many queries it makes -/

/-- A bound of `2 ^ n` queries is impossible, because the sum of all the values is known in advance. -/
def NotAllQueries : Prop :=
  ∀ (n qS : ℕ) (ε : ℝ), (sumOfTwo (Bits n)).Indifferentiable (2 ^ n) qS ε → 1 - 1 / 2 ^ n ≤ ε

/-- For one permutation a term of order `q / N` is unavoidable, because the sum is never `0`. -/
def ExtraTermUnavoidable : Prop :=
  ∀ (m q qS : ℕ) (ε : ℝ), q ≤ 2 ^ m → (sumOfOne m).Indifferentiable q qS ε → q / (2 * 2 ^ (m + 1)) ≤ ε

/-! ## Programs are simulators in the usual sense -/

/-- What a fast program achieves, a simulator in the usual sense achieves. -/
def ProgramsAreSimulators : Prop :=
  ∀ {X Y Q R : Shape} (S : SimulatorProgram X Y Q R) (G K : Type) [AddGroup G] [Fintype G]
    [Finite (X.Value G K)] [Finite (Y.Value G K)] [Nonempty (Y.Value G K)] [Finite (Q.Value G K)] C (q : ℕ) (n c ε : ℝ),
    S.IsFast G K n c → S.Simulates G K C q ε → C.Indifferentiable q ⌊2 * q + n⌋₊ ε

end SumOfPermutations
