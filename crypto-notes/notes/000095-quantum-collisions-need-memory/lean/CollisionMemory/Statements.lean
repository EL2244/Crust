import CollisionMemory.Definitions

/-!
# Fast quantum collision finding needs memory

The results of the paper. The input has `M` positions and `N` values, and the algorithm has `T` queries and space `S`.
`Main.lean` proves every statement in this file, with no hypotheses. The known algorithms that match the trade-offs are in
`Attained/Statements.lean`, and `Tests/Statements.lean` compares the model with those of the textbooks.
-/

noncomputable section
namespace CollisionMemory
open Filter
open Real (logb)

/-! ## The trade-offs (Table 1) -/

/-- The problem of size `n` needs `T²S ≥ n ^ (a - o(1))`. Here `solvable n T S` says that it can be solved with `T` queries
and space `S`. -/
def Tradeoff (a : ℝ) (solvable : (n : ℕ) → [NeZero n] → (T S : ℕ) → Prop) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ T ≥ 1, ∀ S ≥ 1, solvable n T S → (n : ℝ) ^ (a - ε) ≤ (T : ℝ) ^ 2 * S

/-- **Finding a collision needs `T²S ≥ N ^ (1 - o(1))`,** for every number of positions
(Corollary 3.4(i), with Proposition 6.18). -/
def CollisionTradeoff : Prop :=
  ∀ p > 0, Tradeoff 1 fun N _ T S => ∃ (M : ℕ) (A : CollisionFinder M N), A.Within T S ∧ p ≤ collisionProb A

/-- **With little memory there is no quantum speed-up:** space `N ^ o(1)` needs `N ^ (1/2 - o(1))` queries
(Corollary 3.4(ii)). -/
def NoSpeedupWithoutMemory : Prop :=
  ∀ p > 0, ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ (M T S : ℕ) (A : CollisionFinder M N), A.Within T S → p ≤ collisionProb A →
      S ≤ (N : ℝ) ^ ε → (N : ℝ) ^ (1 / 2 - ε) ≤ T

/-- **`O(N ^ (1/3))` queries need space `Ω(N ^ (1/3))`,** with no loss in the exponent (Corollary 10.2). -/
def FastestNeedsTable : Prop :=
  ∀ p > 0, ∀ C : ℝ, ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ (M T S : ℕ) (A : CollisionFinder M N), A.Within T S → p ≤ collisionProb A →
      T ≤ C * (N : ℝ) ^ (1 / 3 : ℝ) → c * (N : ℝ) ^ (1 / 3 : ℝ) ≤ S

/-- **Finding `k` disjoint collisions needs `T²S ≥ k² N ^ (1 - o(1))`,** if `lg M` is at most a small enough power of
`N`. Collisions that do not fit in the memory must be output as they are found (Theorem 7.2(b)). -/
def ManyCollisionsTradeoff : Prop :=
  ∀ p > 0, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M : ℕ, logb 2 M ≤ (N : ℝ) ^ δ →
    ∀ k ≥ 1, ∀ T ≥ 1, ∀ S ≥ 1, ∀ A : Algorithm (Fin M) (Fin N) (Finset (Fin M × Fin M)),
      A.Within T S → (S < k → A.WriteOnly) → p ≤ manyCollisionsProb k A →
        (k : ℝ) ^ 2 * (N : ℝ) ^ (1 - ε) ≤ (T : ℝ) ^ 2 * S

/-- With `M ≤ N` and write-only output, the `k` collisions need not be disjoint (Remark 7.3). -/
def DistinctCollisionsTradeoff : Prop :=
  ∀ p > 0, ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M ≤ N, ∀ k ≥ 1, ∀ T ≥ 1, ∀ S ≥ 1,
    ∀ A : Algorithm (Fin M) (Fin N) (Finset (Fin M × Fin M)), A.Within T S → A.WriteOnly →
      p ≤ (unif (Fin M → Fin N)).ex (fun f => A.prob f fun pairs => (∀ q ∈ pairs, IsCollision f q) ∧ k ≤ pairs.card) →
        (k : ℝ) ^ 2 * (N : ℝ) ^ (1 - ε) ≤ (T : ℝ) ^ 2 * S

/-- **Element distinctness needs `T²S ≥ M ^ (2 - o(1))`,** for `M` entries from a range of size at least `M²`
(Corollary 3.4(iii)). -/
def DistinctnessTradeoff : Prop :=
  Tradeoff 2 fun M _ T S => ∃ N ≥ M ^ 2, ∃ A : Algorithm (Fin M) (Fin N) Bool,
    A.Within T S ∧ A.Separates (fun f => ∃ p, IsCollision f p) Function.Injective

/-- **Breaking double encryption with `M` keys needs `T²S ≥ M ^ (2 - o(1))`,** for every number `n` of blocks
(Proposition 8.1(c)). -/
def DoubleEncryptionTradeoff : Prop :=
  ∀ p > 0, Tradeoff 2 fun M _ T S => ∃ (n : ℕ) (A : Equiv.Perm (Fin n) → Algorithm (Fin M) (Equiv.Perm (Fin n)) Bool),
    (∀ ϖ, (A ϖ).Within T S) ∧ p ≤ doubleEncryptionAdvantage A

/-- **Telling a random permutation from a random function needs `T²S ≥ M ^ (1 - o(1))`,** and so does telling either of
them from a random two-to-one function (Corollary 9.2(i)). -/
def SwitchingTradeoff : Prop :=
  ∀ p > 0, Tradeoff 1 fun M _ T S => ∃ A : Algorithm (Fin M) (Fin M) Bool, A.Within T S ∧
    (p ≤ advantage A (randomPermutation _) (unif _) ∨
      Even M ∧ p ≤ advantage A (randomTwoToOne _) (unif _) ∨
      Even M ∧ p ≤ advantage A (randomTwoToOne _) (randomPermutation _))

/-- **Deciding whether a function is two-to-one or one-to-one needs `T²S ≥ M ^ (1 - o(1))`** (Corollary 9.2(ii)). -/
def CollisionProblemTradeoff : Prop :=
  Tradeoff 1 fun M _ T S => Even M ∧ ∃ N ≥ M, ∃ A : Algorithm (Fin M) (Fin N) Bool,
    A.Within T S ∧ A.Separates IsTwoToOne Function.Injective

/-- **A parallel machine needs a product `N ^ (2/5 - o(1))` of time and hardware** (Proposition 4.1). It has space `S` and
runs for `D` rounds. A round is one query to the function `(f ∘ ·)`, which maps `w ≤ S` positions to their values. -/
def ParallelTradeoff : Prop :=
  ∀ p > 0, ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M : ℕ, ∀ D ≥ 1, ∀ S ≥ 1, ∀ w ≤ S,
    ∀ A : Algorithm (Fin w → Fin M) (Fin w → Fin N) (Fin M × Fin M), A.Within D S →
      p ≤ (unif (Fin M → Fin N)).ex (fun f => A.prob (f ∘ ·) (IsCollision f)) →
        (N : ℝ) ^ (1 - ε) ≤ (D : ℝ) ^ 2 * S ^ 3 ∧ (N : ℝ) ^ (2 / 5 - ε) ≤ (D : ℝ) * S

/-! ## Real sizes -/

/-- With `2 ^ s` bits of memory, finding a collision of an `n`-bit hash with probability 1/2 takes more than `2 ^ t`
queries, for every number of positions. -/
def NeedsQueries (n s : ℕ) (t : ℝ) : Prop :=
  ∀ (M T : ℕ) (A : CollisionFinder M (2 ^ n)), A.Within T (2 ^ s) → 1 / 2 ≤ collisionProb A → (2 : ℝ) ^ t < T

/-- **A 256-bit hash and a million bits of memory need more than `2 ^ 91` queries.** -/
def MillionBits : Prop := NeedsQueries 256 20 91.1

/-- The better bound in each row of Table 3. These include Table 2. -/
def RealSizes : Prop :=
  NeedsQueries 256 10 93.5 ∧ NeedsQueries 256 20 91.1 ∧ NeedsQueries 256 30 89.2 ∧ NeedsQueries 256 40 87.3 ∧
  NeedsQueries 256 50 85.7 ∧
  NeedsQueries 384 20 144.2 ∧ NeedsQueries 384 40 139.1 ∧ NeedsQueries 384 60 134.2 ∧ NeedsQueries 384 80 130.4 ∧
  NeedsQueries 512 20 199.0 ∧ NeedsQueries 512 40 193.1 ∧ NeedsQueries 512 60 187.5 ∧ NeedsQueries 512 80 182.3

/-- For a 256-bit hash, the bound is above the cube root for up to `2 ^ 53` bits of memory (Section 4). -/
def AboveCubeRoot : Prop := NeedsQueries 256 53 (256 / 3)

/-- The only logarithm in the closed formula. -/
def Λ (T S : ℕ) : ℝ := 4 / 3 * logb 2 (T / S) + 15

/-- The closed formula (Theorem 10.1). -/
def ClosedFormula : Prop :=
  ∀ (M N T S : ℕ) [NeZero N] (A : CollisionFinder M N),
    3 ≤ N → 2 ^ 10 ≤ S → 2 ^ 30 * S ≤ T → A.Within T S →
      collisionProb A ≤ 54 * (Λ T S ^ 2 * S * T ^ 8) ^ (1 / 3 : ℝ) / N

/-! ## The bounds behind the trade-offs -/

/-- `W` is `ST²` times the loss from joining segments in `h` levels. -/
def W (T S h ℓ : ℕ) : ℝ := S * T ^ 2 * (⌈(T / S : ℝ) ^ (1 / h : ℝ)⌉₊ : ℝ) ^ 2 * (3072 * ℓ) ^ (2 * h + 4)

/-- With the best number of levels, the loss is `2 ^ O(√(log T log ℓ) + log ℓ)` (after Theorem 3.3). -/
def SizeOfLoss : Prop :=
  ∃ C : ℝ, ∀ T S ℓ : ℕ, 1 ≤ S → S ≤ T → 2 ≤ ℓ →
    ∃ h ≥ 1, W T S h ℓ ≤ S * T ^ 2 * (2 : ℝ) ^ (C * (√(logb 2 T * logb 2 ℓ) + logb 2 ℓ))

/-- The hypotheses of Theorem 3.3 on its parameters. -/
structure Parameters (M N T S h ℓ : ℕ) : Prop where
  two_le_M : 2 ≤ M
  two_le_N : 2 ≤ N
  one_le_S : 1 ≤ S
  S_le_T : S ≤ T
  one_le_h : 1 ≤ h
  log_le : 4 * M * N * T ≤ 2 ^ ℓ

/-- The hypothesis of Theorem 3.3 on the algorithm: `T` queries, and space `S` unless `S = T`. -/
def Algorithm.Fits {X Y Out : Type} [Fintype X] [Fintype Out] (A : Algorithm X Y Out) (T S : ℕ) : Prop :=
  A.HasQueries T ∧ (S < T → A.HasSpace S)

/-- A collision is found with probability at most `W / N` (Theorem 3.3(a)). -/
def CollisionBound : Prop :=
  ∀ (M N T S h ℓ : ℕ) [NeZero N], Parameters M N T S h ℓ →
    ∀ A : CollisionFinder M N, A.Fits T S → collisionProb A ≤ W T S h ℓ / N

/-- A planted collision is noticed with advantage at most `W / M²` (Theorem 3.3(b)). -/
def PlantedBound : Prop :=
  ∀ (M N T S h ℓ : ℕ) [NeZero M] [NeZero N], Parameters M N T S h ℓ →
    ∀ A : Algorithm (Fin M) (Fin N) Bool, A.Fits T S → advantage A (plantedCollision _ _) (unif _) ≤ W T S h ℓ / M ^ 2

/-- More than `N²` positions are of almost no help (Proposition 6.18). -/
def LargeDomains : Prop :=
  ∀ (N T S : ℕ) [NeZero N] (p₀ : ℝ), 2 ≤ N →
    (∀ A : CollisionFinder (N ^ 2) N, A.Within T S → collisionProb A ≤ p₀) →
    ∀ (M : ℕ) (A : CollisionFinder M N), A.Within T S → collisionProb A ≤ p₀ + 27 * (2 * T + 2) ^ 3 / N ^ 2

/-- For `k ≤ 2S`, the probability of finding `k` disjoint collisions falls exponentially in `k` (Theorem 7.2(a)). -/
def ManyCollisionsBound : Prop :=
  ∀ (M N T S h ℓ k : ℕ) [NeZero N], Parameters M N T S h ℓ → 1 ≤ k → k ≤ 2 * S →
    ∀ A : Algorithm (Fin M) (Fin N) (Finset (Fin M × Fin M)), A.Fits T S →
      manyCollisionsProb k A ≤ (W T S h ℓ / (k ^ 2 * N)) ^ k

/-- The advantage in noticing a planted claw (Proposition 8.1(a)). The paper writes `Υ²` for `W / 10000`. -/
def ClawBound : Prop :=
  ∀ (M₁ M₂ N T S h ℓ : ℕ) [NeZero M₁] [NeZero M₂] [NeZero N], Parameters (M₁ + M₂) N T S h ℓ →
    ∀ A : Algorithm (Fin M₁ ⊕ Fin M₂) (Fin N) Bool, A.Fits T S →
      advantage A (plantedClaw _ _ _) (unif _) ≤ 45 * (W T S h ℓ / 10000) / (M₁ * M₂)

/-- The advantage against double encryption (Proposition 8.1(b)). -/
def DoubleEncryptionBound : Prop :=
  ∀ (M n T S h ℓ : ℕ) [NeZero M], Parameters M (M ^ 4) T S h ℓ →
    ∀ A : Equiv.Perm (Fin n) → Algorithm (Fin M) (Equiv.Perm (Fin n)) Bool, (∀ ϖ, (A ϖ).Fits T S) →
      doubleEncryptionAdvantage A ≤ W T S h ℓ / M ^ 2 + 2 / M

/-- The PRP/PRF switching lemma for bounded memory, and its analogue for two-to-one functions (Theorem 9.1). -/
def SwitchingBound : Prop :=
  ∀ (M T S h ℓ : ℕ) [NeZero M], Parameters M (M ^ 2) T S h ℓ → ∀ A : Algorithm (Fin M) (Fin M) Bool, A.Fits T S →
    advantage A (randomPermutation _) (unif _) ≤ 5 * W T S h ℓ * logb 2 M ^ 2 / M ∧
    (Even M → advantage A (randomTwoToOne _) (unif _) ≤ W T S h ℓ * logb 2 M / M)

end CollisionMemory
