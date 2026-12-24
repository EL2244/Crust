import BackdooredHashes.Definitions
import Shared.Cryptography.Definitions.Levels
import Shared.LinearAlgebra.Definitions.Growth

/-!
# The XOR of two backdoored random oracles is a secure hash function

The paper's results. All are unconditional. In the asymptotic ones, `κ` is the security parameter, such as the input
length `log N`. `PolyBounded f` says that `f κ ≤ poly(κ)`, and `Negligible` is Mathlib's `SuperpolynomialDecay`.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography Shared

/-! ## The backdoors can be faked -/

/-- The simulator's budget `n⁶ / ε⁴`, where `n = q + ⌈log₂ (1 / ε)⌉`. -/
def queryBound (q : ℕ) (ε : ℝ) : ℝ := (q + ⌈Real.logb 2 (1 / ε)⌉₊ : ℕ) ^ 6 / ε ^ 4

/-- **Theorem 1.1.** For tables of every size, one simulator, which never makes more than `n⁶ / ε⁴` queries, keeps the
advantage of every distinguisher that receives `q` bits at most `30 ε`. -/
def XorIsIndifferentiable : Prop :=
  ∀ (N m q : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
    ∃ S : BackdoorSimulator N m, ∀ D : Distinguisher N m,
      QueriesAtMost S D (queryBound q ε) ∧ (ReceivesAtMost D q → advantage S D ≤ 30 * ε)

/-! ## Security carries over from a random oracle -/

/-- **Corollary 9.1.** If a game and an attacker with both backdoors together receive at most `q` bits, then an attacker
with `n⁶ / ε⁴` queries wins against a random oracle with the same probability, up to `30 ε`. -/
def GamesTransfer : Prop :=
  ∀ (N m q : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
    ∀ (Message Reply : Type) (G : SingleStageGame N m Message Reply)
      (A : Attacker Message Reply (Query N m) (List Bit)),
      (∀ e ∈ (playBackdoored G A).support, e.evaluations * m + (e.queries.map Query.bits).sum ≤ q) →
      ∃ B : Attacker Message Reply (Fin N) (Word m),
        (∀ e ∈ (playRandomOracle G B).support, e.queries.length ≤ queryBound q ε) ∧
        |winning (playRandomOracle G B) - winning (playBackdoored G A)| ≤ 30 * ε

section
variable {N m : ℕ → ℕ} {Message Reply : ℕ → Type} (G : ∀ κ, SingleStageGame (N κ) (m κ) (Message κ) (Reply κ))

/-- With polynomially many queries to a random oracle and unlimited time, no attacker wins more than negligibly more
often than `baseline`, which is typically `0` or `1 / 2`. -/
def SecureWithRandomOracle (baseline : ℕ → ℝ) : Prop :=
  ∀ (B : ∀ κ, Attacker (Message κ) (Reply κ) (Fin (N κ)) (Word (m κ))) (t : ℕ → ℕ), PolyBounded t →
    (∀ κ, ∀ e ∈ (playRandomOracle (G κ) (B κ)).support, e.queries.length ≤ t κ) →
    Negligible fun κ => max 0 (winning (playRandomOracle (G κ) (B κ)) - baseline κ)

/-- The same holds with the XOR in place of the random oracle, for attackers that receive polynomially many bits from
the hash functions and their backdoors. -/
def SecureWithBackdoors (baseline : ℕ → ℝ) : Prop :=
  ∀ (A : ∀ κ, Attacker (Message κ) (Reply κ) (Query (N κ) (m κ)) (List Bit)) (q : ℕ → ℕ), PolyBounded q →
    (∀ κ, ∀ e ∈ (playBackdoored (G κ) (A κ)).support, (e.queries.map Query.bits).sum ≤ q κ) →
    Negligible fun κ => max 0 (winning (playBackdoored (G κ) (A κ)) - baseline κ)

end

/-- **Corollary 9.2.** Let the output length `m`, and the number `t` of the game's evaluations of the hash function, be
polynomial. If the game is secure with a random oracle, it is secure with the XOR of two backdoored ones. -/
def SecurityTransfers : Prop :=
  ∀ (N m t : ℕ → ℕ), PolyBounded m → PolyBounded t →
    ∀ (Message Reply : ℕ → Type) (G : ∀ κ, SingleStageGame (N κ) (m κ) (Message κ) (Reply κ)) (baseline : ℕ → ℝ),
      (∀ κ, ∀ g ∈ (G κ).support, g.CostsAtMost (fun query => if query.isLeft then 1 else 0) (t κ)) →
      SecureWithRandomOracle G baseline → SecureWithBackdoors G baseline

/-! ## The three standard properties

Each holds against attackers who have both backdoors and receive polynomially many bits. The conditions on `N` and `m`
are those that a random oracle needs: guessing an input, or hitting an output by chance, must be unlikely. -/

/-- **The XOR is one-way.** -/
def XorIsOneWay : Prop :=
  ∀ (N m q : ℕ → ℕ) [∀ κ, NeZero (N κ)], PolyBounded m → PolyBounded q →
    (Negligible fun κ => 1 / N κ) → (Negligible fun κ => 1 / 2 ^ m κ) →
    ∀ A : ∀ κ, Word (m κ) → Attack (N κ) (m κ) (Fin (N κ)), (∀ κ y, (A κ y).ReceivesAtMost (q κ)) →
      Negligible fun κ => inversionProbability (A κ)

/-- **The XOR is pseudorandom.** -/
def XorIsPseudorandom : Prop :=
  ∀ (N m q : ℕ → ℕ) [∀ κ, NeZero (N κ)], PolyBounded m → PolyBounded q → (Negligible fun κ => 1 / N κ) →
    ∀ A : ∀ κ, Word (m κ) → Attack (N κ) (m κ) Bool, (∀ κ y, (A κ y).ReceivesAtMost (q κ)) →
      Negligible fun κ => pseudorandomnessAdvantage (A κ)

/-- **The XOR is collision resistant.** -/
def XorIsCollisionResistant : Prop :=
  ∀ N m q : ℕ → ℕ, PolyBounded m → PolyBounded q → (Negligible fun κ => 1 / 2 ^ m κ) →
    ∀ A : ∀ κ, Attack (N κ) (m κ) (Fin (N κ) × Fin (N κ)), (∀ κ, (A κ).ReceivesAtMost (q κ)) →
      Negligible fun κ => collisionProbability (A κ)

/-! ## Every simulator is sometimes caught -/

/-- **Theorem 1.2.** One distinguisher, with one construction query and `2 κ + 2` one-bit backdoor queries, has
advantage `1 / (16 κ T)` against every simulator with `T` queries. -/
def EverySimulatorIsCaught : Prop :=
  ∀ κ m : ℕ, 1 ≤ κ → 1 ≤ m →
    ∃ D : Distinguisher (2 ^ κ) m, (∀ d ∈ D.support, AsksOnly d 1 (2 * κ + 2)) ∧
      ∀ (S : BackdoorSimulator (2 ^ κ) m) (T : ℝ), 1 ≤ T → T ≤ 2 ^ κ / 2 → QueriesAtMost S D T →
        1 / (16 * κ * T) ≤ advantage S D

/-- **The error cannot be negligible** with polynomially many queries, even if the simulator depends on the
distinguisher. -/
def ErrorIsNotNegligible : Prop :=
  ∀ m : ℕ → ℕ, (∀ κ, 1 ≤ m κ) →
    ∃ D : ∀ κ, Distinguisher (2 ^ κ) (m κ), (∀ κ, ReceivesAtMost (D κ) (m κ + 2 * κ + 2)) ∧
      ∀ (S : ∀ κ, BackdoorSimulator (2 ^ κ) (m κ)) (T : ℕ → ℕ), PolyBounded T → (∀ κ, QueriesAtMost (S κ) (D κ) (T κ)) →
        ¬Negligible fun κ => advantage (S κ) (D κ)

/-- **Proposition 10.1.** The halving attack with `r` parities, `k` halvings and `p` construction queries. -/
def HalvingAttack : Prop :=
  ∀ N m r p k : ℕ, 1 ≤ m → 1 ≤ r → 1 ≤ p → r * p * 2 ^ k ≤ N →
    ∃ D : Distinguisher N m, (∀ d ∈ D.support, AsksOnly d p (2 * r + 2 * k)) ∧ realWorld D = 1 ∧
      ∀ S : BackdoorSimulator N m, QueriesAtMost S D (r * p * 2 ^ k / 2) → 1 / 2 ^ (k + 2) ≤ advantage S D

/-- **Remark 10.2.** For one-bit outputs, a simulator with the guarantee of Theorem 1.1 needs `Ω(q² / ε)` queries. -/
def QuadraticLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (N q : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 120 → 4 * Real.logb 2 (1 / ε) ≤ q → (q : ℝ) ^ 2 / ε ≤ N →
    ∃ D : Distinguisher N 1, ReceivesAtMost D q ∧
      ∀ S : BackdoorSimulator N 1, QueriesAtMost S D (c * q ^ 2 / ε) → 30 * ε < advantage S D

/-! ## The hash functions must be single tables -/

/-- The Merkle–Damgård iteration of the compression function `h`, from the initial value `iv`. The map `input` writes a
chaining value and a block of `b` bits as an input of `h`. -/
def iterated {N m b : ℕ} (input : Word m × Word b → Fin N) (h : Table N m) (iv : Word m) (message : List (Word b)) :
    Word m :=
  message.foldl (fun chain block => h (input (chain, block))) iv

/-- **Section 1.2, after Joux.** If the two tables are compression functions and are iterated, then two backdoor queries
with short answers always find a collision in the XOR, between two messages of `m + 1` blocks, whatever padding is
appended to both. As usual, a block is longer than a chaining value. -/
def IterationIsBroken : Prop :=
  ∀ N m b : ℕ, m < b → ∀ (input : Word m × Word b → Fin N) (iv : Fin 2 → Word m),
    ∃ A : QueryAlg (Query N m) (List Bit) ((Fin (m + 1) → Word b) × (Fin (m + 1) → Word b)),
      A.AtMost 2 ∧ A.CostsAtMost Query.bits (2 * (m + 1) * (b + 1)) ∧ ∀ H : Fin 2 → Table N m,
        let hash M := iterated input (H 0) (iv 0) M + iterated input (H 1) (iv 1) M
        let (M, M') := A.run (oracles H)
        M ≠ M' ∧ ∀ padding, hash (List.ofFn M ++ padding) = hash (List.ofFn M' ++ padding)

end BackdooredHashes
