import AdviceCollisions.Definitions

/-!
# Quantum and precomputation speed-ups for hash collisions do not multiply

There are `N` chaining values and `M` blocks. The birthday attack finds a collision in `T` queries with probability about
`T² / N`. A quantum computer multiplies this by `T`. Advice of size `S` multiplies it by `S`, if the messages may be `T` blocks
long. With both, the factor is only `S + T`.

The upper bounds hold for every `M`. The attacks assume that there are at least `N` blocks, as in Section 2.

`Main.lean` proves every statement in this file, with no hypotheses.
-/

noncomputable section
namespace AdviceCollisions
open Filter

local notation "lg" => Real.logb 2

/-! ## The upper bound -/

/-- **The gains only add.** With `S` qubits of advice and `T` quantum queries, a collision of up to `T` blocks is found with
probability at most `(S + T) T² / N ^ (1 - o(1))`. -/
def GainsOnlyAdd : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ (M S T : ℕ) (A : Adversary (ZMod N) (Fin M) S T),
    A.success (B := T) ≤ (S + T) * T ^ 2 / (N : ℝ) ^ (1 - δ)

/-- The bound of Theorem 4.2, which comes from an induction with `h` levels. -/
def bound (N S T h : ℕ) : ℝ :=
  (min S T : ℝ) ^ (2 / h : ℝ) * (2 ^ 14 * lg N) ^ (2 * h + 16) * ((S * T ^ 2 + T ^ 3) / N)

/-- **Theorem 4.2.** The paper takes the group `ZMod N`. Here it is any abelian group, so a query may also XOR its answer. -/
def ExplicitBound : Prop :=
  ∀ (V Block : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block] (S T B h : ℕ),
    16 ≤ Fintype.card V → 1 ≤ S → 1 ≤ T → B ≤ T → 1 ≤ h →
      ∀ A : Adversary V Block S T, A.success B ≤ bound (Fintype.card V) S T h

/-- **Corollary 4.3.** The loss is `2 ^ O(√(lg N lg lg N))`. -/
def SubpolynomialLoss : Prop :=
  ∃ c : ℝ, ∀ (N M S T B : ℕ) [NeZero N], 16 ≤ N → B ≤ T → ∀ A : Adversary (ZMod N) (Fin M) S T,
    A.success B ≤ 2 ^ (c * √(lg N * lg (lg N))) * ((S * T ^ 2 + T ^ 3) / N)

/-! ## The rest of Table 1

These are known results, which the paper recalls in Sections 1 and 2. The first row of the table is the case `S = 0`, of these
and of `GainsOnlyAdd`. -/

/-- **The quantum attack** fills a table with `T` targets from its queries, or with `S / lg N` targets from its advice, and runs
Grover's search. It attains the exponent of the upper bound, with two blocks and classical advice. -/
def QuantumAttack : Prop :=
  ∃ c > (0 : ℝ), ∀ (N M S T : ℕ) [NeZero N], 16 ≤ N → N ≤ M → ∃ A : Adversary (ZMod N) (Fin M) S T,
    A.HasClassicalAdvice ∧ c * min 1 ((T + S / lg N) * T ^ 2 / N) ≤ A.success (B := 2)

/-- **The classical attack** is the birthday attack, or a walk into one of `S / lg N` precomputed chains. -/
def ClassicalAttack : Prop :=
  ∃ c > (0 : ℝ), ∀ (N M S T : ℕ) [NeZero N], 16 ≤ N → N ≤ M → 2 ≤ T → ∃ A : ClassicalAdversary (ZMod N) (Fin M) S T,
    c * min 1 ((1 + S / lg N) * T ^ 2 / N) ≤ A.success (B := T)

/-- No classical adversary does much better. -/
def ClassicalBound : Prop :=
  ∃ C : ℝ, ∀ (N M S T : ℕ) [NeZero N] (A : ClassicalAdversary (ZMod N) (Fin M) S T),
    A.success (B := T) ≤ C * ((1 + S) * T ^ 2 / N)

/-! ## With two blocks the gains do multiply

A classical adversary cannot fit a chain into two blocks. Advice then gains it only `1 + S / T`, and the product of this with the
quantum gain `T` is the `S + T` of `QuantumAttack`. The paper cites these two results from Akshima, Cash, Drucker and Wee. -/

/-- The adversary tries `T` edges out of the salt, against one another or against `S / lg N` stored targets. -/
def ClassicalTwoBlockAttack : Prop :=
  ∃ c > (0 : ℝ), ∀ (N M S T : ℕ) [NeZero N], 16 ≤ N → N ≤ M → 2 ≤ T → ∃ A : ClassicalAdversary (ZMod N) (Fin M) S T,
    c * min 1 ((T + S / lg N) * T / N) ≤ A.success (B := 2)

/-- No classical adversary does much better with two blocks. (Even without queries, a guess is right with probability `1 / N`.) -/
def ClassicalTwoBlockBound : Prop :=
  ∃ C : ℝ, ∀ (N M S T : ℕ) [NeZero N], 16 ≤ N → 1 ≤ T → ∀ A : ClassicalAdversary (ZMod N) (Fin M) S T,
    A.success (B := 2) ≤ C * lg N * ((S + T) * T / N)

/-! ## The conclusions of Section 1 -/

/-- **If long messages are allowed, both resources give no better exponent than the more useful one.** Up to a factor `N ^ o(1)`,
every adversary is matched by a quantum one without advice or by a classical one with advice. -/
def OneResourceIsEnough : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M S T : ℕ, N ≤ M → 2 ≤ T →
    ∃ (quantum : Adversary (ZMod N) (Fin M) 0 T) (classical : ClassicalAdversary (ZMod N) (Fin M) S T),
      ∀ A : Adversary (ZMod N) (Fin M) S T,
        A.success (B := T) ≤ (N : ℝ) ^ δ * max (quantum.success (B := T)) (classical.success (B := T))

/-- **Neither longer messages, of up to `T` blocks, nor quantum advice help.** Up to a factor `N ^ o(1)`, every adversary is matched
by one that has classical advice and finds a collision of two blocks. -/
def TwoBlocksAndClassicalAdviceAreEnough : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M S T : ℕ, N ≤ M →
    ∃ simple : Adversary (ZMod N) (Fin M) S T, simple.HasClassicalAdvice ∧
      ∀ A : Adversary (ZMod N) (Fin M) S T, A.success (B := T) ≤ (N : ℝ) ^ δ * simple.success (B := 2)

/-- **Long messages have a higher threshold than `S T² B ≈ N`,** which Agrawal, Ghoshal and Koppula conjecture for `B` blocks. If
`B ≥ N ^ γ` and `T³ ≤ N ^ (1 - γ)`, then the probability of success at `S T² B ≤ N ^ (1 + o(1))` is at most `N ^ (-γ + o(1))`. -/
def LongMessagesHaveAHigherThreshold : Prop :=
  ∀ γ > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M S T B : ℕ, B ≤ T →
    (N : ℝ) ^ γ ≤ B → (T : ℝ) ^ 3 ≤ (N : ℝ) ^ (1 - γ) → (S * T ^ 2 * B : ℝ) ≤ (N : ℝ) ^ (1 + δ) →
      ∀ A : Adversary (ZMod N) (Fin M) S T, A.success B ≤ (N : ℝ) ^ (2 * δ - γ)

/-- **For `S = T`, a collision costs `N ^ (1/3 - o(1))` queries even with both resources.** The earlier bound allows `N ^ (1/4)`. -/
def CubeRootIsNeeded : Prop :=
  ∀ p > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ (M T : ℕ) (A : Adversary (ZMod N) (Fin M) T T),
    p ≤ A.success (B := T) → (N : ℝ) ^ (1 / 3 - δ) ≤ T

/-- Either resource alone brings the cost of a constant probability of success down to `N ^ (1/3 + o(1))` queries. With neither,
it is about `N ^ (1/2)`, by `ClassicalBound` and `ClassicalAttack` at `S = 0`. -/
def CubeRootIsEnough : Prop :=
  ∃ p > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M T : ℕ, N ≤ M → (N : ℝ) ^ (1 / 3 + δ) ≤ T →
    (∃ quantum : Adversary (ZMod N) (Fin M) 0 T, p ≤ quantum.success (B := T)) ∧
      ∃ classical : ClassicalAdversary (ZMod N) (Fin M) T T, p ≤ classical.success (B := T)

/-! ## The limits of the theorem (Section 4) -/

/-- The length of the messages cannot be left unrestricted: `N` equal blocks always collide with `N + N!` of them. -/
def LongMessagesCollide : Prop :=
  ∀ (N M : ℕ) [NeZero N] (H : ZMod N × Fin M → ZMod N) (salt : ZMod N) (m : Fin M),
    IsCollision (N + N.factorial) H salt (List.replicate N m, List.replicate (N + N.factorial) m)

/-- For hash values of up to 4000 bits, the formula of Theorem 4.2 never beats both `1` and the earlier bound, which is taken
to be `S T³ / N` with no further factor. -/
def NothingNewAtRealSizes : Prop :=
  ∀ N S T h : ℕ, 16 ≤ N → lg N ≤ 4000 → 1 ≤ h → min 1 (S * T ^ 3 / N : ℝ) ≤ bound N S T h

/-! ## Tests of the model

These are not results of the paper. `QuantumAttack` is a further test: the model can run Grover's search and read its advice. -/

/-- `success` is a probability, and allowing longer messages can only raise it. -/
def SuccessIsProbability : Prop :=
  ∀ (N M S T : ℕ) [NeZero N] (A : Adversary (ZMod N) (Fin M) S T), Monotone A.success ∧ ∀ B, 0 ≤ A.success B ∧ A.success B ≤ 1

/-- A classical adversary is a special case of a quantum one. -/
def QuantumCoversClassical : Prop :=
  ∀ (N M S T : ℕ) [NeZero N], 1 ≤ M → ∀ A : ClassicalAdversary (ZMod N) (Fin M) S T,
    ∃ A' : Adversary (ZMod N) (Fin M) S T, A'.HasClassicalAdvice ∧ A'.success = A.success

end AdviceCollisions
