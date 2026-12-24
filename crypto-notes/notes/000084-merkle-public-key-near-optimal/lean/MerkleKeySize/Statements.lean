import MerkleKeySize.Definitions

/-!
# What is proved

Throughout, the public key has `b` bits and the shared key has `κ` bits. The ciphertext has `l` bits where its length
matters, and is of an arbitrary type `CT` where it does not. The paper's `λ` is called `bits`.
-/

namespace MerkleKeySize
open Real

/-! ## The attack -/

/-- **Theorem 3.3 (the attack),** with `s` runs of Bob and fewer than `t` rehearsals. -/
def TheAttack : Prop :=
  ∀ (b κ W a : ℕ) (CT : Type) (E : KEM (BitString b) CT (BitString κ)), E.QueriesAtMost W → E.GenQueriesAtMost a →
    ∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
      let G := b * log 2
      E.Breakable ((s + 2 * t - 1) * W) (E.agreement - 2 * √(2 * G * a) / (exp 1 * s) - √(G / (2 * t)))

/-- **What the attack costs.** If key generation makes at most `a` queries, then `O(W √(ab) + Wb)` queries bring Eve within any
fixed distance of Alice. -/
def CostOfTheAttack : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b κ W a : ℕ) (CT : Type) (E : KEM (BitString b) CT (BitString κ)),
    E.QueriesAtMost W → E.GenQueriesAtMost a → 1 ≤ b →
      ∃ T : ℕ, T ≤ C * (W * √(a * b) + W * b) ∧ E.Breakable T (E.agreement - ε)

/-- **The headline.** With `O(W √(bW))` queries, Eve decrypts almost as often as Alice does. -/
def EveDecrypts : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b κ W : ℕ) (CT : Type) (E : KEM (BitString b) CT (BitString κ)),
    E.QueriesAtMost W → 1 ≤ b → b ≤ W → ∃ T : ℕ, T ≤ C * W * √(b * W) ∧ E.Breakable T (E.agreement - ε)

/-- **Security of order `W²` needs a public key of `Ω(W)` bits,** however long the ciphertext is. Security is meant in the
weakest sense: with `cW²` queries, Eve does not come within `ε` of Alice. -/
def QuadraticSecurityNeedsLinearKey : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ c' : ℝ, 0 < c' ∧ ∃ W₀ : ℕ, ∀ (b κ W : ℕ) (CT : Type) (E : KEM (BitString b) CT (BitString κ)),
    W₀ ≤ W → E.QueriesAtMost W → ¬E.Breakable ⌊c * W ^ 2⌋₊ (E.agreement - ε) → c' * W ≤ b

/-- **Security against `T` queries needs a public key of `Ω(T² / W³)` bits.** -/
def SecurityNeedsKeyLength : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b κ W T : ℕ) (CT : Type) (E : KEM (BitString b) CT (BitString κ)),
    1 ≤ b → 1 ≤ W → E.QueriesAtMost W → ¬E.Breakable T (E.agreement - ε) → (T : ℝ) ^ 2 / W ^ 3 ≤ C * b

/-- **Corollary 3.4 (the public key is long).** -/
def PublicKeyIsLong : Prop :=
  ∀ (b κ W : ℕ) (bits : ℝ) (CT : Type) (E : KEM (BitString b) CT (BitString κ)),
    W ≤ (2 : ℝ) ^ (bits - 7) → E.QueriesAtMost W → E.HasSecurity bits → E.failure ≤ 1 / 2 ^ 7 → 7 ≤ κ →
      min ((2 : ℝ) ^ (2 * bits) / W ^ 3) (2 ^ bits / W) / 70 ≤ b

/-- **Security is at most quadratic,** however long the messages are: `W = Ω(2 ^ (bits / 2))`. -/
def SecurityIsAtMostQuadratic : Prop :=
  ∀ (b κ W : ℕ) (bits : ℝ) (CT : Type) (E : KEM (BitString b) CT (BitString κ)),
    1 ≤ W → E.QueriesAtMost W → E.HasSecurity bits → E.failure ≤ 1 / 2 ^ 7 → 7 ≤ κ → (2 : ℝ) ^ bits ≤ 17 * W ^ 2

/-! ## Merkle's puzzles -/

/-- The number of puzzles that give `bits` bits of security, when each takes `W` queries to solve. -/
noncomputable def puzzleCount (bits : ℝ) (W : ℕ) : ℕ := ⌈(2 : ℝ) ^ (bits + 1) / W⌉₊

/-- The length of a tag, in bits. -/
noncomputable def tagLength (W : ℕ) : ℕ := ⌈logb 2 W⌉₊ + 8

/-- **Proposition 3.5 (Merkle's puzzles).** The public key has a tag for each puzzle, and the ciphertext is one tag. -/
def MerklePuzzles : Prop :=
  ∀ (bits : ℝ) (κ W : ℕ), (2 : ℝ) ^ ((bits + 1) / 2) ≤ W →
    ∃ E : KEM (BitString (puzzleCount bits W * tagLength W)) (BitString (tagLength W)) (BitString κ),
      E.QueriesAtMost W ∧ E.NonAdaptiveAlice W ∧ E.HasSecurity bits ∧ E.failure ≤ 1 / 2 ^ 7

/-- **At 128 bits of security** and `2^64.5` queries, Merkle's public key has `2.4 · 10²⁰` bytes, and `1.1 · 10¹⁶` bytes are
needed. -/
def KeySizeAt128Bits : Prop :=
  let W := ⌈(2 : ℝ) ^ (129 / 2 : ℝ)⌉₊
  let merkle := puzzleCount 128 W * tagLength W
  (∀ κ : ℕ, ∃ E : KEM (BitString merkle) (BitString (tagLength W)) (BitString κ),
    E.QueriesAtMost W ∧ E.HasSecurity 128 ∧ E.failure ≤ 1 / 2 ^ 7) ∧
  merkle ∈ Set.Icc (8 * (235 * 10 ^ 18)) (8 * (240 * 10 ^ 18)) ∧
  ∀ (b κ : ℕ) (CT : Type) (E : KEM (BitString b) CT (BitString κ)),
    E.QueriesAtMost W → E.HasSecurity 128 → E.failure ≤ 1 / 2 ^ 7 → 7 ≤ κ → 8 * (11 * 10 ^ 15) ≤ b

/-! ## A tiny key can still buy a little -/

/-- **Theorem 3.6 (a short public key).** For infinitely many `W`, a public key of `O(lg² W)` bits withstands
`W^(9/8) / lg⁴ W` queries. Our `ε` is the paper's `8ε`. -/
def ShortPublicKey : Prop :=
  ∀ (κ : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ W₀ : ℕ, ∃ W ≥ W₀, ∃ (b l : ℕ) (E : KEM (BitString b) (BitString l) (BitString κ)),
    E.QueriesAtMost W ∧ b ≤ C * logb 2 W ^ 2 ∧ l ≤ C * W * logb 2 W ∧ E.failure ≤ C * logb 2 W / W ∧
      E.Withstands ((W : ℝ) ^ (9 / 8 : ℝ) / logb 2 W ^ 4) ε

/-- **The term `W √(ab)` cannot be dropped from the cost of the attack:** `O(Wb)` queries are not always enough. -/
def FirstTermIsNeeded : Prop :=
  ∀ C κ : ℕ, 2 ≤ κ → ∃ (b l W : ℕ) (E : KEM (BitString b) (BitString l) (BitString κ)),
    1 ≤ W ∧ E.QueriesAtMost W ∧ ¬E.Breakable (C * W * (b + 1)) (E.agreement - 1 / 2)

/-! ## The total length, when Alice is non-adaptive -/

/-- **Against a non-adaptive Alice, `O(W (b + l))` queries are enough,** even if Bob is adaptive. So security against `T`
queries takes `Ω(T / W)` bits in total, and Merkle's puzzles with a key of `O(lg² W)` bits fall to `O(W lg² W)` queries. -/
def EveDecryptsIfAliceIsNonAdaptive : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ (b l κ W : ℕ) (E : KEM (BitString b) (BitString l) (BitString κ)),
    1 ≤ W → E.QueriesAtMost W → E.NonAdaptiveAlice W → E.Breakable (C * W * (b + l + 1)) (E.agreement - ε)

/-- **Theorem 3.7 (total length).** -/
def TotalLength : Prop :=
  ∀ (b l κ W : ℕ) (bits : ℝ) (E : KEM (BitString b) (BitString l) (BitString κ)),
    E.QueriesAtMost W → E.NonAdaptiveAlice W → E.HasSecurity bits → E.failure ≤ 1 / 2 ^ 7 → 7 ≤ κ →
      (2 : ℝ) ^ bits / (13 * W) - 8 ≤ b + l

/-- **Merkle's total length is optimal up to a logarithm at every level of security,** that is, for
`2 ^ ((bits + 1) / 2) ≤ W ≤ 2 ^ (bits - 7)`. On the left is the size of the scheme that `MerklePuzzles` gives in that range. -/
def MerkleTotalLengthIsNearlyOptimal : Prop :=
  ∀ (b l κ W : ℕ) (bits : ℝ) (E : KEM (BitString b) (BitString l) (BitString κ)), W ≤ (2 : ℝ) ^ (bits - 7) → 1 ≤ W →
    E.QueriesAtMost W → E.NonAdaptiveAlice W → E.HasSecurity bits → E.failure ≤ 1 / 2 ^ 7 → 7 ≤ κ →
      (puzzleCount bits W + 1) * tagLength W ≤ 140 * tagLength W * (b + l)

end MerkleKeySize
