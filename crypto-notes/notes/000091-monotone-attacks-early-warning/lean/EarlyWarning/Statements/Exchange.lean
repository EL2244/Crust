import EarlyWarning.Definitions.Exchange
import EarlyWarning.Definitions.Hardness

/-!
# The key exchange (Sections 8 and 9)
-/

namespace EarlyWarning

/-! ## Correctness and sizes -/

/-- **Proposition 8.1.** The recipient recovers the secret with probability at least 0.863, whatever the hash functions are. With
random ones, it accepts another polynomial with probability at most `2 ^ (-512)`. -/
def AttemptSucceeds : Prop :=
  (∀ O, 0.863 ≤ (attempt O).pr fun a => a.recovered = some a.secret) ∧
  (((unif Hashes).bind attempt).pr fun a => a.succeeded ∧ a.recovered ≠ some a.secret) ≤ 1 / 2 ^ 512

/-- **Section 8.1.** The exchange almost always ends with the same key on both sides, after at most 1.16 attempts on average. -/
def PartiesAgree : Prop :=
  (((unif Hashes).bind exchange).pr fun run => ¬∃ a ∈ run, a.recipientKey = some a.senderKey) < 1 / 2 ^ 286 ∧
  (((unif Hashes).bind exchange).ex fun run => run.length) ≤ 1.16

/-- A value is determined by its words, each word fits into two bytes, and together they take `bytes` bytes. -/
def TakesBytes (α : Type) [Words α] (bytes : ℕ) : Prop :=
  Function.Injective (Words.write (α := α)) ∧ (∀ (x : α) p, Words.write x p < 2 ^ 16) ∧ 2 * size α = bytes

/-- **Section 8.1.** An attempt sends about 2 MB. -/
def MessageSizes : Prop := TakesBytes PublicKey 983072 ∧ TakesBytes Ciphertext 983554

/-! ## Security -/

/-- **Theorem 9.1.** If decoding costs `2 ^ 162`, then the exchange has 128 bits of security against eavesdroppers. The bound
`2 ^ 38` is the least value that the paper allows for `T₀`. -/
def Security : Prop :=
  ∀ ops, DecodingCosts ops (2 ^ 162) → ∀ A T, 2 ^ 38 ≤ T → RunsWithHashes ops A T → advantage A ≤ T / 2 ^ 128

/-- **Theorem 9.4.** A splitting test of `2 ^ 60` steps detects every message-recovery attack with iterations of `2 ^ 40.5` steps and
monotone work factor at most `2 ^ 167`. An attack with that running time on which the test is not quiet gives a distinguisher
with advantage about `2 ^ (-v)` for each of its steps. The `2 ^ 37`, where the paper has `T₁`, is its time to make the messages. -/
def TestOnTheExchange : Prop :=
  ∀ (Coins : Type) (coins : Law Coins), let test := (messageRecovery coins).splittingTest exchangePlan
    test.CallsAtMost (affordableCalls 60 40.5) ∧ ∀ A : RecoveryAttack Coins,
      ((messageRecovery coins).MonotoneWorkFactorLE A 40.5 167 → Detects test A) ∧
      ∀ ops, RunsWithHashes ops (fun O messages => coins.map fun c => A (O, messages, c)) (2 ^ (40.5 : ℝ)) → ¬IsQuietOn test A →
        ∃ v : ℕ, v ≤ 120 ∧ ∃ D, RunsIn ops D (2 ^ (40.5 : ℝ) + 2 ^ 37) ∧ 2 ^ (40.5 - v : ℝ) < distinguishes D v

end EarlyWarning
