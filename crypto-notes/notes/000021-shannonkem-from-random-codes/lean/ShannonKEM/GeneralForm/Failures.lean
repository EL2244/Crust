import ShannonKEM.GeneralForm.Encryption
/-!
# Bounds on decryption failures

The bound is stated three times, each time closer to the KEM: for the message code alone, for the
decoder inside the encryption scheme, and for decryption. `Bounds.lean` adds decapsulation.
-/
noncomputable section
namespace ShannonKEM.Slots
open Classical Sum Scheme

/-- The probability that the message `μ` is not decodable, for the vectors `e` of a key and the
decoding table `T`. It is taken over the values hashed from the tag and over the sender's vectors of
weight `t`. -/
def MessageCode.failureProb (C : MessageCode) (T : ℕ → ℕ → Bit) {lm : ℕ} (k t : ℕ)
    (e : Table (Fin C.l) (Fin k ⊕ Fin k)) (μ : Fin lm → Bit) : ℚ :=
  avg fun g : C.Masks => Pr fun x =>
    ¬ C.Decodable (C.read g) T (C.received (C.read g) T e (sampleVectors k _ t x) μ) μ

/-- There is a bound `d` on the failure probability of each key, for all decoding tables and
messages. Its mean over keys is at most `δ`. It is at most `δ'` for *every* key that passes the
overlap test. It exceeds `δ''` for at most a fraction `ε` of the keys. And all 100 draws fail the
overlap test with probability at most 2^-384. -/
def MessageCode.FailureBounds (C : MessageCode) (k ta tb lm : ℕ) (K : OverlapBounds)
    (δ δ' δ'' ε : ℚ) : Prop :=
  ∃ d : Samples C.l ta → ℚ,
    (∀ x T (μ : Fin lm → Bit), C.failureProb T k tb (sampleKey k K x) μ ≤ d x) ∧
  avg d ≤ δ ∧ (∀ x, PassesOverlapTest K (sampleKey k K x) → d x ≤ δ') ∧
    (Pr fun x => δ'' < d x) ≤ ε ∧
    (Pr fun x : Samples C.l ta => ¬ PassesOverlapTest K (sampleKey k K x)) ≤ 1 / 2 ^ 384

end ShannonKEM.Slots

namespace ShannonKEM.Scheme
open Classical Sum Transform
variable (R : Parameters) [Coding]

/-- The probability, over masks and coins, that the message is not among the decoder's
candidates. -/
def Parameters.missProb (sk : R.encryption.Sk) (A : Fin R.encryption.matrixBlocks → Block)
    (μ : Fin R.lm → Bit) : ℚ :=
  avg fun g => Pr fun c => μ ∉ Coding.list R (R.decodingTable sk A) g
    (R.strip sk (R.encryption.encrypt A (R.encryption.publicKey A sk) g c μ ∘ inl))

/-- The same three bounds as in `MessageCode.FailureBounds`, for this probability and for all
matrices and messages. -/
def Parameters.MissBounds (δ δ' δ'' ε : ℚ) : Prop :=
  ∃ d : R.encryption.Sk → ℚ, (∀ sk A μ, R.missProb sk A μ ≤ d sk) ∧ avg d ≤ δ ∧
  (∀ sk, Slots.PassesOverlapTest R.check (R.keyVectors sk) → d sk ≤ δ') ∧ (Pr fun sk => δ'' < d sk) ≤ ε

/-- Decryption fails with probability at most `δ`, for every key that passes the overlap test, every
matrix and every message. -/
def Parameters.EveryKeyFailure (δ : ℚ) : Prop :=
  ∀ sk : R.encryption.Sk, Slots.PassesOverlapTest R.check (R.keyVectors sk) → ∀ A m,
    R.encryption.withLongTag.failureProb sk A m ≤ δ

end ShannonKEM.Scheme
