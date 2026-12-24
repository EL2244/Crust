import ShannonKEM.GeneralForm.Failures
import ShannonKEM.GeneralForm.Corruptions
/-!
# The form of the theorems

The bounds of the theorem on classical attackers, and of the theorem on decryption failures for the
whole KEM. The numbers are in `ParameterSets.lean`.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Scheme
open Transform Sum

/-- The constants of the theorems for one parameter set. -/
structure Constants where
  /-- The bounds hold for assumed costs up to `2 ^ lgWmax`. -/
  lgWmax : ℕ
  /-- The reduction has the overhead `2 ^ lgG`. -/
  lgG : ℕ
  /-- It spends `2 ^ s` more steps for each ciphertext. -/
  s : ℕ
  /-- It spends `2 ^ u` more steps for each key. -/
  u : ℕ
  /-- The loss for a public key. -/
  ΦA : ℕ
  /-- The loss for a ciphertext. -/
  ΦB : ℕ
  /-- The mean failure probability of a key is at most `1 / 2 ^ f`. -/
  f : ℕ
  /-- The same for the worst of 2^32 keys. -/
  f' : ℕ
  /-- The same for every key that passes the overlap test. -/
  f'' : ℕ

/-- Free numbers that take the place of square roots. The infimum of `A / x + B / y + C / z` over
all weights is (√A + √B + √C)², and that of `N / σ + σ` is 2 √N. -/
structure Weights where
  (x y z σ : ℚ)
  ok : 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧ 0 < σ

/-- The scheme with `p` zero bits at the end of each ciphertext. The theorems hold for every `p`,
and ShannonKEM has `p = 0`. -/
def pad {lm : ℕ} (P : Encryption lm) (p : ℕ) : Encryption lm :=
  ⟨P.matrixBlocks, P.maskBlocks, P.coinBlocks, P.chainLength, P.blockNumber, P.Sk, P.Pk,
    P.Ct ⊕ Fin p, P.publicKey,
  fun x pk g c μ => Sum.elim (P.encrypt x pk g c μ) fun _ => 0, fun sk x g ct =>
    P.decrypt sk x g (ct ∘ inl)⟩

variable (R : Parameters) (C : Constants) (p : Weights)

/-- Decoding is hard at the cost `Wa` for the weight of the recipient's vectors, and at the cost
`Wb` for that of the sender's. -/
def Parameters.Assumption (n r Wa Wb : ℕ) : Prop :=
  DecodingIsHard Wa n r R.ta ∧ DecodingIsHard Wb n r R.tb

/-- The paper's T': the attacker's cost `T` and the overheads. The digest costs `e` and a hash query
`h`. -/
def Constants.totalCost (U S T h e : ℕ) : ℚ :=
  (T + 2 ^ C.lgG + S * (2 ^ C.s + e + h) + U * 2 ^ C.u : ℕ)

/-- The same in the game with corruptions, where a decapsulation query costs `d`. -/
def Parameters.totalCostWithCorruptions (U S T h d : ℕ) : ℚ :=
  (T + 2 ^ C.lgG + S * (2 ^ C.s + d + R.chainLength * h) + U * 2 ^ (C.u + 1) : ℕ)

/-- The bound on the mean of the largest failure probability among `U` keys. -/
def Constants.worstFailure (U : ℕ) : ℚ :=
  1 / 2 ^ if U ≤ 1 then C.f else if U ≤ 2 ^ 32 then C.f' else C.f''

/-- The advantage for each unit of cost, against `N` ciphertexts for `V` of the `U` keys. -/
def Parameters.advantagePerStep (Wa Wb U V N h : ℕ) : ℚ :=
  -- decoding a syndrome of a key
  V * C.ΦA / Wa / p.x +
  -- decoding a syndrome of a ciphertext
  N * C.ΦB / Wb / p.y +
  -- guessing a message
  102 / 100 * (V + N / p.σ + p.σ + 2) / (2 ^ R.lm * R.chainLength * h) / p.z +
  -- finding a ciphertext that fails to decrypt
  1004 / 1000 * C.worstFailure U / (R.chainLength * h) +
  -- guessing the bytes from which a key is derived
  V / 2 ^ 316

variable [Coding]

/-! ## Decryption failures -/

/-- Decaps returns the sender's key, except with probability `δ` over the hash function. This holds
for all random inputs of the two parties. -/
def Parameters.KeysAgree (δ : ℚ) : Prop :=
  ∀ (dig : R.encryption.withLongTag.Digest) (a b z : Bytes40)
    (w : SaltAndMessage R.lm → Bit), (Pr fun H =>
  let P := R.encryption.withLongTag
  let x := hashStream H 4 (R.keyBlocks + 1) a (zeroPad b)
  let pk := P.publicKey (P.matrix H (first40 (x 0))) fun j => x j.succ
  let c := P.coins H (first40 (x 0)) w
  let ct := P.encryptWith H (first40 (x 0)) pk c w
  P.decaps dig H (first40 (x 0)) (fun j => x j.succ) z False
    (dig.relabel (first40 (x 0)) pk (dig.relabel (first40 (x 0)) pk ct)) ≠
    P.sharedKey dig H (first40 (x 0)) pk (first40 (c 0)) ct) ≤ δ

/-- The failure bounds for decapsulation with a random key, for the worst of `U` keys, and for every
key that passes the overlap test. The term 2^-448 is for a second message that fits the tag, which
only a list decoder can meet. The term U/2^384 is for keys of which no draw passes the overlap
test. -/
def Parameters.FailureBounds : Prop :=
  R.KeysAgree (1 / 2 ^ C.f + 1 / 2 ^ 448) ∧
    (∀ U, R.encryption.withLongTag.WorstKeyFailure U (C.worstFailure U + U / 2 ^ 384)) ∧
    R.EveryKeyFailure (1 / 2 ^ C.f'')

/-! ## Classical attackers -/

/-- The advantage in the chosen-ciphertext game is at most `bound U S T h e`. -/
def Parameters.Secure (bound : (U S T h e : ℕ) → ℚ) : Prop := ∀ p,
  (pad R.encryption p).withLongTag.CcaSecure (n := R.keyBlocks) id bound

/-- The theorem on classical attackers, for the problem SD(n, r, ·). Outside the stated ranges the
bound is 1, which says nothing. -/
def Parameters.ClassicalSecurity (n r W W' level : ℕ) : Prop :=
  -- The general bound, for any assumed costs.
  (∀ Wa Wb p, 0 < Wa ∧ Wa ≤ 2 ^ C.lgWmax → 0 < Wb ∧ Wb ≤ 2 ^ C.lgWmax → R.Assumption n r Wa Wb →
    R.Secure fun U S T h e =>
      if S ≤ 2 ^ 64 then
        C.totalCost U S T h e * R.advantagePerStep C p Wa Wb U U S h + S * S / 2 ^ 318
      else 1) ∧
  -- With the costs u W and s W', an attack on u keys and s ciphertexts is no better than key search.
  ∀ u s, 0 < u ∧ u ≤ 2 ^ 10 → 0 < s ∧ s ≤ 2 ^ 20 → R.Assumption n r (u * W) (s * W') →
    R.Secure fun U S T h e => if U ≤ u ∧ S ≤ s then C.totalCost U S T h e / 2 ^ level else 1

/-- The advantage in the game with corruptions is at most `bound U S V N T h d`. -/
def Parameters.SecureWithCorruptions (bound : (U S V N T h d : ℕ) → ℚ) : Prop := ∀ p,
  (pad R.encryption p).withLongTag.CorruptionSecure (n := R.keyBlocks) id bound

/-- The same two bounds with corruptions. The assumed costs depend only on the `N` possible targets
and their `V` recipients. -/
def Parameters.ClassicalSecurityWithCorruptions (n r W W' level : ℕ) : Prop :=
  (∀ Wa Wb p, 0 < Wa ∧ Wa ≤ 2 ^ C.lgWmax → 0 < Wb ∧ Wb ≤ 2 ^ C.lgWmax → R.Assumption n r Wa Wb →
    R.SecureWithCorruptions fun U S V N T h d =>
      if N ≤ 2 ^ 64 then
        R.totalCostWithCorruptions C U S T h d *
          (R.advantagePerStep C p Wa Wb U V N h + U / 2 ^ 325) + S * S / 2 ^ 317
      else 1) ∧
  ∀ v s, 0 < v ∧ v ≤ 2 ^ 10 → 0 < s ∧ s ≤ 2 ^ 20 → R.Assumption n r (v * W) (s * W') →
    R.SecureWithCorruptions fun U S V N T h d =>
      if (U ≤ 2 ^ 40 ∧ S ≤ 2 ^ 64) ∧ V ≤ v ∧ N ≤ s then
        R.totalCostWithCorruptions C U S T h d / 2 ^ level
      else 1

end ShannonKEM.Scheme
