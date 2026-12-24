import ShannonKEM.GeneralForm.Bounds
/-!
# The hypotheses of the theorems can be met

The games charge a decapsulation query the cost of certain circuits, and the theorems concern every
admissible decoder. This file states that such circuits and decoders exist.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Scheme
open Transform

/-! ## The digest -/

/-- The inputs of a hash tree with eight leaves. Each input bit of a leaf is a bit of a string with
the positions `J`, or a constant. The root reads a string with the positions `I`, the leaves, and
constants. -/
structure HashTree (B I J : Type) where
  leaf : Fin 8 → B → J ⊕ Bit
  root : B → (I ⊕ Fin 8 × Fin 512) ⊕ Bit

/-- The value of the root. -/
def HashTree.value {B I J : Type} (T : HashTree B I J) (G : LongHash B) (p : I → Bit)
    (s : J → Bit) : Block :=
  G (Sum.elim (Sum.elim p fun (l, i) => G (Sum.elim s id ∘ T.leaf l) ⟨i, by omega⟩) id ∘ T.root)

/-- The digest of the specification: one tree gives `pkh`, and another hashes `pkh` and the
ciphertext. -/
def specifiedDigest {lm : ℕ} (P : Encryption lm) {B : Type}
    (σ : HashTree B Empty (Fin 320 ⊕ P.Pk)) (τ : HashTree B (Fin 512) P.Ciphertext)
    (G : LongHash B) : P.Digest where
  pkh x i := σ.value G nofun x ⟨i, by omega⟩
  rest x i := τ.value G (x ∘ .inl) (((x ∘ .inr) ∘ .inr) ∘ .inr) ⟨i, by omega⟩

/-- This digest costs 18 queries and 516 gates, however its inputs are arranged. A digest that a
fixed circuit computes is covered too, at the cost of that circuit. -/
def DigestIsCovered : Prop := ∀ (lm : ℕ) (P : Encryption lm) (B : Type) (h' : ℕ),
  (∀ σ τ, P.OracleDigestCost (fun _ G => G) (specifiedDigest P (B := B) σ τ) h' (18 * h' + 516)) ∧
    ∀ via dig e, P.DigestCost dig e → P.OracleDigestCost (B := B) via (fun _ => dig) h' e

/-! ## Decoders that return one message -/

open Classical Sum
section
variable (R : Parameters)

/-- A function from the decoding table, the masks and the received bits to a message. -/
abbrev Parameters.Decoder : Type :=
  Table (Fin R.slots) (Fin R.la) → (Fin R.maskBlocks → Block) → Table (Fin R.lb) (Fin R.la) →
    Fin R.lm → Bit

variable (dec : R.Decoder)

/-- A circuit of `c` gates computes `dec`. -/
def Parameters.Computes (c : ℕ) : Prop :=
  ∃ M : Program Empty Empty (Fin R.lm)
    (Fin R.maskBlocks × Fin 1088 ⊕ (Fin R.slots ⊕ Fin R.lb) × Fin R.la), IsCircuit M ∧ M.cost 1 ≤ c ∧
  ∀ (T : Table _ _) g y m,
    M.run id (Sum.elim (fun p => g p.1 p.2) fun p => Sum.elim T y p.1 p.2) m = dec T g y

variable [Coding]

/-- The message of `dec` is the only candidate, and it is returned without a look at the tag. -/
def Parameters.Returns : Prop :=
  ∀ T g y, Coding.list R T g y = [dec T g y] ∧ ∀ fits, Coding.take R T g y fits = dec T g y

/-- The recipient decodes one message, encrypts it again and compares, as in the paper. -/
def Parameters.Untested : Prop := ∀ p H seed (sk : R.encryption.Sk) ct,
  let P := (pad R.encryption p).withLongTag
  let w := Sum.elim ((ct ∘ inl) ∘ inl)
    (dec (R.decodingTable sk (P.matrix H seed)) (P.masks H ((ct ∘ inl) ∘ inr))
    (R.strip sk ((((ct ∘ inr) ∘ inr) ∘ inl) ∘ inl)))
  P.decryptAndCheck H seed sk ct = if P.encryptWith H seed (P.publicKey (P.matrix H seed) sk)
    (P.coins H seed w) w = ct then fun o => o.elim 1 (first40 (P.coins H seed w 0)) else fun _ => 0

/-- A circuit of `c` gates decrypts, given the secret vectors, the matrix, the masks and the
ciphertext. -/
def Parameters.Direct (c : ℕ) : Prop :=
  ∃ P : Program Empty Empty (Fin R.lm)
    (Fin R.la × Fin R.k2 ⊕
    (Fin R.encryption.matrixBlocks ⊕ Fin R.encryption.maskBlocks) × Fin 1088 ⊕
    R.encryption.withLongTag.Ct), IsCircuit P ∧ P.cost 1 ≤ c ∧
  ∀ (sk : R.encryption.Sk) (x : _ → Block) g ct fits m,
    P.run id (Sum.elim (fun (i, r) => R.keyVectors sk i (inr r))
    (Sum.elim (fun (j, b) => Sum.elim x g j b) ct)) m = R.encryption.withLongTag.decrypt sk x g ct fits

end

/-- Every function that returns each decodable message is an admissible decoder. With any of them
the keys agree except with probability `1 / 2 ^ f`, and decryption costs `s` gates more than the
decoder. One of them is a circuit of `c` gates. -/
def SingleMessageDecoders (D : Slots.MessageCode) (k ta tb lm kc : ℕ) (K : OverlapBounds)
    (f s c : ℕ) : Prop :=
  let R := parametersOf D k ta tb lm kc K
  (∀ dec : R.Decoder,
    (∀ T g y μ, D.Decodable (streams D g) (tableLines T) (flat y) μ → dec T g y = μ) → ∃ C,
    Admissible D k ta tb lm kc K C ∧ @Parameters.Returns R dec C) ∧
  (∀ [C : Coding] (dec : R.Decoder), Admissible D k ta tb lm kc K C → R.Returns dec →
    R.Untested dec ∧ R.KeysAgree (1 / 2 ^ f) ∧ ∀ e, R.Computes dec e → R.Direct (s + e)) ∧
  ∃ C dec, Admissible D k ta tb lm kc K C ∧ @Parameters.Returns R dec C ∧ R.Computes dec c

end ShannonKEM.Scheme
