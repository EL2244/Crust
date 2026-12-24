import ShannonKEM.Definitions.QuantumAttackers
/-!
# Key encapsulation, hybrids, and the chosen-ciphertext game

As in ShannonKEM, a string of type `Bits ι` has one bit for each position in `ι`, and `x ⧺ y` is concatenation.
The two parts of a concatenation `z` are `z ∘ inl` and `z ∘ inr`.
-/
noncomputable section
namespace EitherKEM
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)

/-- A shared key, or the key of a component. -/
abbrev Key (P : Params) : Type := Bits (Fin P.keyLength)

/-- A key encapsulation mechanism with a hash function. The secret key is the seed of key generation.
The last three types are the positions of a public key, of a ciphertext and of the validity bits. -/
structure KEM (P : Params) (SecretKey Coins PK CT V : Type) where
  /-- The public key for a seed, unless key generation fails. -/
  keyPair : P.Hash → SecretKey → Option (Bits PK)
  encaps : P.Hash → Bits PK → Coins → Bits CT × Key P
  /-- The validity bits, which only the attacker gets to see, and the key. -/
  decaps : P.Hash → SecretKey → Bits CT → Bits V × Key P

/-- A component has a seed of 384 bits, one validity bit, and a secret ζ for implicit rejection. -/
structure Component (P : Params) (Coins PK CT : Type) extends KEM P MasterSeed Coins PK CT Unit where
  ζ : P.Hash → MasterSeed → Bits (Fin 320)

/-- **The hybrid** runs both components, with independent seeds and coins, and combines their keys. -/
def hybrid {P : Params} {Coins₁ PK₁ CT₁ Coins₂ PK₂ CT₂ : Type}
    (K₁ : Component P Coins₁ PK₁ CT₁) (K₂ : Component P Coins₂ PK₂ CT₂)
    (combine : P.Hash → Bits (PK₁ ⊕ PK₂) → Bits (CT₁ ⊕ CT₂) → Key P → Key P → Key P) :
    KEM P (MasterSeed × MasterSeed) (Coins₁ × Coins₂) (PK₁ ⊕ PK₂) (CT₁ ⊕ CT₂) (Unit ⊕ Unit) :=
  let keyPair H (σ : MasterSeed × MasterSeed) := do (← K₁.keyPair H σ.1) ⧺ (← K₂.keyPair H σ.2)
  { keyPair
    encaps H pk x :=
      let (ct₁, key₁) := K₁.encaps H (pk ∘ inl) x.1
      let (ct₂, key₂) := K₂.encaps H (pk ∘ inr) x.2
      (ct₁ ⧺ ct₂, combine H pk (ct₁ ⧺ ct₂) key₁ key₂)
    decaps H σ ct := (keyPair H σ).elim 0 fun pk =>
      let (valid₁, key₁) := K₁.decaps H σ.1 (ct ∘ inl)
      let (valid₂, key₂) := K₂.decaps H σ.2 (ct ∘ inr)
      (valid₁ ⧺ valid₂, combine H pk ct key₁ key₂) }

/-! ## The game (Definition 9.1) -/

/-- The attacker's queries, if a hash costs her `h` and a decapsulation `d`. A quantum attacker may also hash in
superposition, which counts as `h` gates in 194 layers. -/
abbrev queries (P : Params) (CT V : Type) (h d : ℕ) : QuantumInterface where
  Kind := Request
  Query | .hash => P.HashInput | .decaps => CT
  Answer | .hash => Fin 1088 | .decaps => V ⊕ Fin P.keyLength
  cost | .hash => h | .decaps => d
  hash := .hash
  hashLayers := 194

/-- The positions of her input: the public key, a hint about the secrets, and `J` challenges, each with a key. -/
abbrev Input (P : Params) (PK Hint CT : Type) (J : ℕ) : Type := PK ⊕ Hint ⊕ Fin J × (CT ⊕ Fin P.keyLength)

namespace KEM
variable {P : Params} {SecretKey Coins PK CT V Hint : Type} (K : KEM P SecretKey Coins PK CT V) {J h d : ℕ}

/-- Key generation succeeds, and the recipient accepts the ciphertext and obtains the sender's key. -/
def Agrees (H : P.Hash) (σ : SecretKey) (x : Coins) : Prop :=
  ∃ pk, K.keyPair H σ = some pk ∧ K.decaps H σ (K.encaps H pk x).1 = (1, (K.encaps H pk x).2)

/-- The attacker's oracles. The answer to a challenge is zero. -/
def oracles (H : P.Hash) (σ : SecretKey) (challenge : Fin J → Bits CT) : (queries P CT V h d).Oracles
  | .hash, q => H q
  | .decaps, ct => if ∃ c, challenge c = ct then 0 else (K.decaps H σ ct).1 ⧺ (K.decaps H σ ct).2

variable [Finite SecretKey] [Nonempty SecretKey] [Finite Coins] [Nonempty Coins]
  (hint : P.Hash → SecretKey → (Fin J → Coins) → Bits Hint)

-- An attacker is given by the probability that she accepts, for each choice of oracles and input.
variable (accepts : (queries P CT V h d).Oracles → Bits (Input P PK Hint CT J) → ℝ)

/-- The probability that she accepts in the real or the random game. The hash function is a random oracle. If key
generation fails, both games output 0. -/
def game (real : Bool) : ℝ :=
  (unif P.Hash).ex fun H => (unif SecretKey).ex fun σ => (K.keyPair H σ).elim 0 fun pk =>
  (unif (Fin J → Coins)).ex fun x => (unif (Fin J → Key P)).ex fun random =>
    let ct c := (K.encaps H pk (x c)).1
    let key c := if real then (K.encaps H pk (x c)).2 else random c
    accepts (K.oracles H σ ct) (pk ⧺ hint H σ x ⧺ fun (c, i) => (ct c ⧺ key c) i)

/-- Her advantage. -/
def advantage : ℝ := |K.game hint accepts true - K.game hint accepts false|

end KEM
end EitherKEM
