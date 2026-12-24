import EitherKEM.Definitions.Game
import EitherKEM.Definitions.LWEComponent
/-!
# EitherKEM (Figure 2), and its attackers
-/
noncomputable section
namespace EitherKEM
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits bitAt)

/-- The two components. -/
inductive Part | shannon | lwe

namespace Level
variable (L : Level)

/-- A public key and a ciphertext have one part from each component. -/
abbrev KeyPosition : Type := L.code.KeyPosition ⊕ L.KeyPosition₂

@[inherit_doc KeyPosition]
abbrev CiphertextPosition : Type := L.code.CiphertextPosition ⊕ L.CiphertextPosition₂

/-- The parts of the scheme that the theorems leave free. They can be any circuits that are not too large, such as the
specified ones (`SpecifiedScheme`). -/
structure Implementation where
  /-- The message decoder, the key hash and the digest of ShannonKEM. -/
  shannon : L.code.Implementation
  /-- A reduction has to run that decoder, so we ask for a circuit. -/
  decoder : Circuit (ℕ × ℕ ⊕ ℕ × ℕ ⊕ ℕ) (Fin L.code.m)
  decodes : ∀ masks table received,
    decoder.eval (masks.uncurry ⧺ table.uncurry ⧺ received) = shannon.decode masks table received
  /-- The key hash of the LWE component. -/
  pkh : Circuit L.KeyPosition₂ (Fin 512)
  /-- The digest of `pkh` and a core ciphertext. -/
  digest : Circuit (Fin 512 ⊕ L.CiphertextPosition₂) (Fin 448)
  /-- The public string that fills the input of the final hash to 128 bytes. -/
  aux : Circuit (L.KeyPosition ⊕ L.CiphertextPosition) (Fin (1024 - 2 * L.κ))
  small : decoder.cost ≤ 2 ^ 9 * L.d ∧ pkh.cost + digest.cost + aux.cost ≤ 2 ^ 32

namespace Implementation
variable {L} (X : L.Implementation)

/-- **The first component** is ShannonKEM. -/
def shannonKEM : Component L.code L.code.Point L.code.KeyPosition L.code.CiphertextPosition where
  keyPair H σ := (Params.keyGen H σ).map (Params.publicKey H)
  encaps := X.shannon.encaps
  decaps H σ ct := (Params.keyGen H σ).elim 0 fun sk =>
    let core := X.shannon.relabel (Params.publicKey H sk) ct
    (if (X.shannon.recover H sk core).isSome then 1 else 0, X.shannon.decaps H sk ct)
  ζ H σ := (Params.keyGen H σ).elim 0 (·.ζ)

/-- **Relabel** adds `pkh` to the last 64 bytes of the tag. -/
def relabel (pk : Bits L.KeyPosition₂) (ct : Bits L.CiphertextPosition₂) : Bits L.CiphertextPosition₂ :=
  let pad : Bits L.CiphertextPosition₂ :=
    0 ⧺ (fun i => if i.1 < 1344 then 0 else bitAt (X.pkh.eval pk) (i.1 - 1344)) ⧺ 0
  ct + pad

/-- **Derive** hashes the pre-key, 32 bytes of the salt and the digest. -/
def derive (H : L.Hash) (pk : Bits L.KeyPosition₂) (preKey : Seed) (core : Bits L.CiphertextPosition₂) : Key L.code :=
  let salt : Bits (Fin 256) := slice (bitAt (core ∘ inl)) 0
  slice (stream H 52 (preKey ∥ salt ∥ X.digest.eval (X.pkh.eval pk ⧺ core))) 0

/-- **The second component.** The recipient decrypts, encrypts again and compares. -/
def lweKEM : Component L.code L.Point L.KeyPosition₂ L.CiphertextPosition₂ where
  keyPair H σ := L.publicKey H (L.expand H σ)
  encaps H pk x :=
    let (preKey, core) := L.encrypt H pk x
    (X.relabel pk core, X.derive H pk preKey core)
  decaps H σ ct :=
    let sk := L.expand H σ
    let pk := L.publicKey H sk
    let core := X.relabel pk ct
    let (preKey, again) := L.encrypt H pk (L.decrypt sk core)
    if again = core then (1, X.derive H pk preKey core) else (0, X.derive H pk sk.ζ core)
  ζ H σ := (L.expand H σ).ζ

/-- The shared key is a hash of the two component keys and `aux`. -/
def combine (H : L.Hash) (pk : Bits L.KeyPosition) (ct : Bits L.CiphertextPosition) (K₁ K₂ : Key L.code) : Key L.code :=
  slice (stream H 27 (K₁ ∥ K₂ ∥ X.aux.eval (pk ⧺ ct))) 0

/-- **EitherKEM.** -/
def eitherKEM := hybrid X.shannonKEM X.lweKEM X.combine

end Implementation

/-! ## Attackers -/

/-- The positions of the attacker's hint: both secrets ζ, and room for the seed and the coins of each component. -/
abbrev Hint (J : ℕ) : Type :=
  (Fin 320 ⊕ Fin 320) ⊕ (Fin 384 ⊕ Fin J × (Fin 256 ⊕ Fin L.code.m)) ⊕ (Fin 384 ⊕ Fin J × L.PointPosition)

/-- A hash query costs her 2^17.2, and a decapsulation query counts as `d` steps. -/
abbrev queries : QuantumInterface := EitherKEM.queries L.code L.CiphertextPosition (Unit ⊕ Unit) hashGates L.d

abbrev Input (J : ℕ) : Type := EitherKEM.Input L.code L.KeyPosition (L.Hint J) L.CiphertextPosition J

/-- A classical attacker on `J` ciphertexts is a fixed sequence of gates, memory accesses and queries. -/
abbrev ClassicalAttacker (J : ℕ) : Type 1 := ClassicalProgram L.queries.toInterface (L.Input J) Unit

/-- A quantum attacker may also apply layers of gates, of queries in superposition and of measurements. These are the
programs of ShannonKEM's Lean model. They can control gates by classical wires, but unlike the paper's they have no
jumps, and each layer has operations of one kind. -/
abbrev QuantumAttacker (J : ℕ) : Type 1 := QuantumProgram L.queries (L.Input J) Unit

/-- The paper's T', for an attacker whose classical cost `T` already includes `d` for each decapsulation query. -/
def T' (T J : ℕ) : ℕ := T + L.d * J + 2 ^ 60

namespace Implementation
variable {L} (X : L.Implementation) (exposed : Set Part) {J : ℕ}

/-- She is told both secrets ζ, and the secret key, the salts and the messages of each `exposed` component. -/
def hint (H : L.Hash) (σ : MasterSeed × MasterSeed) (x : Fin J → L.code.Point × L.Point) : Bits (L.Hint J) :=
  (X.shannonKEM.ζ H σ.1 ⧺ X.lweKEM.ζ H σ.2) ⧺
    (if .shannon ∈ exposed then σ.1 ⧺ fun (c, i) => (x c).1 i else 0) ⧺
    (if .lwe ∈ exposed then σ.2 ⧺ fun (c, i) => (x c).2 i else 0)

/-- Her advantage against EitherKEM. -/
def advantage (accepts : L.queries.Oracles → Bits (L.Input J) → ℝ) : ℝ :=
  X.eitherKEM.advantage (X.hint exposed) accepts

end Implementation
end Level
end EitherKEM
