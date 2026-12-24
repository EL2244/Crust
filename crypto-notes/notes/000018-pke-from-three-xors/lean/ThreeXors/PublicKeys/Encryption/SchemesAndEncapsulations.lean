import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Bridge.Circuit
import Foundations.Notions.Kdm
import Foundations.Prob.LinearHash
import Foundations.Prob.Queries
import Foundations.Extra

/-! # Encryption schemes and key encapsulations

Encryption schemes (`System`) and their chosen-ciphertext game are those of Definition 12.48, on any types. A key
encapsulation (`Kem`) gives such a scheme as in Section 14.4: one part of the session key masks the message, and the
other is the key of a one-time authenticator, which is an affine hash (`Kem.system`). -/

open scoped Classical

noncomputable section

namespace Pke.Cca

/-! ## The security game -/

/-- An encryption scheme. The secret key is the string of coins in `Ω`, and public keys, coins of encryption, messages
and ciphertexts are in `PK`, `R`, `M` and `C`. Decryption returns a bit that says whether it accepts, and a message. -/
structure System (Ω PK R M C : Type) : Type where
  /-- The public key of a secret key. -/
  key : Ω → PK
  /-- Encryption of a message with given coins. -/
  enc : PK → M → R → C
  /-- Decryption. The result `(1, m)` is the message `m`, and `0` is a rejection. -/
  dec : Ω → C → F2 × M

namespace System
variable {Ω PK R M C : Type} [Finite Ω] [Nonempty Ω] (E : System Ω PK R M C)

/-- Outside a fraction at most `δ` of the keys, every encryption of every message decrypts correctly. -/
def Correct (δ : ℝ) : Prop := ((unif Ω).pr fun ω => ∃ m r, E.dec ω (E.enc (E.key ω) m r) ≠ (1, m)) ≤ δ

variable [Finite R] [Nonempty R] [Zero M] [DecidableEq C]

/-- The probability that the adversary outputs 1 in the chosen-ciphertext game with the bit `b`. Its first stage `A₁`
chooses two messages and a state. Its second stage `A₂` gets the challenge, and may have anything else decrypted. -/
noncomputable def accept {σ : Type} (A₁ : (C → F2 × M) → PK → (Fin 2 → M) × σ) (A₂ : (C → F2 × M) → σ × C → F2)
    (b : Fin 2) : ℝ :=
  (unif (Ω × R)).pr fun p =>
    let y := A₁ (E.dec p.1) (E.key p.1)
    let c := E.enc (E.key p.1) (y.1 b) p.2
    A₂ (fun q => if q = c then 0 else E.dec p.1 q) (y.2, c) = 1

/-- Security against chosen ciphertexts: every pair of oracle circuits of size `s` has advantage at most `ε`. -/
def Secure [Bits PK] [Bits M] [Bits C] (s : ℕ) (ε : ℝ) : Prop :=
  ∀ (σ : Type) [Bits σ] (A₁ : (C → F2 × M) → PK → (Fin 2 → M) × σ) (A₂ : (C → F2 × M) → σ × C → F2),
    QueryCirc A₁ s → QueryCirc A₂ s → |E.accept A₁ A₂ 0 - E.accept A₁ A₂ 1| ≤ ε

end System

/-! ## Key encapsulations -/

/-- A key encapsulation. From the public key and coins, the sender computes a capsule in `C` and a session key in `K`.
The receiver may reject a capsule. In the game, queries with the same `tag` as the sender's capsule are refused. -/
structure Kem (Ω PK R C Tag K : Type) : Type where
  /-- The public key of a secret key. -/
  key : Ω → PK
  /-- What the sender sends. -/
  capsule : PK → R → C
  /-- What the sender keeps. -/
  session : PK → R → K
  /-- Whether the receiver accepts a capsule, and the session key that it finds. -/
  decap : Ω → C → F2 × K
  /-- The part of a capsule by which the game refuses queries. For the chain of programs it is the whole capsule. -/
  tag : C → Tag

namespace Kem
variable {Ω PK R C Tag K : Type} [Finite Ω] [Nonempty Ω] (E : Kem Ω PK R C Tag K)

/-- For all but a fraction `δ` of the key coins, every capsule is accepted and yields its session key. -/
def Correct (δ : ℝ) : Prop :=
  ((unif Ω).pr fun ω => ∃ r, E.decap ω (E.capsule (E.key ω) r) ≠ (1, E.session (E.key ω) r)) ≤ δ

/-- For all but a fraction `δ` of the keys, every accepted string with the tag of an honest capsule gives the session
key of that capsule. So the refused queries involve no other session keys. -/
def Binding (δ : ℝ) : Prop :=
  ((unif Ω).pr fun ω => ∃ r c, E.tag c = E.tag (E.capsule (E.key ω) r) ∧ (E.decap ω c).1 = 1 ∧
    (E.decap ω c).2 ≠ E.session (E.key ω) r) ≤ δ

variable [Finite R] [Nonempty R] [Finite K] [Zero K] [DecidableEq Tag]

/-- What the distinguisher gets: an oracle for decapsulation that refuses the tag of the sender's capsule, the public
key, the capsule and the session key. -/
def view (ω : Ω) (r : R) : (C → F2 × K) × PK × C × K :=
  let c := E.capsule (E.key ω) r
  (fun q => if E.tag q = E.tag c then 0 else E.decap ω q, E.key ω, c, E.session (E.key ω) r)

/-- To oracle circuits of size `s`, the view looks like one in which the session key is uniform and independent of the
rest. -/
def Secure [Bits PK] [Bits C] [Bits K] (s : ℕ) (ε : ℝ) : Prop :=
  ∃ ν : Law ((C → F2 × K) × PK × C), OracleIndist s ε (law fun p : Ω × R => E.view p.1 p.2)
    (ν.bind fun y => law fun k : K => (y.1, y.2.1, y.2.2, k))

end Kem

/-! ## Masking and authenticating the message under the session key -/

section Wrap
variable {Ω PK R C Tag M T : Type} [Bits C] [Bits M] [AddCommGroup M] [Fintype T]

/-- A session key consists of a mask for the message and the key of an affine hash, whose output bits are indexed by
`T`. -/
abbrev Session (C M T : Type) [Bits C] [Bits M] : Type := M × HashKey (C × M) T

/-- The encryption of `m` with the capsule `c` and the session key `k`. Its *body* is the capsule and the masked
message, and its *authenticator* is the hash of the body. -/
noncomputable def wrap (c : C) (k : Session C M T) (m : M) : (C × M) × (T → F2) :=
  ((c, m + k.1), affineHash k.2 (c, m + k.1))

/-- Decrypts `q`, given the result `y` of decapsulation. It rejects unless the capsule was accepted and the
authenticator is right. -/
noncomputable def unwrap (y : F2 × Session C M T) (q : (C × M) × (T → F2)) : F2 × M :=
  if y.1 = 1 ∧ affineHash y.2.2 q.1 = q.2 then (1, q.1.2 + y.2.1) else 0

/-- The encryption scheme of a key encapsulation. -/
noncomputable def Kem.system (E : Kem Ω PK R C Tag (Session C M T)) : System Ω PK R M ((C × M) × (T → F2)) where
  key := E.key
  enc pk m r := wrap (E.capsule pk r) (E.session pk r) m
  dec ω q := unwrap (E.decap ω q.1.1) q

end Wrap

end Pke.Cca
