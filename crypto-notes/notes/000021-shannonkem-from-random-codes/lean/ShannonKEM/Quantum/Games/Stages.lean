import ShannonKEM.Definitions.QuantumAttackers
import ShannonKEM.GeneralForm.Channel
import ShannonKEM.Hashing.Fields
import ShannonKEM.Quantum.Programs.Resources
import ShannonKEM.Quantum.Solver.Tests
/-!
# The sequence of games

Each game draws a *stage*: the hash function, a public key, the challenge ciphertexts with their
pre-keys, and a rule for decapsulation. What the attacker sees on a stage is defined once. The games
lead from the real one to one in which a challenge ciphertext fits every message:

    realGame → freshKeyGame → simulatedGame → uniformKeyGame → plantedGame n
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum Params

namespace Params
variable {P : Params}

/-- Add `Δ i` to row `i` of the generator for `seed`, for every `i`. -/
def addToRows (H : P.Hash) (seed : Seed) (Δ : ℕ → Bits (Fin P.k ⊕ Fin P.ℓA)) : P.Hash := fun q =>
  H q + if useOf q = 1 ∧ seedOf q = seed ∧ linkOf q = 0 ∧ pointOf q = 0 then
    slice (fun p => if p < P.k then bitAt (Δ (blockOf q % 2 ^ 32) ∘ inl) p
      else bitAt (Δ (blockOf q % 2 ^ 32) ∘ inr) (p - P.k)) (1088 * (blockOf q / 2 ^ 32)) else 0

/-- Change the generator so that `seed` expands to the matrix `A`. -/
def withMatrix (H : P.Hash) (seed : Seed) (A : Table (Fin P.k) (Fin P.k)) : P.Hash :=
  addToRows H seed fun i => if h : i < P.k then (matrix H seed ⟨i, h⟩ + A ⟨i, h⟩) ⧺ 0 else 0

/-- What is left of a ciphertext's component when the string and the mask of one of its slots are
subtracted. For the selected slot this is a syndrome of the sender. -/
def remainder (H : P.Hash) (seed : Seed) (ct : P.Ciphertext) (s : Fin P.slots) :
    Bits (Fin P.k ⊕ Fin P.ℓA) :=
  component ct ⟨s / 2 ^ P.code.b, Nat.div_lt_of_lt_mul s.2⟩ +
    (row H seed (P.k + s) + mask H (tagOf ct) s)

/-- **Planting.** Change the string of every slot `s` that the message of `x` does not select, so that
it leaves the remainder `v s` in the encryption of `x`. -/
def plant (H : P.Hash) (pk : P.PublicKey) (x : P.Point)
    (v : Fin P.slots → Bits (Fin P.k ⊕ Fin P.ℓA)) : P.Hash :=
  let ct := encrypt H pk x
  addToRows H (pk ∘ inl) fun i =>
    if h : P.k ≤ i ∧ i - P.k < P.slots ∧
        i - P.k ≠ P.code.selectedSlot (masks H (tagOf ct)) (x ∘ inr) ((i - P.k) / 2 ^ P.code.b)
    then remainder H (pk ∘ inl) ct ⟨i - P.k, h.2.1⟩ + v ⟨i - P.k, h.2.1⟩ else 0

/-- **Decapsulation without the secret key**: try all messages, in a fixed order. -/
def recoverBySearch (H : P.Hash) (pk : P.PublicKey) (ct : P.Ciphertext) : Option Seed :=
  ((Finset.univ : Finset (Bits (Fin P.m))).toList.find? fun μ => encrypt H pk (saltOf ct ⧺ μ) = ct).map
    fun μ => preKey H pk (saltOf ct ⧺ μ)

variable (P)

/-- The recipient's vectors, sampled from uniform bits. The last candidate is kept if none passes. -/
def keyVectors : Law (Fin P.ℓA → P.SecretVector) :=
  law fun x : Slots.Samples P.ℓA P.t => Slots.sampleKey P.k P.overlap x

/-- One vector for each slot, sampled as the sender samples its own. -/
def slotVectors : Law (Fin P.slots → P.SecretVector) := law (Slots.sampleVectors P.k P.slots P.t)

/-- Everything that a game draws, except the final hash function and the uniform keys. -/
structure Stage (S : ℕ) where
  hash : P.Hash
  pk : P.PublicKey
  ζ : Seed
  /-- The core ciphertexts. -/
  challenge : Fin S → P.Ciphertext
  preKey : Fin S → Seed
  /-- The pre-key of a valid core ciphertext. -/
  recover : P.Ciphertext → Option Seed

variable {P} {S : ℕ}

/-- The stage on which the points `x` are honestly encrypted and decapsulation is simulated. -/
def simulatedStage (H : P.Hash) (pk : P.PublicKey) (ζ : Seed) (x : Fin S → P.Point) : P.Stage S :=
  ⟨H, pk, ζ, fun s => encrypt H pk (x s), fun s => preKey H pk (x s), recoverBySearch H pk⟩

/-- The same, with the real recipient. -/
def Implementation.realStage (X : P.Implementation) (H : P.Hash) (sk : P.SecretKey)
    (x : Fin S → P.Point) : P.Stage S :=
  { simulatedStage H (publicKey H sk) sk.ζ x with recover := X.recover H sk }

/-! ## The games, as means of a function `φ` of the stage -/

variable (φ : P.Stage S → ℝ)

def Implementation.realGame (X : P.Implementation) (φ : P.Stage S → ℝ) : ℝ :=
  (unif P.Hash).ex fun H => (unif MasterSeed).ex fun s₀ => (keyGen H s₀).elim 0 fun sk =>
  (unif (Fin S → P.Point)).ex fun x => φ (X.realStage H sk x)

/-- The secret key is drawn independently of the hash function. -/
def Implementation.freshKeyGame (X : P.Implementation) (φ : P.Stage S → ℝ) : ℝ :=
  (unif Seed).ex fun seed => (unif Seed).ex fun ζ => (unif (Fin S → P.Point)).ex fun x =>
  P.keyVectors.ex fun e => (unif P.Hash).ex fun H => φ (X.realStage H ⟨seed, e, ζ⟩ x)

/-- Decapsulation does without the secret key. -/
def simulatedGame : ℝ :=
  (unif Seed).ex fun seed => (unif Seed).ex fun ζ => (unif (Fin S → P.Point)).ex fun x =>
  P.keyVectors.ex fun e => (unif P.Hash).ex fun H =>
    φ (simulatedStage H (publicKey H ⟨seed, e, ζ⟩) ζ x)

/-- The public key is uniform. -/
def uniformKeyGame : ℝ :=
  (unif Seed).ex fun seed => (unif Seed).ex fun ζ => (unif (Fin S → P.Point)).ex fun x =>
  (unif (Bits (Fin P.ℓA × Fin P.k))).ex fun y => (unif P.Hash).ex fun H =>
    φ (simulatedStage H (seed ⧺ y) ζ x)

/-- Every slot fits challenge `n`. -/
def plantedGame (n : Fin S) (φ : P.Stage S → ℝ) : ℝ :=
  (unif Seed).ex fun seed => (unif Seed).ex fun ζ => (unif (Fin S → P.Point)).ex fun x =>
  (unif (Bits (Fin P.ℓA × Fin P.k))).ex fun y => (unif P.Hash).ex fun H => P.slotVectors.ex fun e =>
    φ (simulatedStage (plant H (seed ⧺ y) (x n) fun s => syndrome (extendedMatrix H (seed ⧺ y)) (e s))
      (seed ⧺ y) ζ x)

/-- The test of the key steps plays the game with its input as the matrix and the public key. -/
def keyTest (seed ζ : Seed) (x : Fin S → P.Point) (data : Bits P.KeyData) : ℝ :=
  (unif P.Hash).ex fun H =>
    φ (simulatedStage (withMatrix H seed fun c r => data (inl (c, r))) (seed ⧺ data ∘ inr) ζ x)

/-- The test of the slot steps takes its matrix as `Â`, and plants its vectors for challenge `n`. -/
def slotTest (n : Fin S) (seed ζ : Seed) (x : Fin S → P.Point) (data : Bits P.SlotData) : ℝ :=
  let pk : P.PublicKey := seed ⧺ fun (i, c) => data (inl (inr i, c))
  (unif P.Hash).ex fun H =>
    φ (simulatedStage (plant (withMatrix H seed fun c r => data (inl (inl r, c))) pk (x n)
      fun s r => data (inr (s, r))) pk ζ x)

end Params

/-! ## What a program sees on a stage -/

/-- Which challenges the flags refer to. -/
inductive Focus (S : ℕ) | nothing | all | one (n : Fin S)

/-- The probability that an observer of the attacker accepts, given the oracles, three flags and the
input. -/
abbrev QuantumLevel.Observer (L : QuantumLevel) (S : ℕ) : Type :=
  L.queries.Oracles → (Fin 3 → L.queries.QuerySet) → Bits (L.params.Challenge S) → ℝ

/-- The observer is a program with the resources `r`. -/
def IsProgramWithin {L : QuantumLevel} {S : ℕ} (r : Resources) (f : L.Observer S) : Prop :=
  ∃ E : QuantumProgram (L.queries.flagged 3) (L.params.Challenge S) Unit,
    E.Within r ∧ ∀ O F x, f O F x = E.accepts (withFlags O F) x

namespace Params.Stage
variable {L : QuantumLevel} {S : ℕ} (X : L.params.Implementation) (st : L.params.Stage S)

/-- The pre-key of a submitted ciphertext, unless it is invalid or a challenge. -/
def accepted (ct : L.params.Ciphertext) : Option Seed :=
  if ∃ s, st.challenge s = X.relabel st.pk ct then none else st.recover (X.relabel st.pk ct)

/-- The oracles, if shared keys are derived with the function `final`. -/
def oracles (final : L.params.Hash) : L.queries.Oracles
  | .hash, q => if useOf (P := L.params) q = 20 then final q else st.hash q
  | .decaps, ct => (if (st.accepted X ct).isSome then 1 else 0) ⧺
    X.derive final st.pk ((st.accepted X ct).getD st.ζ) (X.relabel st.pk ct)

/-- The input, with the given keys. -/
def input (key : Fin S → Bits (Fin L.params.keyLength)) : Bits (L.params.Challenge S) :=
  st.pk ⧺ st.ζ ⧺ fun (s, i) => (X.relabel st.pk (st.challenge s) ⧺ key s) i

/-- The queries that evaluate the final hash function at the pre-key of challenge `n`. -/
def usesPreKey (n : Fin S) : L.queries.QuerySet
  | .hash, q => useOf (P := L.params) q = 20 ∧ seedOf (P := L.params) q = st.preKey n
  | .decaps, ct => (st.accepted X ct).getD st.ζ = st.preKey n

/-- The queries with the salt of challenge `n`. -/
def usesSalt (n : Fin S) : L.queries.QuerySet
  | .hash, q => pointOf (P := L.params) q ∘ inl = saltOf (st.challenge n)
  | .decaps, ct => saltOf (P := L.params) ct = saltOf (st.challenge n)

/-- The flags mark the pre-keys in focus, the other pre-keys, and the salt in focus. -/
def flags : Focus S → Fin 3 → L.queries.QuerySet
  | .nothing => fun _ _ _ => False
  | .all => ![fun k q => ∃ s, st.usesPreKey X s k q, fun _ _ => False, fun _ _ => False]
  | .one n => ![st.usesPreKey X n,
    fun k q => (∃ s, st.usesPreKey X s k q) ∧ ¬ st.usesPreKey X n k q, st.usesSalt n]

end Params.Stage

/-- The probability that `f` accepts on a stage, with real or uniform keys. -/
def play {L : QuantumLevel} {S : ℕ} (X : L.params.Implementation) (f : L.Observer S) (focus : Focus S)
    (real : Bool) (st : L.params.Stage S) : ℝ :=
  (unif L.params.Hash).ex fun final => (unif (Fin S → Bits (Fin L.params.keyLength))).ex fun random =>
    f (st.oracles X final) (st.flags X focus) (st.input X fun s =>
      if real then X.derive final st.pk (st.preKey s) (st.challenge s) else random s)

/-- What takes the place of the number of queries: N + q Q, for N classical queries and Q queries in
superposition, in at most q layers of each coherent phase. -/
def Resources.work (r : Resources) : ℝ :=
  r.asked / hashGates + min r.queries (r.depth / 194) * r.queries

/-- The three parameter sets. -/
def QuantumLevel.IsSpecified (L : QuantumLevel) : Prop :=
  L = quantumLevel1 ∨ L = quantumLevel3 ∨ L = quantumLevel5

end ShannonKEM.KEM
