import SmallMemory.Definitions.Eavesdroppers
import Shared.Cryptography.Definitions.Algorithms
import Shared.LinearAlgebra.Definitions.Growth

/-!
# Parties who hear everything once

The parties work in lockstep. In each step one of them puts a word on the wire, and each of them queries the hash once, tosses
some coins and overwrites its memory. A party that does not store the word loses it.
-/

noncomputable section
namespace SmallMemory
open Complexity Cryptography

/-- A classical party with `m` bits of memory. A word on the wire and the coins of one step have `m` bits too. -/
structure Party (X Y : Type) (m : ℕ) where
  /-- The word that it sends, if it is the speaker. -/
  say : Str m → Str m
  /-- Its query to the hash. -/
  ask : Str m → X
  /-- Its next memory, given its memory, the word on the wire, the answer to its query and its coins. -/
  update : Str m × Str m × Y × Str m → Str m
  /-- The key that it outputs after the last step. -/
  key : Str m → Y

/-- Two parties and a timetable, which is fixed in advance. -/
structure StreamingProtocol (X Y : Type) where
  memory : ℕ
  alice : Party X Y memory
  bob : Party X Y memory
  steps : ℕ
  aliceSpeaks : ℕ → Bool

namespace StreamingProtocol
variable {X Y T : Type}

/-- Alice's memory, Bob's memory and all that has been said, after `t` steps. -/
def after (P : StreamingProtocol X Y) (H : X → Y) : ℕ → Law (Str P.memory × Str P.memory × List (Str P.memory))
  | 0 => pure (0, 0, [])
  | t + 1 => do
    let (a, b, said) ← after P H t
    let word := if P.aliceSpeaks t then P.alice.say a else P.bob.say b
    let r ← unif (Str P.memory)
    let s ← unif (Str P.memory)
    pure (P.alice.update (a, word, H (P.alice.ask a), r), P.bob.update (b, word, H (P.bob.ask b), s), said ++ [word])

/-- The whole run. The transcript consists of every word that was on the wire. -/
def run (P : StreamingProtocol X Y) : KeyAgreement X Y (List (Str P.memory)) := fun H =>
  (P.after H P.steps).map fun (a, b, said) => ⟨said, P.alice.key a, P.bob.key b⟩

/-- A new message begins whenever the speaker changes. -/
def messages (P : StreamingProtocol X Y) : ℕ :=
  1 + Nat.count (fun t => P.aliceSpeaks (t + 1) ≠ P.aliceSpeaks t) (P.steps - 1)

/-- For every hash, the outcome of `P` is distributed exactly as that of `K`. The transcript is written out in a fixed way, which
loses nothing and does not depend on the hash. -/
def CarriesOut (P : StreamingProtocol X Y) (K : KeyAgreement X Y T) : Prop :=
  ∃ write : T → List (Str P.memory), Function.Injective write ∧
    ∀ H, P.run H = (K H).map fun o => ⟨write o.transcript, o.aliceKey, o.bobKey⟩

end StreamingProtocol

variable {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)]

/-- Turing machines, the same for all `n`, do the party's work in polynomial time. -/
def Party.IsEfficient {m : ℕ → ℕ} (A : ∀ n, Party (X n) (Y n) (m n)) : Prop :=
  Efficient (fun n => (A n).say) ∧ Efficient (fun n => (A n).ask) ∧ Efficient (fun n => (A n).update) ∧
    Efficient fun n => (A n).key

/-- The memory has `poly(n)` bits, and one step takes time, and hence space, `poly(n)`. The number of steps may be exponential,
but it and the timetable are easy to compute. -/
structure StreamingProtocol.IsEfficient (P : ∀ n, StreamingProtocol (X n) (Y n)) : Prop where
  memory_small : Shared.PolyBounded fun n => (P n).memory
  memory : PolyTime fun n => (P n).memory
  alice : Party.IsEfficient fun n => (P n).alice
  bob : Party.IsEfficient fun n => (P n).bob
  steps : PolyTime fun n => Binary.mk (P n).steps
  timetable : Efficient fun n (t : Binary ℕ) => (P n).aliceSpeaks t.val

end SmallMemory
