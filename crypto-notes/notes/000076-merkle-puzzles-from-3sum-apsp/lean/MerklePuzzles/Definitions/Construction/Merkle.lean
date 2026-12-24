import MerklePuzzles.Definitions.Security
import MerklePuzzles.Definitions.Construction.Numbering

/-!
# Merkle's protocol (Construction 9.2)

The protocol is defined for any family `Φ` of partial functions: an *index* `s` selects a function `Φ s` from *points*
to *values*. There are three layers.

* A *run* gives the parties a common point, which is sometimes missing and occasionally wrong.
* A *batch* repeats the run, so that almost always some point in it is hard to find.
* Random parities of many batches carry one bit, and a majority vote corrects the batches that went wrong.
-/

noncomputable section
namespace MerklePuzzles
namespace Merkle
open Finset

/-- An exchange of two messages, such as a run or a batch. Alice has uniform coins in `A` and sends a question in `Q`.
Bob has uniform coins in `B` and sends a reply in `R`. Each of them ends with a key in `K`. -/
structure Exchange (A B Q R K : Type) where
  /-- Alice's question. -/
  ask : A → Q
  /-- Bob's reply, and his key. -/
  answer : Q × B → R × K
  /-- Alice's key. -/
  keep : A × R → K

variable {S J V A B Q R K ι : Type}

/-! ## A run -/

open Classical in
/-- The first value in Bob's list `y'` that is also in Alice's list `y`, as a place in her list and a place in his. -/
def findMatch {T : ℕ} (y y' : Fin T → Option V) : Option (Fin T × Fin T) := do
  let h ← Fin.find? fun h => y' h ≠ none ∧ ∃ i, y i = y' h
  let i ← Fin.find? fun i => y i = y' h
  return (i, h)

/-- Alice draws an index `s` and `T` points `x`, and sends the index and the values. Bob draws `T` points `x'`, and
names a place in her list that has one of his values. Each keeps the point behind this value, or `none` if there is no
match. -/
def run (T : ℕ) (Φ : S → J → Option V) :
    Exchange (S × (Fin T → J)) (Fin T → J) (S × (Fin T → Option V)) (Option (Fin T)) (Option J) where
  ask := fun (s, x) => (s, fun i => Φ s (x i))
  answer := fun ((s, y), x') =>
    let found := findMatch y fun h => Φ s (x' h)
    (found.map (·.1), found.map (x' ·.2))
  keep := fun ((_, x), place) => place.map x

/-! ## A batch -/

/-- `m` independent copies in parallel. -/
def Exchange.batch (E : Exchange A B Q R K) (m : ℕ) :
    Exchange (Fin m → A) (Fin m → B) (Fin m → Q) (Fin m → R) (Fin m → K) where
  ask a t := E.ask (a t)
  answer p := (fun t => (E.answer (p.1 t, p.2 t)).1, fun t => (E.answer (p.1 t, p.2 t)).2)
  keep p t := E.keep (p.1 t, p.2 t)

/-! ## One bit -/

/-- The bit with more votes. -/
def majority [Fintype ι] (votes : ι → ZMod 2) : ZMod 2 :=
  if #{k | votes k = 0} < #{k | votes k = 1} then 1 else 0

/-- The parties make `m` exchanges. Bob draws a bit `b` and sends it `m` times, hidden under a random parity `ζ t` of
each of his keys. Alice removes the parities of her own keys and takes the majority. The map `code` writes a key in
bits. -/
def Exchange.protocol [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Fintype ι] (E : Exchange A B Q R K)
    (code : K → ι → ZMod 2) (m : ℕ) : Protocol (Fin m → Q) (Fin m → A) (Fin m → R × (ι → ZMod 2) × ZMod 2) where
  alice := (unif (Fin m → A)).map fun a => (fun t => E.ask (a t), a)
  bob questions := (unif (ZMod 2 × (Fin m → B) × (Fin m → ι → ZMod 2))).map fun (b, coins, ζ) =>
    let answer t := E.answer (questions t, coins t)
    (fun t => ((answer t).1, ζ t, b + ζ t ⬝ᵥ code (answer t).2), decide (b = 1))
  aliceBit := fun (a, replies) =>
    let vote t := let (reply, ζ, hidden) := replies t; hidden - ζ ⬝ᵥ code (E.keep (a t, reply))
    decide (majority vote = 1)

/-- The number of bits that a point, or its absence, takes up. -/
def bitCount (J : Type) [Numbered J] : ℕ := Nat.log 2 (count (Option J)) + 1

/-- The binary digits of the number of `k`. -/
def toBits [Numbered J] (k : Option J) (l : Fin (bitCount J)) : ZMod 2 := ((number k).val / 2 ^ l.val : ℕ)

/-! ## The whole protocol -/

/-- For each run of each batch, Alice sends an index and `T` values. -/
abbrev AliceMessage (S V : Type) (T m : ℕ) : Type := Fin m → Fin m → S × (Fin T → Option V)

/-- She keeps the index and her `T` points. -/
abbrev AliceSecret (S J : Type) (T m : ℕ) : Type := Fin m → Fin m → S × (Fin T → J)

/-- For each batch, Bob sends the place of the match in each run, the choice `ζ` of a parity, and the hidden bit. -/
abbrev BobMessage (J : Type) [Numbered J] (T m : ℕ) : Type :=
  Fin m → (Fin m → Option (Fin T)) × (Fin m × Fin (bitCount J) → ZMod 2) × ZMod 2

end Merkle

open Merkle in
/-- **Merkle's protocol:** `m` batches of `m` runs, with lists of `T` points. -/
def merkle {S J V : Type} [Finite S] [Nonempty S] [Finite J] [Nonempty J] [Numbered J] (Φ : S → J → Option V)
    (T m : ℕ) : Protocol (AliceMessage S V T m) (AliceSecret S J T m) (BobMessage J T m) :=
  ((run T Φ).batch m).protocol (fun points (p : Fin m × Fin (bitCount J)) => toBits (points p.1) p.2) m

end MerklePuzzles
