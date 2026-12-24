import EKEX.Definitions.Codes

/-! # From a batch of runs to a key

A batch gives each party a string of bits, one for each run. The strings agree on nearly all runs that were kept. A session
hashes them to a key, and starts another batch if that fails. -/

noncomputable section
namespace EKEX
open Complexity
open scoped Finset

/-- The result of `W` runs: all their messages, the runs that were kept, and the parties' secret bits. -/
structure Batch (Messages : Type) (W : ℕ) : Type where
  messages : Messages
  kept : Fin W → Bool
  alice : Fin W → Bool
  bob : Fin W → Bool

/-- What a session is built from: the distribution of a batch, and how many of its runs may be kept. -/
structure Protocol : Type 1 where
  Messages : Type
  [bits : Bits Messages]
  runs : ℕ
  fewest : ℕ
  most : ℕ
  batch : Law (Batch Messages runs)

attribute [instance] Protocol.bits

/-! ## The hash function -/

abbrev Block : Type := Fin 1088 → Bool
abbrev Hash : Type := Block → Block
abbrev Seed : Type := Fin 512 → Bool
abbrev Salt : Type := Fin 256 → Bool
abbrev Tag : Type := Fin 256 → Bool
abbrev Key : Type := Fin 512 → Bool

/-- A party's coins: one block for each value of a counter. -/
abbrev Coins : Type := (Fin 574 → Bool) → Block

/-- The input (1, role, seed, counter). -/
def coinInput (role : Bool) (seed : Seed) (counter : Fin 574 → Bool) : Block :=
  Fin.append (Fin.append ![true, role] seed) counter

/-- The input (0, l, salt, x), filled up with zeros. -/
def keyInput {W : ℕ} (l : Fin 8) (salt : Salt) (x : Fin W → Bool) : Block :=
  Fin.append (Fin.append ![false, l.val.testBit 0, l.val.testBit 1, l.val.testBit 2] salt)
    fun i : Fin 828 => if h : i < W then x ⟨i, h⟩ else false

def Block.tag (y : Block) : Tag := fun i => y ⟨i, by omega⟩
def Block.conf (y : Block) : Tag := fun i => y ⟨256 + i, by omega⟩
def Block.key (y : Block) : Key := fun i => y ⟨512 + i, by omega⟩

/-! ## Implementations

A program has only fair bits and bounded time, so it cannot make exactly uniform choices. It may therefore give up on a
batch in rare cases, as in the paper, and we also let it be very slightly biased. It may choose its own encoding of the messages. -/

/-- The program completes a batch, or it stops after having sent some string. -/
inductive Outcome (P : Protocol) (length : ℕ) : Type
  | completed (B : Batch P.Messages P.runs)
  | stopped (sent : Fin length → Bool)

structure Implementation (P : Protocol) : Type where
  /-- The number of bits for the messages of one batch. -/
  length : ℕ
  encode : P.Messages → Fin length → Bool
  /-- What Alice's and Bob's coins determine: the outcomes and salts of the eight batches that they would play. We do not ask how
  this is computed, or by whom, which makes a theorem about all implementations stronger. -/
  play : Coins × Coins → (Fin 8 → Outcome P length) × (Fin 8 → Salt)
  /-- Which string Alice finds first, if several have Bob's tag. -/
  first : Batch P.Messages P.runs → Set (Fin P.runs → Bool) → Fin P.runs → Bool
  first_mem : ∀ B (strings : Set (Fin P.runs → Bool)), strings.Nonempty → first B strings ∈ strings

namespace Implementation
variable {P : Protocol} (I : Implementation P)

/-- `joint` couples the program's eight batches, played with uniform coins, with eight exact ones. -/
structure Couples (joint : Law ((Fin 8 → Outcome P I.length) × (Fin 8 → Batch P.Messages P.runs))) : Prop where
  /-- Up to a statistical distance of 2⁻²⁵⁶, the program plays the first component, and its salts are uniform and independent. -/
  played : Close (1 / 2 ^ 256) (law I.play) ((joint.map Prod.fst).prod (unif (Fin 8 → Salt)))
  /-- The second component is eight independent exact batches. -/
  ideal : joint.map Prod.snd = P.batch.iid (Fin 8)
  /-- Each completed batch is the exact one. -/
  agree : ∀ x ∈ joint.support, ∀ l B, x.1 l = .completed B → x.2 l = B
  stops_rarely : (joint.pr fun x => ∃ l sent, x.1 l = .stopped sent) < 1 / 2 ^ 70

/-- The encoding is efficient, and, up to that bias, the program plays exact batches unless it stops. -/
structure Admissible : Prop where
  short : I.length ≤ 2 ^ 60
  efficient : HasCirc I.encode (2 ^ 86)
  faithful : ∃ joint, I.Couples joint

/-! ## A session -/

/-- What is sent for one batch: the messages of the runs; then, unless the batch has already failed, Bob's salt and tag;
then Alice's confirmation, if she has found his string. -/
abbrev Record : Type := (Fin I.length → Bool) × Option (Salt × Tag × Option Tag)

/-- What is sent in a session, with a place for each of its at most eight batches. -/
abbrev Transcript : Type := Fin 8 → Option I.Record

/-- A party that aborts has no key. -/
structure Result : Type where
  records : List I.Record
  aliceKey : Option Key
  bobKey : Option Key

def Result.transcript {I : Implementation P} (R : I.Result) : I.Transcript := fun l => R.records[l.val]?

end Implementation

namespace Batch
variable {M : Type} {W : ℕ} (B : Batch M W)

def keptCount : ℕ := #{i | B.kept i}

/-- The parties' bits, with 0 at the discarded runs. -/
def aliceString : Fin W → Bool := fun i => B.kept i && B.alice i
@[inherit_doc aliceString] def bobString : Fin W → Bool := fun i => B.kept i && B.bob i

/-- The strings that Alice tries: her own, changed in at most four kept runs. -/
def Tries (x : Fin W → Bool) : Prop := (∀ i, x i → B.kept i) ∧ hammingDist x B.aliceString ≤ 4

end Batch

namespace Implementation
variable {P : Protocol} (I : Implementation P) (H : Hash)

open Classical in
/-- The parties go through the listed batches until one gives a key. -/
def derive (outcome : Fin 8 → Outcome P I.length) (salt : Fin 8 → Salt) : List (Fin 8) → I.Result
  | [] => ⟨[], none, none⟩
  | l :: later =>
    match outcome l with
    | .stopped sent => ⟨[(sent, none)], none, none⟩
    | .completed B =>
      let next := derive outcome salt later
      let hash (x : Fin P.runs → Bool) : Block := H (keyInput l (salt l) x)
      let bob := hash B.bobString
      let matching : Set (Fin P.runs → Bool) := {x | B.Tries x ∧ (hash x).tag = bob.tag}
      if B.keptCount < P.fewest ∨ P.most < B.keptCount then
        { next with records := (I.encode B.messages, none) :: next.records }
      else if matching.Nonempty then
        let alice := hash (I.first B matching)
        { records := [(I.encode B.messages, some (salt l, bob.tag, some alice.conf))]
          aliceKey := some alice.key
          bobKey := if alice.conf = bob.conf then some bob.key else none }
      else
        { next with records := (I.encode B.messages, some (salt l, bob.tag, none)) :: next.records }

/-- One session, from the seeds of Alice and Bob. Each expands its seed with the hash function. -/
def session (seeds : Seed × Seed) : I.Result :=
  let played := I.play (fun c => H (coinInput false seeds.1 c), fun c => H (coinInput true seeds.2 c))
  I.derive H played.1 played.2 (List.finRange 8)

/-- One session with a random hash function and uniform seeds. -/
def randomSession : Law I.Result := law fun x : Hash × Seed × Seed => I.session x.1 x.2

end Implementation
end EKEX
