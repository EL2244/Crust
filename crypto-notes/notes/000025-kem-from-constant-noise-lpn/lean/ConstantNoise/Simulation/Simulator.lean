import ConstantNoise.Background.Strategies
import ConstantNoise.Simulation.Uses
import ConstantNoise.Experiments

/-!
# The simulation, and the three experiments

The simulation runs the attacker without any secret key. It samples the hash blocks when they are first used, and
follows the attacker along the chains. When all nine chains of a message input are complete, it encrypts this message
and stores the ciphertext. Decapsulation queries are answered from what it has stored.

There are three small differences from the paper. An input counts as evaluated only when the chain of its tag is
complete too, so the simulation never walks along a chain itself. Ciphertexts are stored under their salt and tag.
And the simulation does not test whether two of its seeds are equal.
-/

noncomputable section
namespace ConstantNoise
open Parameters
variable {α β I : Type} [Finite I]

/-- The elements of a finite type, in some fixed order. -/
@[irreducible] def listOf (I : Type) [Finite I] : List I := (@Finset.univ I (Fintype.ofFinite I)).toList

/-! ## Sampling hash blocks when they are first used -/

/-- The hash blocks that have been sampled or set. Here the blocks of an output are numbered from 0. -/
abbrev HashTable : Type := Shake × List F2 × ℕ → Option Tape

/-- Block `j` of an output, followed by zeros. -/
def Shake.block (f : Shake) (s : Tape) (j : ℕ) : Tape := tape ((s.drop (j * f.blockLength)).take f.blockLength)

/-- Set the output for the use `u` so that it begins with `v`, which is a whole number of blocks. -/
def HashTable.set [Format β] (table : HashTable) (u : Use) (v : β) : HashTable := fun key =>
  if key.1 = u.shake ∧ key.2.1 = u.input ∧ key.2.2 * u.shake.blockLength < bitLength β then
    some (u.shake.block (tape v) key.2.2)
  else table key

def HashTable.program [Format β] (table : HashTable) (u : I → Use) (v : I → β) : HashTable :=
  (listOf I).foldr (fun i table => table.set (u i) (v i)) table

/-- A computation that may sample hash blocks. -/
abbrev Lazy (α : Type) : Type := HashTable → Law (HashTable × α)

namespace Lazy

def pure (a : α) : Lazy α := fun table => .pure (table, a)

def bind (x : Lazy α) (f : α → Lazy β) : Lazy β := fun table => (x table).bind fun r => f r.2 r.1

def map (x : Lazy α) (f : α → β) : Lazy β := x.bind fun a => pure (f a)

open Classical in
/-- Run `f i` for each `i` in turn. -/
def each [Zero β] (f : I → Lazy β) : Lazy (I → β) :=
  (listOf I).foldr (fun i earlier => earlier.bind fun v => (f i).map (Function.update v i)) (pure 0)

def block (key : Shake × List F2 × ℕ) : Lazy Tape := fun table =>
  match table key with
  | some block => .pure (table, tape (block.take key.1.blockLength))
  | none => (unif (Str key.1.blockLength)).map fun v => (Function.update table key (some (tape v)), tape v)

/-- A value that fits in the first hash block. -/
def get [Format β] (u : Use) : Lazy β := (block (u.shake, u.input, 0)).map ofBits

/-- A column of S takes four hash blocks. -/
def column (u : Use) : Lazy (Str k) :=
  (each fun j : Fin 4 => (block (.shake256, u.input, j.val)).map (·.take 1088)).map reread

/-- Step 2 of Enc. -/
def randomness (r₀ : Str 384) (rnd : Str 256) : Lazy Randomness :=
  let σ : Str 256 := reread r₀
  (each fun p : Fin 6 × Fin 5267 => get (.code r₀ p.1 p.2)).bind fun (code : CodeBlocks) =>
  (each fun r => column (.secret σ rnd r)).bind fun (S : Secrets) =>
  (each fun i => get (.band σ i)).bind fun (band : Fin 1040 → Str 1344) =>
  (each fun i => get (.offset σ i)).bind fun (offsets : Fin 25816 → Str 1344) =>
  (each fun i => get (.coin σ rnd i)).map fun (coins : Coins) => (innerCodeOf code, S, (band, offsets), coins)

end Lazy

/-! ## The books -/

/-- The simulation keeps three tables. For each chain, the attacker's counter and the latest block. For each salt, the
number of complete chains. And under (h, salt, τ), a ciphertext with its shared key. -/
abbrev Books : Type :=
  (Chain → Str 32 × Str 1088) × (Salt → Str 128) × (Str 256 × Salt × Str 384 → Option (Ciphertext × SharedKey))

namespace Books
open Classical
variable (b : Books)

def empty : Books := (fun _ => (0, 0), fun _ => 0, fun _ => none)

def count (ch : Chain) : ℕ := num (b.1 ch).1

def last (ch : Chain) : Str 1088 := (b.1 ch).2

def tally (salt : Salt) : ℕ := num (b.2.1 salt)

def Complete (ch : Chain) : Prop := b.count ch = chainLength ch.2

def Evaluated (ξ : Str 704) : Prop := ∀ i, b.Complete (ξ, i)

/-- The input `x` is the next step of its chain. -/
def IsNext (x : ChainInput) : Prop :=
  b.count x.chain < chainLength x.chain.2 ∧ x = x.chain.input (b.count x.chain) (b.last x.chain)

/-- Record one more step of a chain. -/
def advance (ch : Chain) (block : Str 1088) : Books :=
  let salt := (messageParts ch.1).2.1
  (Function.update b.1 ch (bin 32 (b.count ch + 1), block),
    if b.count ch + 1 = chainLength ch.2 then Function.update b.2.1 salt (bin 128 (b.tally salt + 1)) else b.2.1, b.2.2)

/-- Tag and Slow of an evaluated input. -/
def tag (ξ : Str 704) : Str 384 := reread (b.last (ξ, 8))

@[inherit_doc tag]
def slow (ξ : Str 704) : SlowParts := reread (∑ i : Fin 8, b.last (ξ, i.castSucc))

/-- If ξ is a message input, encrypt it with the randomness `ρ` and the matrix of its h, and store the result. -/
def store (matrixOf : Str 256 → KeyMatrix) (ξ : Str 704) (ρ : Randomness) : Books :=
  let h := (messageParts ξ).1
  let salt := (messageParts ξ).2.1
  let m := (messageParts ξ).2.2
  let result := (compressedBody (matrixOf h) m ρ).map (headerOf salt (b.tag ξ) (b.slow ξ)).attach
  (b.1, b.2.1, if ξ = messageInput h salt m then Function.update b.2.2 (h, salt, b.tag ξ) result else b.2.2)

/-- The answer to a decapsulation query under the key with the hash `h`. -/
def lookup (h : Str 256) (ct : Ciphertext) : Option SharedKey :=
  (b.2.2 (h, ct.1, ct.2.1)).bind fun entry => if entry.1 = ct then some entry.2 else none

end Books

/-! ## Answering the attacker -/

variable {U c : ℕ}

/-- What the simulation prepares before it runs the attacker. -/
structure Setup (U c : ℕ) where
  hash : Fin U → Str 256
  matrix : Fin U → KeyMatrix
  challenge : Fin U × Fin c → Option (Ciphertext × SharedKey)

/-- The table that gives the matrix of a key from its hash. -/
def Setup.matrixOf (setup : Setup U c) : Str 256 → KeyMatrix :=
  (listOf (Fin U)).foldr (fun ν table => Function.update table (setup.hash ν) (setup.matrix ν)) 0

/-- The queries that have the form of a step of a chain. -/
def Query.chainInput : Query → Option ChainInput
  | .hash f x j => if f = .shake256 ∧ x.length = 1024 ∧ j ≤ 1 then some (ofBits (x.getD · 0)) else none
  | _ => none

/-- The one expensive step of the simulation, which it takes when ξ becomes evaluated. -/
def encryptEvaluated (matrixOf : Str 256 → KeyMatrix) (b : Books) (ξ : Str 704) : Lazy Books :=
  (Lazy.randomness (b.slow ξ).1 (b.slow ξ).2.2.1).map (b.store matrixOf ξ)

open Classical in
/-- Bring the books up to date after the attacker has received `block` for the input `x`. -/
def observe (matrixOf : Str 256 → KeyMatrix) (b : Books) (x : ChainInput) (block : Str 1088) : Lazy Books :=
  if b.IsNext x then
    let b := b.advance x.chain block
    if b.Evaluated x.1 then encryptEvaluated matrixOf b x.1 else .pure b
  else .pure b

def handle (setup : Setup U c) (s : HashTable × Books) : Query → Law ((HashTable × Books) × Tape)
  | .hash f x j => (Lazy.block (f, x, j - 1) s.1).bind fun r =>
    match (Query.hash f x j).chainInput with
    | none => .pure ((r.1, s.2), r.2)
    | some x => (observe setup.matrixOf s.2 x (r.2.take 1088) r.1).map fun s => (s, r.2)
  | .decaps ν ct => .pure (s, if h : ν < U then flagged (s.2.lookup (setup.hash ⟨ν, h⟩) ct) else 0)
  | .challenge ν t => .pure (s, if h : ν < U ∧ t < c then flagged (setup.challenge (⟨ν, h.1⟩, ⟨t, h.2⟩)) else 0)

/-- What the experiments look at after the run: the hashes of the keys, the salts of the challenges, and the books. -/
structure Outcome (U c : ℕ) where
  hash : Fin U → Str 256
  salt : Fin U × Fin c → Salt
  books : Books

/-- **The event Ask_t**: the attacker has completed a chain of the message input of the challenge `t`. -/
def Outcome.Asks (o : Outcome U c) (t : Fin U × Fin c) (m : Message) : Prop :=
  ∃ i, o.books.Complete (messageInput (o.hash t.1) (o.salt t) m, i)

/-- **The simulation**, for the matrices `M` of the keys, and the matrices `Z` and messages `m` of the challenges.
A row of A fills four hash blocks together with its padding. -/
def simulate (A : Attacker U) (M : Fin U → KeyMatrix) (Z : Fin U × Fin c → Body) (m : Fin U × Fin c → Message) :
    Law (Outcome U c) :=
  (unif (Fin U → Str 256)).bind fun seedA =>
  (unif (Fin U × Fin n → Str 320)).bind fun padding =>
  (unif (Fin U × Fin c → Header)).bind fun header =>
  let pk : Fin U → PublicKey := fun ν => (label, seedA ν, back (M ν))
  (Lazy.each (fun ν => Lazy.get (β := Str 256) (.key (pk ν))) fun _ => none).bind fun hashes =>
  (Lazy.each (β := CodeBlocks) (fun t => Lazy.each fun p => Lazy.get (.code (header t).r₀ p.1 p.2)) hashes.1).bind fun codes =>
  (Law.pi fun t => sim (Z t + codeword (innerCodeOf (codes.2 t)) (m t))).bind fun sent =>
  let table := codes.1
    |>.program (fun p : (Fin U × Fin c) × Fin 25816 => .offset (header p.1).σ p.2) (fun p => (sent p.1).1.2 p.2)
    |>.program (fun p : (Fin U × Fin c) × Fin 1040 => .band (header p.1).σ p.2) (fun p => (sent p.1).1.1 p.2)
    |>.program (fun p : Fin U × Fin n => .row (seedA p.1) p.2) (fun p => (front (M p.1) p.2, padding p))
  let setup : Setup U c := ⟨hashes.2, M, fun t => some ((header t).attach (sent t).2)⟩
  ((A pk).runWith (handle setup) (table, Books.empty)).map fun s => ⟨hashes.2, fun t => (header t).salt, s.2⟩

/-! ## The experiments -/

def honestBodies (c : ℕ) (M : Fin U → KeyMatrix) : Law (Fin U × Fin c → Body) := Law.pi fun t => noisyParities (M t.1)

variable [NeZero U] (A : Attacker U) (c : ℕ) [NeZero c]

open Classical in
/-- **The key experiment** uses its input as a uniformly chosen key, and watches for Ask at the challenges of this key. -/
def keyExperiment (input : KeyMatrix) : Law Bool :=
  (unif (Fin U)).bind fun ν =>
  (honestKey.iid (Fin U)).bind fun M =>
  (honestBodies c (Function.update M ν input)).bind fun Z =>
  (unif (Fin U × Fin c → Message)).bind fun m =>
  (simulate A (Function.update M ν input) Z m).map fun o => decide (∃ t, o.Asks (ν, t) (m (ν, t)))

/-- **A column experiment** uses its input as a uniformly chosen challenge and as the key of this challenge. -/
def columnExperiment (watch : Outcome U c → Fin U × Fin c → Message → Law Bool) (input : KeyMatrix × Body) : Law Bool :=
  (unif (Fin U × Fin c)).bind fun t =>
  (honestKey.iid (Fin U)).bind fun M =>
  (honestBodies c (Function.update M t.1 input.1)).bind fun Z =>
  (unif (Fin U × Fin c → Message)).bind fun m =>
  (simulate A (Function.update M t.1 input.1) (Function.update Z t input.2) m).bind fun o => watch o t (m t)

variable {c}

open Classical in
/-- The first column experiment watches for Ask_t. -/
def watchMessage (o : Outcome U c) (t : Fin U × Fin c) (m : Message) : Law Bool := .pure (decide (o.Asks t m))

/-- The second one outputs 1 with probability 2^-119 for each complete chain that has the salt of the challenge. -/
def watchSalt (o : Outcome U c) (t : Fin U × Fin c) (_ : Message) : Law Bool :=
  (unif (Str 119)).map fun l => decide (num l < o.books.tally (o.salt t))

/-- **The cost of a run.** The three experiments take the time T + 2^26.9 q_D + 2^36 N + 2^38 U, less the 2^37.6 that
the solver for SD spends on preparing a run. -/
def ExperimentsAreCheap : Prop :=
  ∀ (U c : ℕ) [NeZero U] [NeZero c] (T qD : ℕ) (A : Attacker U), U ≤ 2 ^ 7 → U * c ≤ 2 ^ 64 → A.Within T qD (U * c) →
    ∀ time : ℕ, time + 210 * 10 ^ 9 = T + 125000000 * qD + 2 ^ 36 * (U * c) + 2 ^ 38 * U → time < 2 ^ 143 →
      Experiment time (keyExperiment A c) ∧ Experiment time (columnExperiment A c watchMessage) ∧
        Experiment time (columnExperiment A c watchSalt)

end ConstantNoise
