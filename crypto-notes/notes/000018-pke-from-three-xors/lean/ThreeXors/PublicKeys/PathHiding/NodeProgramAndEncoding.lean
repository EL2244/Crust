import ThreeXors.PublicKeys.PathHiding.TreePrograms
import Foundations.Bits.Binary
import Foundations.Prob.Keeps
import Foundations.Prob.Plant

/-! # The path-hiding encoding

The construction behind Theorem 14.10, with its components left abstract. The reader walks from the root to a leaf, and
at each node holds an obfuscation of a small node program, from which it gets the obfuscation for a child.

The node program cannot run the obfuscator, whose circuit is larger than the programs that it obfuscates. But that
circuit is smaller than their truth tables. So the node program hands out a garbling of it, the **outer garbling**, one
garbled gate or *piece* for each input.

Even the wiring of the obfuscator is too long for the node program to know. So in place of a piece it outputs an **inner
garbling** of a small circuit (`choose`) that computes the piece from the wiring of the gate. The inner circuit also
reads one block of a long public random string, which only the proof uses. The reader needs labels for these public
inputs. The encoding contains the labels of the root, and each node program turns its own labels into those of its
children.

**Security.** We go down the path one level at a time. The outer garbling for the child on the path is masked and placed
in the public string, and the inner garblings are switched, gate by gate, to read it from there (`SwitchingOneGate`).
The node then no longer needs the state of this child, and the outer garbling is simulated from the child's obfuscation
(`HybridsAlongPath`). Each switch needs that the unused labels are secret (`PuncturingNodeKey`, `ExtendingContexts`).

**Notation.** A key has `n` bits, a level `u` bits and the address of a gate `w` bits. `KX` is the type of keys that may
be punctured, `Om` that of the wirings of a gate and `Pc` that of pieces. An inner garbling lies in `R`, its coins in
`Ω` and its one-time pads in `Pd`. An obfuscated program lies in `Text`, the obfuscator's coins in `Rho`, and the coins
for simulating the outer garbling in `Ξ`. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Path.Pass

/-! ## Node data -/

/-- A group is a level of the tree together with a gate of the obfuscator. It has one block of the public string and one
set of labels. -/
abbrev Group (u w : ℕ) : Type := V u × V w

/-- The public inputs of the inner circuit: the bits of the wiring of a gate and of one block of the public string. -/
abbrev Cell (Om Pc : Type) [Bits Om] [Bits Pc] : Type := Idx (Om × Pc)

/-- What determines the outer garbling for a child: its depth, its state, the key for its labels, and a seed for all its
other coins. -/
abbrev Seed (n u : ℕ) (St KX : Type) : Type := V u × St × KX × V n

/-- What a node knows about a child: its seed, a key for the coins of the inner garblings, a key for masks, and a
threshold. The last two are zero except in the hybrids. -/
abbrev Record (n u w : ℕ) (St KX : Type) : Type := Seed n u St KX × KX × V n × V (w + 1)

/-- The data of a node: a flag that marks leaves and the output there, the key for its labels, its depth, and the
records of its two children. -/
abbrev Short (n u w : ℕ) (St Out KX : Type) : Type := (F2 × Out) × KX × V u × (F2 → Record n u w St KX)

/-- The hidden input of the inner circuit. If its flag is set it holds a mask, and otherwise the seed of a child and the
address of a gate. -/
abbrev Hidden (n u w : ℕ) (St KX Pc : Type) : Type := (F2 × Pc) × Seed n u St KX × V w

/-- An output of the node program: masked labels of a child, an inner garbling, and the output at a leaf. Only one of
the three is used at a time. -/
abbrev Entry (n : ℕ) (C R Out : Type) : Type := (C → F2 → V n) × R × Out

/-- A flag, a group, and the outputs at that group for both children. The hybrids use it to hardwire these outputs into
the node program. -/
abbrev Override (u w : ℕ) (Y : Type) : Type := F2 × Group u w × (F2 → Y)

/-- The fresh keys that a node holds for each child: the key for the child's labels, the child's seed, and the key for
the coins of the inner garblings. -/
abbrev Kids (n : ℕ) : Type := F2 → V n × V n × V n

/-- A puncturable function on groups. A punctured key gives the right value at every other group. -/
structure Keys (n u w : ℕ) (KX : Type) : Type where
  /-- The value of the function with an ordinary key. -/
  leaf : V n → Group u w → V n
  /-- The value of the function with a key that may be punctured. -/
  value : KX → Group u w → V n
  /-- An ordinary key, as a key that is not punctured. -/
  whole : V n → KX
  /-- The key punctured at one group. -/
  punc : Group u w → V n → KX
  value_whole : ∀ k, value (whole k) = leaf k
  value_punc : ∀ g k g', g' ≠ g → value (punc g k) g' = leaf k g'

/-- The tree program, its depth and the puncturable function. They determine the data of a node in the real encoding. -/
structure Frame (n u w : ℕ) (St Out KX : Type) : Type extends Program St Out, Keys n u w KX where
  depth : ℕ

namespace Frame
variable {n u w : ℕ} {St Out KX : Type} (F : Frame n u w St Out KX)

/-- The record of a child at depth `i` in the state `s` with the keys `κ`, as it is in the real encoding. -/
def record (i : V u) (s : St) (κ : V n × V n × V n) : Record n u w St KX :=
  ((i, s, F.whole κ.1, κ.2.1), F.whole κ.2.2, 0, 0)

/-- The depth `i + 1`, in binary. -/
def succ (i : V u) : V u := bin u (num i + 1)

/-- The data of a node in the real encoding, at depth `i` in the state `s`. Its labels come from the key `k`, and `τ`
holds the keys for its children. -/
def normal (i : V u) (s : St) (k : KX) (τ : Kids n) : Short n u w St Out KX :=
  ((if num i = F.depth then 1 else 0, F.out s), k, i, fun b => F.record (succ i) (F.next s b) (τ b))

end Frame

/-- The function of the inner circuit, whose public input `p` is a wiring and a block of the public string. It computes
one piece of the outer garbling from the wiring or, if the flag is set, unmasks the block. -/
def choose {n u w : ℕ} {St KX Om Pc : Type} [Add Pc] (piece : Seed n u St KX → V w → Om → Pc)
    (h : Hidden n u w St KX Pc) (p : Om × Pc) : Pc :=
  if h.1.1 = 1 then p.2 + h.1.2 else piece h.2.1 h.2.2 p.1

/-! ## The program of a node -/

/-- The components of the node program, none of which depends on the obfuscator. -/
structure Parts (n u w : ℕ) (St Out KX Om Pc Pd Ω R : Type) [Bits Om] [Bits Pc] : Type
    extends Frame n u w St Out KX where
  /-- Expands the value of a node's key at a group into the two labels of each cell. -/
  lab : V n → Cell Om Pc → F2 → V n
  /-- Expands a label into two pads for each child: one masks a label of the child, and one serves in an inner
  garbling. -/
  pad : V n → F2 → V n × Pd
  /-- Expands a key into the coins of an inner garbling. -/
  coin : V n → Ω
  /-- Expands a key into one mask for each gate. -/
  mask : V n → V w → Pc
  /-- One gate of the outer garbling, from the seed of the child and the address and wiring of the gate. -/
  piece : Seed n u St KX → V w → Om → Pc
  /-- The inner garbling, from its coins, its hidden input and the two pads of each public input. -/
  garble : Ω → Hidden n u w St KX Pc → (Cell Om Pc → F2 → Pd) → R
  /-- Evaluates an inner garbling, given the public input and the pads that it selects. -/
  evaluate : (Cell Om Pc → F2) → (Cell Om Pc → Pd) → R → Pc

variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]

/-- Everything that is hardwired into a node program. -/
abbrev Datum (n u w : ℕ) (St Out KX Om Pc R : Type) [Bits Om] [Bits Pc] : Type :=
  Short n u w St Out KX × Override u w (Entry n (Cell Om Pc) R Out)

namespace Parts
variable (S : Parts n u w St Out KX Om Pc Pd Ω R) [Zero St] [Zero Out] [Zero KX] [Zero Pc] [Zero R]

/-- The hidden input of the inner garbling for the gate `j`. Gates below the threshold are read from the public string,
and the others are computed from the seed of the child. -/
def hidden (χ : Record n u w St KX) (j : V w) : Hidden n u w St KX Pc :=
  if num j < num χ.2.2.2 then ((1, S.mask χ.2.2.1 j), 0) else (0, χ.1, j)

/-- The output of a node at depth `i` for the child `χ` and the group `g`, where `T` holds the pads that the node's
labels expand to. At the node's own level it is an inner garbling. At other levels it is both labels of each cell of the
child, each masked by the pad of the matching label of the node. -/
def entry (i : V u) (χ : Record n u w St KX) (g : Group u w) (T : Cell Om Pc → F2 → V n × Pd) :
    Entry n (Cell Om Pc) R Out :=
  if g.1 = i then (0, S.garble (S.coin (S.value χ.2.1 g)) (S.hidden χ g.2) fun c v => (T c v).2, 0)
  else (fun c v => S.lab (S.value χ.1.2.2.1 g) c v + (T c v).1, 0, 0)

/-- **The node program.** Its input is a child and a group. A leaf always returns its output. Any other node returns
`entry`, unless the group is overridden. -/
def program (Δ : Datum n u w St Out KX Om Pc R) (x : F2 × Group u w) : Entry n (Cell Om Pc) R Out :=
  if Δ.1.1.1 = 1 then (0, 0, Δ.1.1.2)
  else if Δ.2.1 = 1 ∧ x.2 = Δ.2.2.1 then Δ.2.2.2 x.1
  else S.entry Δ.1.2.2.1 (Δ.1.2.2.2 x.1) x.2 fun c v => S.pad (S.lab (S.value Δ.1.2.1 x.2) c v) x.1

end Parts

/-! ## Definition of the encoding -/

/-- All components of the encoding: those of the node program, the obfuscator and the outer garbling. -/
structure System (n u w : ℕ) (St Out KX Om Pc Pd Ω R Text Rho Ξ : Type) [Bits Om] [Bits Pc] : Type
    extends Parts n u w St Out KX Om Pc Pd Ω R where
  /-- Obfuscates the node program with the given data. -/
  obf : Datum n u w St Out KX Om Pc R → Rho → Text
  /-- Runs an obfuscated node program. -/
  eval : Text → F2 × Group u w → Entry n (Cell Om Pc) R Out
  /-- The wiring of each gate of the obfuscator's circuit. -/
  wiring : V w → Om
  /-- The keys that a node with this seed holds for its children. -/
  kids : V n → Kids n
  /-- The coins with which a node with this seed is obfuscated. -/
  coins : V n → Rho
  /-- Evaluates the outer garbling. -/
  unpack : (V w → Pc) → Text
  /-- Simulates the outer garbling from its output. -/
  sim : Ξ → Text → V w → Pc

/-- An encoding: the public string, one label for each cell of each group, and the obfuscated program of the root. -/
abbrev View (n u w : ℕ) (Om Pc Text : Type) [Bits Om] [Bits Pc] : Type :=
  (Group u w → Pc) × (Group u w → Cell Om Pc → V n) × Text

namespace System
variable (S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ) [Zero St] [Zero Out] [Zero KX] [Zero R]

/-- The public input of the inner circuit at the group `g`, when the public string is `e`. -/
def cells (e : Group u w → Pc) (g : Group u w) : Cell Om Pc → F2 := bits (S.wiring g.2, e g)

/-- The labels that select the bits `β` at the group `g`, for a node whose key is `k`. -/
def labels (k : V n) (g : Group u w) (β : Cell Om Pc → F2) : Cell Om Pc → V n := fun c => S.lab (S.leaf k g) c (β c)

/-- The encoding with a given root program and public string. It adds the labels of the root, whose key is `k`. -/
def top (k : V n) (p : Text × (Group u w → Pc)) : View n u w Om Pc Text :=
  (p.2, fun g => S.labels k g (S.cells p.2 g), p.1)

/-- One step of the reader, from a node at depth `i` to its child `b`. It unmasks the labels of the child. It also
evaluates the inner garblings of level `i` to get the outer garbling, and evaluates that to get the obfuscated program
of the child. -/
def descend (e : Group u w → Pc) (i : V u) (b : F2) (p : (Group u w → Cell Om Pc → V n) × Text) :
    (Group u w → Cell Om Pc → V n) × Text :=
  (fun g c => (S.eval p.2 (b, g)).1 c (S.cells e g c) + (S.pad (p.1 g c) b).1,
    S.unpack fun j => S.evaluate (S.cells e (i, j)) (fun c => (S.pad (p.1 (i, j) c) b).2) (S.eval p.2 (b, i, j)).2.1)

/-- **The path-hiding encoding.** To encode, draw the public string and the keys, and obfuscate the program of the root.
To read, descend to the leaf and run its program. -/
def encoding : Encoding St Out ((Group u w → Pc) × V n × Kids n × Rho) (View n u w Om Pc Text) S.depth where
  enc s r := S.top r.2.1 (S.obf (S.normal 0 s (S.whole r.2.1) r.2.2.1, 0) r.2.2.2, r.1)
  read E z := (S.eval ((List.finRange S.depth).foldl
    (fun p (i : Fin S.depth) => S.descend E.1 (bin u i) (z i) p) E.2).2 0).2.2

/-- The whole outer garbling for the child with the seed `ζ`. -/
def pieces (ζ : Seed n u St KX) : V w → Pc := fun j => S.piece ζ j (S.wiring j)

variable [AddCommGroup Pc]

/-- The obfuscator and both garblings are perfectly correct. -/
structure Exact : Prop where
  /-- Every depth can be written with `u` bits. -/
  depth_lt : S.depth < 2 ^ u
  /-- An obfuscation computes the node program. -/
  obf : ∀ Δ ρ, S.eval (S.obf Δ ρ) = S.program Δ
  /-- An inner garbling evaluates to the value of the inner circuit. -/
  inner : ∀ ω h T p, S.evaluate (bits p) (fun c => T c (bits p c)) (S.garble ω h T) = choose S.piece h p
  /-- The outer garbling evaluates to the obfuscated program of the child. -/
  outer : ∀ i s k σ, S.unpack (S.pieces (i, s, k, σ)) = S.obf (S.normal i s k (S.kids σ), 0) (S.coins σ)

variable [Bits St] [Bits Out] [Bits KX] [Bits Pd] [Bits Ω] [Bits R] [Bits Text] [Finite Pc] [Finite Pd] [Nonempty Pd]
  [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]

/-- The obfuscator, the puncturable function, the four generators and both garblings are secure. -/
structure Secure (s : ℕ) (ε : ℝ) : Prop where
  /-- Node programs with the same truth table have indistinguishable obfuscations. -/
  obf : ∀ Δ Δ', S.program Δ = S.program Δ' → law (S.obf Δ) ≈[s, ε] law (S.obf Δ')
  /-- Next to a punctured key, the missing value looks uniform. -/
  punc : ∀ g, (law fun k => (S.punc g k, S.leaf k g)) ≈[s, ε] law fun p : V n × V n => (S.punc g p.1, p.2)
  lab : Pseudorandom s ε S.lab
  pad : Pseudorandom s ε S.pad
  coin : Pseudorandom s ε S.coin
  mask : Pseudorandom s ε S.mask
  /-- An inner garbling shows only its value, if the pads that the public input `p` does not select are uniform. -/
  inner : ∀ h h' p act, choose S.piece h p = choose S.piece h' p →
    (law fun q : Ω × _ => S.garble q.1 h (plant₂ act (bits p) q.2)) ≈[s, ε]
      law fun q : Ω × _ => S.garble q.1 h' (plant₂ act (bits p) q.2)
  /-- The outer garbling can be simulated from a fresh obfuscation of the child's program. -/
  outer : ∀ i a k, (law fun σ => S.pieces (i, a, k, σ)) ≈[s, ε]
    law fun q : (Kids n × Rho) × Ξ => S.sim q.2 (S.obf (S.normal i a k q.1.1, 0) q.1.2)

/-- The number `T` bounds the lengths and the circuits that the reductions run. -/
structure Small (T : ℕ) : Prop where
  obf : ∀ ρ, HasCirc (S.obf · ρ) T
  value : ∀ g, HasCirc (S.value · g) T
  lab : HasCirc S.lab T
  pad : HasCirc S.pad T
  coin : HasCirc S.coin T
  garble : ∀ h, HasCirc (fun p : Ω × _ => S.garble p.1 h p.2) T
  sim : ∀ ξ, HasCirc (S.sim ξ) T
  lens : n + len Pc + len (Om × Pc) + 1 ≤ T

/-! ## The hybrids of the security proof -/

/-- The invariant of the security proof. In a hybrid, the encoding is `Φ k` applied to the public string and the
obfuscated program of the node at depth `i` on the path, whose key is `k`. At each group of level at least `i`, it
reveals only the labels that the public input selects, up to an advantage `η`. -/
structure Context (Φ : V n → Text × (Group u w → Pc) → Law (View n u w Om Pc Text)) (i t s : ℕ) (η : ℝ) : Prop where
  /-- A reduction can apply `Φ k` at a cost of `t` gates. -/
  keeps : ∀ k, Keeps (Φ k) t
  /-- If the public input at `g` is `β`, the key `k` matters only through its punctured form and the labels for `β`. -/
  hide : ∀ g : Group u w, i ≤ num g.1 → ∀ β,
    ∃ Ψ : (KX × (Cell Om Pc → V n)) × Text × (Group u w → Pc) → Law (View n u w Om Pc Text), Keeps Ψ t ∧
      ∀ k p, S.cells p.2 g = β → Φ k p ≈[s, η] Ψ ((S.punc g k, S.labels k g β), p)

/-- The data of a node that is not a leaf, with the key `k`, the depth `i` and arbitrary records `χ`. -/
def body (k : KX) (i : V u) (χ : F2 → Record n u w St KX) : Short n u w St Out KX := (0, k, i, χ)

/-- The public string with the blocks of level `i` replaced by `v`. -/
def put (e : Group u w → Pc) (i : V u) (v : V w → Pc) : Group u w → Pc := fun g => if g.1 = i then v g.2 else e g

/-- The record of the child on the path once all gates are read from the public string. Its state and its seed are
erased, and the keys for its labels, for the inner garblings and for the masks remain. -/
def spent (k c : KX) (μ : V n) : Record n u w St KX := ((0, 0, k, 0), c, μ, bin (w + 1) (2 ^ w))

/-- The context for the child `b` of a node at depth `i`, whose other child has the state `a`. The node has a spent
record for `b`, and level `i` of the public string holds a masked simulation of the outer garbling, made from the
obfuscated program of `b`. -/
noncomputable def extend (Φ : V n → Text × (Group u w → Pc) → Law (View n u w Om Pc Text)) (i : V u) (b : F2) (a : St)
    (k' : V n) (p : Text × (Group u w → Pc)) : Law (View n u w Om Pc Text) :=
  (unif ((V n × V n) × (V n × V n × V n) × Ξ)).bind fun q => (unif (V n × Rho)).bind fun r =>
    Φ r.1 (S.obf (body (S.whole r.1) i fun b' => if b' = b then spent (S.whole k') (S.whole q.1.1) q.1.2
      else S.record (Frame.succ i) a q.2.1, 0) r.2, put p.2 i (S.sim q.2.2 p.1 + S.mask q.1.2))

/-- The hybrid in which the context `Φ` is applied to a real node at depth `i` in the state `a`, with fresh keys and a
uniform public string. -/
noncomputable def hybrid (Φ : V n → Text × (Group u w → Pc) → Law (View n u w Om Pc Text)) (i : V u) (a : St) :
    Law (View n u w Om Pc Text) :=
  (unif ((Group u w → Pc) × V n × Kids n × Rho)).bind fun r =>
    Φ r.2.1 (S.obf (S.normal i a (S.whole r.2.1) r.2.2.1, 0) r.2.2.2, r.1)

end System

end Pke.Path.Pass
