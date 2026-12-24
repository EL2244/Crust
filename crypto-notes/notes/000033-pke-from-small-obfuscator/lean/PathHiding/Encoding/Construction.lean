import PathHiding.Encoding.NodeCircuit
import PathHiding.Obfuscators.Universal

/-!
# The encoding (Construction 11.2)

An encoding has three parts: the random halves of the slots, the root's labels for the actual contents of the slots, and
an obfuscation of the root's program. From the last two, the reader obtains the same two things for a child.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

/-- A plan together with an obfuscator. -/
structure Encoder extends Plan where
  s : ℕ
  O : CircuitObfuscator l s

namespace Encoder
variable (I : Encoder)

/-- The description of a node's program. -/
def description (node : I.Node) : Description I.l I.s := .ofCircuit I.s I.nodeCircuit (bits node)

/-- The circuit that is garbled. It maps a node and coins to an obfuscation of the node's program. -/
def nodeObfuscator : Netlist (Idx I.Node ⊕ Fin I.O.coins) (Fin I.O.length) :=
  ⟨_, rewire (Sum.elim (fun p => (describe I.s I.nodeCircuit p).elim (fun i => .inl (.inl i)) .inr) fun r => .inl (.inr r))
    I.O.obfCircuit.2⟩

/-- The random halves of the slots. -/
abbrev Slots : Type := I.Address → GarbledGate I.N

/-- The slot at an address records the wiring of its gate, and holds a random string. -/
def slot (e : I.Slots) (g : I.Address) : I.Slot := (wiringWord I.nodeObfuscator (right g), e g)

/-- One label for each cell of each slot. -/
abbrev KnownLabels : Type := I.Address → I.Cell → Str I.N

/-- The labels of the bits that the slots actually hold. -/
def knownLabels (e : I.Slots) (labels : I.Address → I.Labels) : I.KnownLabels :=
  fun g ξ => labels g ξ (bit ξ (I.slot e g))

/-- What the reader holds at a node. -/
abbrev Foothold : Type := I.KnownLabels × Str I.O.length

def foothold (e : I.Slots) (node : I.Node) (ρ : Str I.O.coins) : I.Foothold :=
  (I.knownLabels e (I.labels node.2.2.1), I.O.obf (I.description node) ρ)

/-- The slots, the root's keys, and a string that is long enough for the coins of any compressing obfuscator. -/
abbrev Coins : Type := I.Slots × (Str I.N × Str I.N) × Str (2 ^ I.l)

def encode (a : Str I.P.stateLength) (coins : I.Coins) : I.Slots × I.Foothold :=
  (coins.1, I.foothold coins.1 (bin _ 0, a, coins.2.1) (resize _ _ coins.2.2))

/-- An entry of the truth table of an obfuscated node program. -/
def entry (Θ : Str I.O.length) (g : I.Address) : I.Entry :=
  (bitsEquiv _).symm (Padding.read (I.O.eval Θ (resize _ _ g)))

/-- The message about the child `b` that the reader's label for one cell unlocks. -/
def unlock (e : I.Slots) (here : I.Foothold) (g : I.Address) (ξ : I.Cell) (b : F2) : Str I.N × Share I.N I.slotCircuit :=
  ((I.entry here.2 g).2 ξ (bit ξ (I.slot e g)) + expand I.G I.Payload (here.1 g ξ)) b

/-- One step down from depth `i` to the child `b`. The messages give the reader the child's labels, and shares from which
she gets each gate of the garbled obfuscator. She evaluates that. -/
def descend (e : I.Slots) (i : ℕ) (b : F2) (here : I.Foothold) : I.Foothold :=
  (fun g ξ => (I.unlock e here g ξ b).1, evaluate I.G I.nodeObfuscator fun j : I.Gate =>
    (bitsEquiv _).symm (combine I.G I.slotCircuit fun ξ => (I.unlock e here (Fin.append (bin _ i) j) ξ b).2))

def read (encoded : I.Slots × I.Foothold) (z : Str I.d) : Str I.m :=
  (I.entry ((List.range I.d).foldl (fun here i => I.descend encoded.1 i ((List.ofFn z).getD i 0) here) encoded.2).2 0).1

/-- The obfuscator takes the node program, and the truth table has room for the obfuscator once for each depth. -/
structure HasRoom : Prop where
  program : len I.Node + I.nodeCircuit.1 + len I.Entry ≤ I.s
  table : 4 * (I.d + 1) * I.O.work ≤ 2 ^ I.l
  pos : 0 < I.s

end Encoder
end PathHiding
