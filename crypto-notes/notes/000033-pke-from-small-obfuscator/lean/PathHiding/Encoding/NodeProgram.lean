import PathHiding.Encoding.Slots

/-!
# The program of a node (Sections 5 and 11.1)

The truth table of a node has an entry for each *address*, which is a layer and a gate of the obfuscator. A public *slot*
belongs to each address, and the node has two *labels* for each cell of the slot. Each label locks a message about each
child: the child's label for the same cell and bit, and a share of a small garbling. In the layer of the node's depth, the
shares for the actual contents of a slot combine to one gate of the garbled circuit that obfuscates the child's program.

Nothing here depends on the obfuscator, which is why the program can be smaller than it. The paper reserves room in this
program for punctured keys, a threshold and an override. Here the proof obfuscates other programs when it needs those.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

namespace Plan
variable (T : Plan)

/-- The labels at one address. -/
abbrev Labels : Type := T.Cell → F2 → Str T.N

def labels (key : Str T.N) : T.Address → T.Labels := prf T.G T.Labels key

/-- The shares of one small garbling. -/
abbrev Shares : Type := T.Cell → F2 → Share T.N T.slotCircuit

/-- The small garblings of a family of recipes, one for each gate, with coins derived from `key`. -/
def shares (recipe : T.Gate → T.Recipe) (key : Str T.N) (j : T.Gate) : T.Shares :=
  share T.G T.slotCircuit (bits (recipe j)) (prf T.G (Str T.N) key j)

/-- What one label locks: a label and a share for each child. -/
abbrev Payload : Type := F2 → Str T.N × Share T.N T.slotCircuit
abbrev Messages : Type := T.Cell → F2 → T.Payload

/-- The messages of a node of depth `i`, given the labels and the small garblings for its children. -/
def messages (i : T.Layer) (labels : F2 → T.Address → T.Labels) (shares : F2 → T.Gate → T.Shares) (g : T.Address) :
    T.Messages :=
  fun ξ v b => (labels b g ξ v, if left g = i then shares b (right g) ξ v else 0)

/-- An entry holds the output if the node is a leaf, and otherwise the locked messages. -/
abbrev Entry : Type := Str T.m × T.Messages

def lock (labels : T.Labels) (M : T.Messages) : T.Entry := (0, fun ξ v => M ξ v + expand T.G T.Payload (labels ξ v))

/-- For a child there are its own two keys, a key for the large garbling, and a key for the small ones. -/
abbrev ChildKeys : Type := (Str T.N × Str T.N) × Str T.N × Str T.N

/-- The real messages of a node with the depth `i` and the state `a`. -/
def realMessages (i : T.Layer) (a : Str T.P.stateLength) (keys : F2 → T.ChildKeys) : T.Address → T.Messages :=
  T.messages i (fun b => T.labels (keys b).1.1) fun b =>
    T.shares (T.garbling (bin _ (num i + 1), T.P.program.next a b, (keys b).1) (keys b).2.1) (keys b).2.2

/-- **The program of a node.** -/
def nodeProgram : T.Node → T.Address → T.Entry := fun (i, a, key, seed) g =>
  if i = bin _ T.d then (T.P.program.out a, 0)
  else T.lock (T.labels key g) (T.realMessages i a (expand T.G _ seed) g)

end Plan
end PathHiding
