import PathHiding.Garbling.Decomposable

/-!
# Slots, and the small circuit that reads one (Sections 5 and 11.1)

The wiring of the obfuscator is too long for the program of a node, so it is kept in a public string, with one *slot* for
each depth and each gate. A small circuit turns a slot into a garbled gate. The node program will garble that circuit.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

@[simp] theorem ofBits_bits {X : Type} [Bits X] [AddCommGroup X] [LinearBits X] (x : X) :
    (bitsEquiv X).symm (bits x) = x := (bitsEquiv X).symm_apply_apply x

/-- A tree program, a generator, and the number `l` of inputs that the obfuscator allows. -/
structure Plan where
  (d m N l : ℕ)
  P : ProgramCircuits d m
  G : Generator N

namespace Plan

instance : Coded Plan :=
  .comap (β := Σ d m N _ : ℕ, ProgramCircuits d m × Generator N) (fun T => ⟨T.d, T.m, T.N, T.l, T.P, T.G⟩)
    fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by cases h; rfl

variable (T : Plan)

/-- The powers of this number are called small. -/
def size : ℕ := T.P.size + T.l + T.N + T.G.1

def layerBits : ℕ := T.d.log2 + 1
def gateBits : ℕ := T.l - T.layerBits

abbrev Layer : Type := Str T.layerBits
abbrev Gate : Type := Str T.gateBits
abbrev Address : Type := Str (T.layerBits + T.gateBits)

/-- A node consists of its depth, its state, the key for its labels, and a seed for its children's keys. -/
abbrev Node : Type := T.Layer × Str T.P.stateLength × Str T.N × Str T.N

/-! ## The small circuit that reads a slot -/

abbrev Slot : Type := WiringWord (Idx T.Node) T.gateBits × GarbledGate T.N
abbrev Cell : Type := Idx T.Slot

/-- The hidden input of a small garbling says how to obtain a garbled gate. There are two ways. -/
abbrev Recipe : Type := F2 × GarbledGate T.N × T.Node × Str T.N × T.Gate

/-- Garble gate `j` of the circuit that obfuscates the program of `child`, with coins derived from `key`. -/
def garbling (child : T.Node) (key : Str T.N) (j : T.Gate) : T.Recipe := (0, 0, child, key, j)

/-- Decrypt the gate from the slot. Only the proof uses this. -/
def decrypting (mask : GarbledGate T.N) : T.Recipe := (1, mask, 0)

/-- The paper's function `V`. -/
def follow (recipe : T.Recipe) (slot : T.Slot) : GarbledGate T.N :=
  if recipe.1 = 0 then garbledGate T.G (bits recipe.2.2.1) recipe.2.2.2.1 recipe.2.2.2.2 slot.1 else slot.2 + recipe.2.1

section
variable {α : Type} {e : α → Tree} {T : α → Plan} (h : PTime e T)
include h
@[ptime] theorem ptime_d : PTime e fun a => (T a).d := PTree.fst h
@[ptime] theorem ptime_m : PTime e fun a => (T a).m := (PTree.snd h).fst
@[ptime] theorem ptime_N : PTime e fun a => (T a).N := (PTree.snd h).snd.fst
@[ptime] theorem ptime_l : PTime e fun a => (T a).l := (PTree.snd h).snd.snd.fst
@[ptime] theorem ptime_P : PTime e fun a => (T a).P := (PTree.snd h).snd.snd.snd.fst
@[ptime] theorem ptime_G : PTime e fun a => (T a).G := (PTree.snd h).snd.snd.snd.snd
@[ptime] theorem ptime_layerBits : PTime e fun a => (T a).layerBits := (ptime_d h).log2.succ
@[ptime] theorem ptime_gateBits : PTime e fun a => (T a).gateBits := (ptime_l h).subNat (ptime_layerBits h)

@[ptime] theorem ptime_follow {recipe : ∀ a, (T a).Recipe} {slot : ∀ a, (T a).Slot} (hr : PTime e recipe)
    (hs : PTime e slot) : PTime e fun a => (T a).follow (recipe a) (slot a) := by
  unfold follow
  ptime

end

theorem exists_slotCircuit : ∃ C : ∀ T : Plan, Netlist (Idx T.Recipe ⊕ T.Cell) (Idx (GarbledGate T.N)), PTime enc C ∧
    ∀ T recipe slot, (C T).run (Sum.elim (bits recipe) (bits slot)) = bits (T.follow recipe slot) := by
  have : PTime (enc : Plan → Tree) fun T => T := .self
  obtain ⟨C, hC, run⟩ := exists_netlist (e := enc) (fun (T : Plan) (v : Idx T.Recipe ⊕ T.Cell → F2) =>
    bits (T.follow ((bitsEquiv _).symm fun i => v (.inl i)) ((bitsEquiv _).symm fun i => v (.inr i))))
    (by ptime) (by ptime) (by ptime)
  exact ⟨C, hC, fun T recipe slot => by simp only [run, Sum.elim_inl, Sum.elim_inr, ofBits_bits]⟩

def slotCircuit : Netlist (Idx T.Recipe ⊕ T.Cell) (Idx (GarbledGate T.N)) := exists_slotCircuit.choose T

theorem run_slotCircuit (recipe : T.Recipe) (slot : T.Slot) :
    T.slotCircuit.run (Sum.elim (bits recipe) (bits slot)) = bits (T.follow recipe slot) :=
  exists_slotCircuit.choose_spec.2 T recipe slot

end Plan
end PathHiding
