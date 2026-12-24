import PathHiding.Garbling.Nodes
import PathHiding.Garbling.Privacy
import PathHiding.Trees.Keys

/-!
# Garbling a circuit together with its input

The pads come from a tree pseudorandom function, applied to the names of the gates. So one garbled gate takes time
polynomial in the length `w` of a name, and not in the size of the circuit.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace PathHiding.Garbling
open Complexity Cryptography

attribute [small_rule] isProj_table isProj_outputAt

section
variable {ι κ : Type} [Finite ι] [Finite κ] [Coded ι] [Coded κ] {N w : ℕ} (G : Generator N) (C : Netlist ι κ)

def garbleCircuit (x : ι → F2) (ω : Str w → GateSecret N) : Str w → GarbledGate N :=
  garble (prf G (Pads N)) (wiring C) (fun j => table C x (node C j)) ω

def evaluate (W : Str w → GarbledGate N) : κ → F2 :=
  fun k => readGate (prf G (Pads N)) (wiring C) (C.1 + 2) W (nameOf w (.inr k : Node C))

/-- The simulator knows only the output `y`. It garbles constants. -/
def simulate (y : κ → F2) (ω : Str w → GateSecret N) : Str w → GarbledGate N :=
  garble (prf G (Pads N)) (wiring C) (fun j _ => outputAt C y (node C j)) ω

variable {C} in
theorem evaluate_garbleCircuit (room : Nat.card (Node C) ≤ 2 ^ w) (x : ι → F2) (ω : Str w → GateSecret N) :
    evaluate G C (garbleCircuit G C x ω) = C.run x :=
  funext fun k => (readGate_garble (ranked room) (hasValues room x) ω
    ((output_iff C).2 (by rw [node_nameOf room]; exact Nat.lt_succ_self _))).trans
      (congrArg (valueAt C x) (node_nameOf room (.inr k)))

end

@[small_rule] theorem small_garbleCircuit : ∃ e, ∀ {ι κ : Type} [Finite ι] [Finite κ] [Coded ι] [Coded κ] {N w : ℕ}
    (G : Generator N) (C : Netlist ι κ),
      Small (N + G.1 + w + 2 ^ w) e fun p : (ι → F2) × (Str w → GateSecret N) => garbleCircuit G C p.1 p.2 := by small

@[small_rule] theorem small_simulate : ∃ e, ∀ {ι κ : Type} [Finite ι] [Finite κ] [Coded ι] [Coded κ] {N w : ℕ}
    (G : Generator N) (C : Netlist ι κ) (ω : Str w → GateSecret N), Small (N + 2 ^ w) e fun y => simulate G C y ω := by small

/-- The garbling can be simulated from the output. -/
theorem garbleCircuit_alike {j : ℕ} : ∃ e, ∀ {A : Budget} {ι κ : Type} [Finite ι] [Finite κ] [Coded ι] [Coded κ] {N w : ℕ}
    {G : Generator N} {C : Netlist ι κ}, SecureGenerator A G → Nat.card (Node C) ≤ 2 ^ w → AtMost A.size j (2 ^ w) →
      ∀ x, law (garbleCircuit (w := w) G C x) ∼[A, e] law (simulate G C (C.run x)) :=
  ⟨_, fun hG room few x => garble_alike.choose_spec (prf_alike.choose_spec hG _ (by small) few) hG.key_le few.card_str
    (few.of_le (by rw [card_node] at room; omega)) (ranked room) (hasValues room x) (valueAt_output _ x)⟩

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {N w : α → ℕ} {G : ∀ a, Generator (N a)}

@[ptime] theorem ptime_label {σ : ∀ a, GateSecret (N a)} {b : α → F2} (hσ : PTime e σ) (hb : PTime e b) :
    PTime e fun a => label (σ a) (b a) := by
  unfold label
  ptime

@[ptime] theorem ptime_mask {wi : ∀ a, Wiring (Str (w a))} {p : ∀ a, F2 → Pads (N a)} {row : α → Row} (hN : PTime e N)
    (hwi : PTime e wi) (hp : PTime e p) (hrow : PTime e row) : PTime e fun a => mask (wi a) (p a) (row a) := by
  unfold mask
  ptime

variable {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]
  {C : ∀ a, Netlist (ι a) (κ a)}

@[ptime] theorem ptime_evaluate {W : ∀ a, Str (w a) → GarbledGate (N a)} (hN : PTime e N) (hw : PTime e w) (hG : PTime e G)
    (hC : PTime e C) (hι : Listed e ι) (hκ : Listed e κ) (hW : PTime e W) : PTime e fun a => evaluate (G a) (C a) (W a) := by
  have : Listed e fun a => Str (w a) := hW.listed
  have : PTime e fun a => wiring (w := w a) (C a) := .lam this (by ptime)
  unfold evaluate readGate decryptRows
  ptime

end PathHiding.Garbling
