import Majority.Definitions.Circuits
import Majority.Background.Cube
import Shared.Complexity.Boolean.GateSets

/-!
# The nodes of a circuit

As in the paper, we identify an input with its set of ones. A subcube is then an interval of sets, from `lo` to `hi`.
-/

namespace Majority.Circuits
open Complexity Finset

variable {ι κ : Type} (C : Circuit ι κ)

/-- A variable, a constant or a gate. -/
abbrev Node := Source ι C.size

theorem node_induction {P : Node C → Prop} (input : ∀ i, P (.input i)) (const : ∀ b, P (.const b))
    (gate : ∀ j, (∀ a, P (C.arg j a)) → P (.gate j)) (w : Node C) : P w := by
  have of_gates (w : Node C) (h : ∀ j, w = .gate j → P (.gate j)) : P w := by
    cases w
    exacts [input _, const _, h _ rfl]
  exact of_gates w fun j _ => C.gate_induction (fun j ih => gate j fun a => of_gates _ (ih a)) j

/-- A set of gates that contains the gates that they read. -/
def IsSubcircuit (G : Finset (Fin C.size)) : Prop := ∀ j ∈ G, ∀ a i, C.arg j a = .gate i → i ∈ G

variable [DecidableEq ι]

/-- The input whose ones are `S`. -/
def point (S : Finset ι) : ι → Bool := fun i => i ∈ S

@[simp] theorem ones_point [Fintype ι] (S : Finset ι) : ones (point S) = #S := by simp [ones_eq_card, point]

theorem point_mono {S T : Finset ι} (h : S ⊆ T) : point S ≤ point T := fun i => by
  simpa [point, Bool.le_iff_imp] using @h i

/-- The value of a node at the input `S`. -/
def val (w : Node C) (S : Finset ι) : Bool := C.wire (point S) w

theorem val_input (i : ι) (S : Finset ι) : val C (.input i) S = decide (i ∈ S) := rfl

theorem val_gate (j : Fin C.size) (S : Finset ι) : val C (.gate j) S = (C.gate j).fn fun a => val C (C.arg j a) S :=
  C.value_eq _ j

theorem val_gate_congr {j : Fin C.size} {S T : Finset ι} (h : ∀ a, val C (C.arg j a) S = val C (C.arg j a) T) :
    val C (.gate j) S = val C (.gate j) T := by
  simp only [val_gate, h]

theorem exists_node_of_computes {f : BoolFn ι} (h : Computes C f) : ∃ w, ∀ S, val C w S = f (point S) :=
  h.elim fun k hk => ⟨C.out k, fun _ => (C.eval_eq _ k).symm.trans (hk _)⟩

/-- The node is constant on the subcube from `lo` to `hi`. -/
def ConstantOn (w : Node C) (lo hi : Finset ι) : Prop := ∃ b, ∀ S, lo ⊆ S → S ⊆ hi → val C w S = b

variable {C} {w : Node C} {lo hi S T : Finset ι}

theorem ConstantOn.mono (h : ConstantOn C w lo hi) (hS : lo ⊆ S) (hT : T ⊆ hi) : ConstantOn C w S T :=
  h.imp fun _ hb _ h₁ h₂ => hb _ (hS.trans h₁) (h₂.trans hT)

theorem ConstantOn.eq (h : ConstantOn C w lo hi) (hS : lo ⊆ S) (hST : S ⊆ T) (hT : T ⊆ hi) : val C w S = val C w T :=
  h.elim fun _ hb => (hb S hS (hST.trans hT)).trans (hb T (hS.trans hST) hT).symm

end Majority.Circuits
