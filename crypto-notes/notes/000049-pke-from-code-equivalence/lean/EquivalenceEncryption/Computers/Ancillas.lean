import EquivalenceEncryption.Computers.Circuits
import Shared.Complexity.PolyTime.Search.Numbering

/-! # Circuits with clean ancillas

Ancillas that start and end in |0⟩ can be shared by any number of circuits, so after this file we need not keep track of them. -/

noncomputable section
namespace EquivalenceEncryption.Circuits
open Matrix Function Complexity Shared.Quantum
variable {α : Type} {e : α → Tree} {ι κ β : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
  [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] {U V : ∀ a, Op (ι a → Bool)}

/-- A machine writes a circuit that applies `U a` with the help of the clean ancillas `κ a`. -/
def BuildableWith (e : α → Tree) (κ : α → Type) [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (U : ∀ a, Op (ι a → Bool)) : Prop :=
  ∃ W : ∀ a, Op (ι a ⊕ κ a → Bool), Buildable e W ∧ ∀ a, Implements (W a) (U a)

/-- The qubits and the ancillas can be moved into larger registers. -/
theorem BuildableWith.relabel {ι' κ' : α → Type} [∀ a, Coded (ι' a)] [∀ a, Fintype (ι' a)] [∀ a, DecidableEq (ι' a)]
    [∀ a, Coded (κ' a)] [∀ a, Fintype (κ' a)] [∀ a, DecidableEq (κ' a)] (h : BuildableWith e κ U)
    (w : ∀ a, ι a ↪ ι' a) (u : ∀ a, κ a ↪ κ' a) (hw : PTime (ext e ι) fun x => w x.1 x.2)
    (hu : PTime (ext e κ) fun x => u x.1 x.2) : BuildableWith e κ' fun a => onWires (w a) (U a) := by
  obtain ⟨W, hW, implements⟩ := h
  have both (f : ∀ a, ι a → ι' a) (g : ∀ a, κ a → κ' a) (hf : PTime (ext e ι) fun x => f x.1 x.2)
      (hg : PTime (ext e κ) fun x => g x.1 x.2) : PTime (ext e fun a => ι a ⊕ κ a) fun x => Sum.map (f x.1) (g x.1) x.2 := by
    polytime
  exact ⟨_, hW.onWires (fun a => (w a).sumMap (u a)) (both (fun a => w a) (fun a => u a) hw hu),
    fun a => (implements a).relabel (w a) (u a)⟩

theorem BuildableWith.mono {m n : α → ℕ} (h : BuildableWith e (fun a => Fin (m a)) U) (le : ∀ a, m a ≤ n a) :
    BuildableWith e (fun a => Fin (n a)) U := by
  simpa only [onWires_refl] using h.relabel (fun a => .refl (ι a)) (fun a => Fin.castLEEmb (le a)) .var
    (PTime.var (ι := fun a => Fin (m a)))

/-- A quantum computer can apply the operator `U a` in polynomial time, given the classical data `e a`. -/
def Applicable (e : α → Tree) (U : ∀ a, Op (ι a → Bool)) : Prop :=
  ∃ m : α → ℕ, PTime e m ∧ BuildableWith e (fun a => Fin (m a)) U

theorem BuildableWith.applicable (h : BuildableWith e κ U) (hκ : Listed e κ) : Applicable e U := by
  obtain ⟨number, fast, -⟩ := hκ.exists_equivFin
  refine ⟨_, .fintypeCard hκ, ?_⟩
  simpa only [onWires_refl] using h.relabel (fun a => .refl (ι a)) (fun a => (number a).toEmbedding) .var fast.unlam

theorem Buildable.applicable (h : Buildable e U) : Applicable e U :=
  ⟨fun _ => 0, .const 0, _, h.onWires (fun _ => .inl) (.inl .var), fun _ => implements_onWires_inl _⟩

namespace Applicable

theorem congr (h : Applicable e U) (eq : ∀ a, V a = U a) : Applicable e V := (funext eq : V = U) ▸ h

protected theorem onWires (h : Applicable e U) (w : ∀ a, ι a ↪ κ a) (hw : PTime (ext e ι) fun x => w x.1 x.2) :
    Applicable e fun a => onWires (w a) (U a) :=
  let ⟨m, hm, h⟩ := h
  ⟨m, hm, h.relabel w (fun _ => .refl _) hw .var⟩

protected theorem mul (hU : Applicable e U) (hV : Applicable e V) : Applicable e fun a => U a * V a := by
  obtain ⟨m, hm, hU⟩ := hU
  obtain ⟨n, hn, hV⟩ := hV
  obtain ⟨W, hW, first⟩ := hU.mono fun a => Nat.le_add_right (m a) (n a)
  obtain ⟨W', hW', second⟩ := hV.mono fun a => Nat.le_add_left (n a) (m a)
  exact ⟨fun a => m a + n a, by ptime, _, hW.mul hW', fun a => (first a).mul (second a)⟩

protected theorem prod {l : ∀ a, List (β a)} {U : ∀ a, β a → Op (ι a → Bool)} (short : Bounded e β) (hl : PTime e l)
    (h : Applicable (ext e β) fun x => U x.1 x.2) : Applicable e fun a => ((l a).map (U a)).prod := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨N, hN, le⟩ := exists_common_bound hm short
  obtain ⟨W, hW, implements⟩ := h.mono le
  refine ⟨N, hN, _, Buildable.prod (U := fun a b => W ⟨a, b⟩) hl hW, fun a => ?_⟩
  dsimp only
  induction l a with
  | nil => exact implements_one
  | cons b l ih => simpa only [List.map_cons, List.prod_cons] using (implements ⟨a, b⟩).mul ih

end Applicable
end EquivalenceEncryption.Circuits
