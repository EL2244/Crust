import SpnFromLpn.Decoder.Depth

/-!
# Computing in a few layers

A layer is as much depth as it takes to count to `B`. A quantifier over at most `B` things costs one layer, so we can read
off the depth of the decoder from its description.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity Finset

variable {X Y ι κ : Type} [Finite κ] {w : X → ι → F2} {B d d' : ℕ} {φ ψ : X → Prop}

/-- The depth of a layer. -/
def layer (B : ℕ) : ℕ := 3 * (Nat.log 2 B + 1) + 1

/-- `φ` can be decided in `d` layers, that is, in depth `O(d log B)`. -/
structure Layers (w : X → ι → F2) (B d : ℕ) (φ : X → Prop) : Prop where
  depth : Depth w (layer B * d) φ

namespace Layers

theorem congr (h : Layers w B d φ) (iff : ∀ x, ψ x ↔ φ x) : Layers w B d ψ := ⟨h.depth.congr fun x => propext (iff x)⟩

theorem mono (h : Layers w B d φ) (le : d ≤ d') : Layers w B d' φ := ⟨h.depth.mono (Nat.mul_le_mul_left _ le)⟩

theorem const (p : Prop) : Layers w B d fun _ => p := ⟨.const p⟩

theorem input (i : Option ι) (P : F2 → Prop) : Layers w B d fun x => P (wire (w x) i) := ⟨.input i P⟩

theorem map (h : Layers w B d φ) (op : Prop → Prop) : Layers w B d fun x => op (φ x) := ⟨h.depth.map op⟩

theorem comp (h : Layers w B d φ) (π : Y → X) : Layers (fun y => w (π y)) B d fun y => φ (π y) := ⟨h.depth.comp π⟩

theorem binary (op : Prop → Prop → Prop) (hφ : Layers w B d φ) (hψ : Layers w B d ψ) :
    Layers w B (d + 1) fun x => op (φ x) (ψ x) := by
  classical
  have := Depth.digit (fun a => op (a = 1)) (fun x => by split_ifs <;> omega)
    (hφ.depth.map fun p => if p then 1 else 0) hψ.depth
  exact ⟨(this.mono (by rw [Nat.mul_succ, layer]; omega)).congr fun x => by by_cases h : φ x <;> simp [h]⟩

theorem count {s : X → Finset κ} (P : ℕ → Prop) (small : Nat.card κ ≤ B) (h : ∀ j, Layers w B d fun x => j ∈ s x) :
    Layers w B (d + 1) fun x => P #(s x) :=
  ⟨(Depth.card (small.trans (Nat.lt_pow_succ_log_self (b := 2) (by omega) B).le) fun j => (h j).depth).map P⟩

theorem any {φ : κ → X → Prop} (small : Nat.card κ ≤ B) (h : ∀ j, Layers w B d (φ j)) :
    Layers w B (d + 1) fun x => ∃ j, φ j x := by
  classical
  have := Fintype.ofFinite κ
  exact (count (s := fun x => univ.filter (φ · x)) (0 < ·) small fun j => (h j).congr (by simp)).congr fun x => by
    simp [card_pos, Finset.Nonempty]

theorem all {φ : κ → X → Prop} (small : Nat.card κ ≤ B) (h : ∀ j, Layers w B d (φ j)) :
    Layers w B (d + 1) fun x => ∀ j, φ j x :=
  ((any small fun j => (h j).map Not).map Not).congr (by simp)

/-- Branch on a value that can be recognized. -/
theorem select (f : X → κ) (φ : κ → X → Prop) (small : Nat.card κ ≤ B) (hf : ∀ j, Layers w B d fun x => f x = j)
    (h : ∀ j, Layers w B d (φ j)) : Layers w B (d + 2) fun x => φ (f x) x :=
  (any small fun j => binary And (hf j) (h j)).congr (by simp)

end Layers
end SpnFromLpn.Decoder
