import KeysThatCompose.Definitions.Groups
import Shared.Complexity.PolyTime
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Basic
import Shared.Cryptography.PublicKey.ProtocolOperations

/-!
# Groups and actions in polynomial time

Running times are proved in the calculus of the shared library: `PTime e f` says that `f a` is computed in polynomial
time from the code `e a` of the parameters, and `PApprox e μ` that `μ a` is sampled to any precision. This file teaches
the tactic `ptime` about groups, actions and ciphers.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {G X ι : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (X a)]
  [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, Group (G a)] {n : α → ℕ}

/-! ## Groups -/

/-- The elements of the groups are short, and are multiplied and inverted in polynomial time. -/
structure PGroup (e : α → Tree) (G : α → Type) [∀ a, Coded (G a)] [∀ a, Group (G a)] : Prop where
  bounded : Bounded e G
  one : PTime e fun a => (1 : G a)
  mul : PTime (ext e fun a => G a × G a) fun p => p.2.1 * p.2.2
  inv : PTime (ext e G) fun p => p.2⁻¹

namespace PGroup
variable {g h : ∀ a, G a}

theorem pull (hG : PGroup e G) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PGroup e' fun a => G (φ a) :=
  ⟨hG.bounded.pull φ hφ, hG.one.pull φ hφ, hG.mul.pull _ (hφ.ext_map fun a => G a × G a), hG.inv.pull _ (hφ.ext_map G)⟩

@[ptime] theorem ptime_one (hG : PGroup e G) : PTime e fun a => (1 : G a) := hG.one

@[ptime] theorem ptime_mul (hG : PGroup e G) (hg : PTime e g) (hh : PTime e h) : PTime e fun a => g a * h a :=
  hG.mul.pull (fun a => ⟨a, g a, h a⟩) (hg.pair hh).ptree_ext

@[ptime] theorem ptime_inv (hG : PGroup e G) (hg : PTime e g) : PTime e fun a => (g a)⁻¹ :=
  hG.inv.pull (fun a => ⟨a, g a⟩) hg.ptree_ext

@[ptime] theorem perm (hι : Listed e ι) : PGroup e fun a => ι a ≃ ι a :=
  ⟨.equiv hι hι.bounded, .permOne hι, .permMul PTime.var.fst PTime.var.snd, .permInv .var⟩

@[ptime] theorem pi (hι : Listed e ι) (hG : PGroup e G) : PGroup e fun a => ι a → G a := by
  have := hG.bounded
  exact ⟨by ptime, show PTime e fun a (_ : ι a) => (1 : G a) by ptime,
    show PTime (ext e fun a => (ι a → G a) × (ι a → G a)) fun p i => p.2.1 i * p.2.2 i by ptime,
    show PTime (ext e fun a => ι a → G a) fun p i => (p.2 i)⁻¹ by ptime⟩

theorem subgroup (hG : PGroup e G) (H : ∀ a, Subgroup (G a)) : PGroup e fun a => H a :=
  ⟨hG.bounded.subtype, hG.one,
    show PTime (ext e fun a => H a × H a) fun p => p.2.1.1 * p.2.2.1 by ptime,
    show PTime (ext e fun a => H a) fun p => p.2.1⁻¹ by ptime⟩

end PGroup

/-! ## Actions -/

/-- The points are short, and the groups act on them in polynomial time. -/
structure PAction (e : α → Tree) (G X : α → Type) [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Group (G a)]
    [∀ a, MulAction (G a) (X a)] : Prop where
  bounded : Bounded e X
  smul : PTime (ext e fun a => G a × X a) fun p => p.2.1 • p.2.2

namespace PAction
variable [∀ a, MulAction (G a) (X a)]

theorem pull (h : PAction e G X) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PAction e' (fun a => G (φ a)) fun a => X (φ a) :=
  ⟨h.bounded.pull φ hφ, h.smul.pull _ (hφ.ext_map fun a => G a × X a)⟩

@[ptime] theorem ptime_smul {g : ∀ a, G a} {x : ∀ a, X a} (h : PAction e G X) (hg : PTime e g) (hx : PTime e x) :
    PTime e fun a => g a • x a :=
  h.smul.pull (fun a => ⟨a, g a, x a⟩) (hg.pair hx).ptree_ext

/-- One key for all the points of a tuple. -/
@[ptime] theorem diagonal (hι : Listed e ι) (h : PAction e G X) : PAction e G fun a => ι a → X a := by
  have := h.bounded
  exact ⟨by ptime, show PTime (ext e fun a => G a × (ι a → X a)) fun p i => p.2.1 • p.2.2 i by ptime⟩

/-- One key for each point of a tuple. -/
@[ptime] theorem pi (hι : Listed e ι) (h : PAction e G X) : PAction e (fun a => ι a → G a) fun a => ι a → X a := by
  have := h.bounded
  exact ⟨by ptime, show PTime (ext e fun a => (ι a → G a) × (ι a → X a)) fun p i => p.2.1 i • p.2.2 i by ptime⟩

end PAction

/-! ## Blocks and keys as inputs and outputs of circuits -/

section
variable {Y : α → Type} [∀ a, Coded (Y a)] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))]

instance {Y : Type} [Bits Y] [Coded (Idx Y)] {p : Y → Prop} : Coded (Idx (Subtype p)) := inferInstanceAs (Coded (Idx Y))

instance {ι Y : Type} [Finite ι] [Coded ι] [Bits Y] [Coded (Idx Y)] : Coded (Idx (ι ≃ Y)) :=
  inferInstanceAs (Coded (Idx (ι → Y)))

@[ptime] theorem pspace_subtype {p : ∀ a, Y a → Prop} (h : PSpace e Y) : PSpace e fun a => Subtype (p a) :=
  ⟨h.idx, PTree.pull h.read (fun q : Σ a, Subtype (p a) × Idx (Y a) => ⟨q.1, q.2.1.1, q.2.2⟩) .self,
    PTree.pull h.write (fun q : Σ a, Subtype (p a) => ⟨q.1, q.2.1⟩) .self⟩

@[ptime] theorem pspace_equiv (hι : Listed e ι) (h : PSpace e Y) : PSpace e fun a => ι a ≃ Y a :=
  have table := PSpace.arrow hι h
  ⟨table.idx, PTree.pull table.read (fun q : Σ a, (ι a ≃ Y a) × Idx (ι a → Y a) => ⟨q.1, q.2.1, q.2.2⟩) .self,
    PTree.pull table.write (fun q : Σ a, ι a ≃ Y a => ⟨q.1, q.2⟩) .self⟩

end

/-! ## The hypotheses of the statements -/

theorem drawable_iff [Coded α] {μ : ∀ a, Law (X a)} : Drawable μ ↔ PApprox enc μ :=
  ⟨fun ⟨ρ, ppt, close⟩ => ⟨fun p => ρ p.1 p.2, ppt_iff.1 ppt, fun p => close p.1 p.2⟩,
    fun ⟨ρ, ppt, close⟩ => ⟨fun a k => ρ ⟨a, k⟩, ppt_iff.2 ppt, fun a k => close ⟨a, k⟩⟩⟩

theorem Drawable.papprox [Coded α] {μ : ∀ a, Law (X a)} (h : Drawable μ) : PApprox enc μ := drawable_iff.1 h

theorem drawable_of_samplable [Coded α] {μ : ∀ a, Law (X a)} (h : Samplable μ) : Drawable μ :=
  drawable_iff.2 (samplable_iff.1 h).approx

theorem drawable_keys : Drawable fun n => unif (Key n) := drawable_iff.2 (by ptime)

/-- The parties find the identity as `g * g⁻¹`, for any `g` that they can draw. -/
theorem EfficientGroups.pgroup {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Coded (G n)] {μ : ∀ n, Law (G n)}
    (h : EfficientGroups G) (draw : PApprox enc μ) : PGroup enc G := by
  obtain ⟨_, sample, -⟩ := draw
  obtain ⟨g, hg, -⟩ := sample.exists_ptime
  have mul := efficient_iff.1 h.mul
  have inv := efficient_iff.1 h.inv
  have any : PTime enc fun n => g ⟨n, 0⟩ := hg.pull (fun n => ⟨n, 0⟩) (PTime.const 0).ptree_ext
  have inverse : PTime enc fun n => (g ⟨n, 0⟩)⁻¹ := inv.pull (fun n => ⟨n, g ⟨n, 0⟩⟩) any.ptree_ext
  have one := mul.pull (fun n => ⟨n, g ⟨n, 0⟩, (g ⟨n, 0⟩)⁻¹⟩) (any.pair inverse).ptree_ext
  exact ⟨Protocol.short_iff_bounded.1 h.short, one.congr fun n => (mul_inv_cancel _).symm, mul, inv⟩

namespace Cipher.IsEfficient
variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Coded (G n)] {C : ∀ n, Cipher (G n)}

theorem pspace (h : IsEfficient C) (hn : PTime e n) : PSpace e fun a => (C (n a)).Block :=
  pspace_subtype (.cube (h.length.ptime.pull n hn))

theorem paction (h : IsEfficient C) (hn : PTime e n) : PAction e (fun a => G (n a)) fun a => (C (n a)).Block :=
  have length := h.length.ptime
  PAction.pull (e := enc) (X := fun n => (C n).Block) ⟨by ptime, efficient_iff.1 h.encrypt⟩ n hn

end Cipher.IsEfficient
end KeysThatCompose
