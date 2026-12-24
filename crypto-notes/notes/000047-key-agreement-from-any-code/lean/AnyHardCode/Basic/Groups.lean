import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Tactic

/-! # Groups and actions in polynomial time -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {α : Type} {α' : Type} {e : α → Tree} {e' : α' → Tree}

theorem _root_.Complexity.PRing.const (R : Type) [Coded R] [Finite R] [CommRing R] : PRing e fun _ => R :=
  ⟨.const R, .const R, .const R⟩

/-- The elements of the groups have short codes, and the operations take polynomial time. -/
structure PGroup (e : α → Tree) (G : α → Type) [∀ a, Coded (G a)] [∀ a, Group (G a)] : Prop where
  bounded : Bounded e G
  one : PTime e fun a => (1 : G a)
  mul : PTime (ext e fun a => G a × G a) fun p => p.2.1 * p.2.2
  inv : PTime (ext e G) fun p => p.2⁻¹

/-- The actions take polynomial time. -/
structure PAction (e : α → Tree) (G X : α → Type) [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, SMul (G a) (X a)] :
    Prop where
  smul : PTime (ext e fun a => G a × X a) fun p => p.2.1 • p.2.2

variable {G G' X : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (G' a)] [∀ a, Coded (X a)] {g h : ∀ a, G a}

section
variable [∀ a, SMul (G a) (X a)]

theorem PAction.pull (hX : PAction e G X) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PAction e' (fun a => G (φ a)) fun a => X (φ a) :=
  ⟨hX.smul.pull (fun p : Σ a, G (φ a) × X (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => G a × X a)⟩

@[polytime] theorem PAction.ptime_smul {x : ∀ a, X a} (hX : PAction e G X) (hg : PTime e g) (hx : PTime e x) :
    PTime e fun a => g a • x a :=
  hX.smul.pull (fun a => ⟨a, g a, x a⟩) (hg.pair hx).ptree_ext

end

variable [∀ a, Group (G a)] [∀ a, Group (G' a)]

theorem PGroup.pull (hG : PGroup e G) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PGroup e' fun a => G (φ a) :=
  ⟨hG.bounded.pull φ hφ, hG.one.pull φ hφ,
    hG.mul.pull (fun p : Σ a, G (φ a) × G (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => G a × G a),
    hG.inv.pull (fun p : Σ a, G (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map G)⟩

@[polytime] theorem PGroup.ptime_one (hG : PGroup e G) : PTime e fun a => (1 : G a) := hG.one

@[polytime] theorem PGroup.ptime_mul (hG : PGroup e G) (hg : PTime e g) (hh : PTime e h) : PTime e fun a => g a * h a :=
  hG.mul.pull (fun a => ⟨a, g a, h a⟩) (hg.pair hh).ptree_ext

@[polytime] theorem PGroup.ptime_inv (hG : PGroup e G) (hg : PTime e g) : PTime e fun a => (g a)⁻¹ :=
  hG.inv.pull (fun a => ⟨a, g a⟩) hg.ptree_ext

@[ptime] theorem PGroup.prod (hG : PGroup e G) (hG' : PGroup e G') : PGroup e fun a => G a × G' a := by
  have := hG.bounded
  have := hG'.bounded
  refine ⟨by polytime, hG.one.pair hG'.one, ?_, ?_⟩
  · show PTime _ fun p : Σ a, (G a × G' a) × G a × G' a => (p.2.1.1 * p.2.2.1, p.2.1.2 * p.2.2.2)
    polytime
  · show PTime _ fun p : Σ a, G a × G' a => (p.2.1⁻¹, p.2.2⁻¹)
    polytime

@[ptime] theorem PGroup.perm {V : α → Type} [∀ a, Finite (V a)] [∀ a, Coded (V a)] (hV : Listed e V) :
    PGroup e fun a => Equiv.Perm (V a) := by
  constructor <;> polytime

end AnyHardCode
