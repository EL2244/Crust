import AnyHardCode.Calculus.Counting.Thresholds
import AnyHardCode.Exponential.Cycle.PartialMaps

/-! # The setting of the derivation of a 3-cycle

A group of masks acts on objects, on a set `W` of *names* and on a set `P` of other *points*. Thirteen of the names are
*anchors*, and each of the others is an *option* in some *cell*. There are fewer than `h²` points, where `h` is a power of 2.

In the end the objects will be codes, the names will be columns that the parties have guessed, and the points will lie in
the other columns. The parties hope that all the anchors look interchangeable, and with them some option of each cell. So a
cell is one of the lists of Section 4.2. But nothing in this folder depends on what the objects are. -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- The anchors. -/
inductive Anchor : Type
  /-- Two that are swapped to make a permutation even. -/
  | parity (β : Bool)
  /-- The one that might be lost. -/
  | pivot
  /-- Two to which other names are moved for comparison. -/
  | test (β : Bool)
  /-- Two pairs, with which a name can form a 3-cycle. -/
  | z (β γ : Bool)
  /-- Two more such pairs. -/
  | u (β γ : Bool)
deriving DecidableEq, Fintype

/-- The anchors in order. -/
def Anchor.list : List Anchor :=
  [.parity true, .parity false, .pivot, .test true, .test false, .z true true, .z true false, .z false true, .z false false,
    .u true true, .u true false, .u false true, .u false false]

theorem Anchor.mem_list : ∀ a : Anchor, a ∈ list := by decide

instance : Coded Anchor := .ofFinite Anchor

/-- The cells come in `2 h` batches. A batch has `2 log h` rows, each with `2 log h` pairs of cells and one cell more, and it has
four cells besides. -/
abbrev Cell (h logH : ℕ) : Type := (Bool × Fin h) × (Fin (2 * logH) × Option (Fin (2 * logH) × Bool) ⊕ Bool × Bool)

/- Instance search would give up on so deep a type. -/
instance {h logH : ℕ} : DecidableEq (Cell h logH) := instDecidableEqProd
instance {h logH : ℕ} : Fintype (Cell h logH) := inferInstance

/-- The data of the derivation. The constant `c` is the exponent of the logarithms in its three bounds. -/
structure Setting (c : ℕ) : Type 1 where
  (G X W P : Type)
  [group : Group G] [finiteG : Finite G] [codedG : Coded G]
  [onObjects : MulAction G X] [finiteX : Finite X] [codedX : Coded X]
  [onNames : MulAction G W] [fintypeW : Fintype W] [codedW : Coded W] [decEqW : DecidableEq W]
  [onPoints : MulAction G P] [fintypeP : Fintype P] [codedP : Coded P] [decEqP : DecidableEq P]
  /-- The public object. -/
  x : X
  move : W ⊕ P → W ⊕ P → G
  mover : IsMover move
  (h logH : ℕ)
  h_eq : h = 2 ^ logH
  some_points : 0 < Fintype.card P
  few_points : Fintype.card P < h * h
  role : W → Anchor ⊕ Cell h logH
  anchor : Anchor → W
  role_anchor : ∀ a, role (anchor a) = .inl a
  /-- The points are the holes of all the thresholds. -/
  holes : Holes F2 P
  small_field : holes.E.dim ≤ (logH + 2) ^ c
  small_cells : ∀ C, Fintype.card {w // role w = .inr C} ≤ (logH + 2) ^ c
  small_objects : width X ≤ (logH + 2) ^ c * 2 ^ (4 * logH)

namespace Setting
attribute [instance] group finiteG codedG onObjects finiteX codedX onNames fintypeW codedW decEqW onPoints fintypeP codedP decEqP
attribute [simp] role_anchor

section
variable {α : Type} {α' : Type} {e : α → Tree} {e' : α' → Tree} {c : α → ℕ} {S : ∀ a, Setting (c a)}

/-- All the data are computed in polynomial time. -/
structure Efficient (e : α → Tree) (S : ∀ a, Setting (c a)) : Prop where
  group : PGroup e fun a => (S a).G
  uniform : PUniform e fun a => (S a).G
  objects : Bounded e fun a => (S a).X
  names : Listed e fun a => (S a).W
  points : Listed e fun a => (S a).P
  onObjects : PAction e (fun a => (S a).G) fun a => (S a).X
  onNames : PAction e (fun a => (S a).G) fun a => (S a).W
  onPoints : PAction e (fun a => (S a).G) fun a => (S a).P
  x : PTime e fun a => (S a).x
  move : PTime e fun a => (S a).move
  h : PTime e fun a => (S a).h
  logH : PTime e fun a => (S a).logH
  role : PTime e fun a => (S a).role
  anchor : PTime e fun a => (S a).anchor
  holes : Holes.Efficient e fun a => (S a).holes

attribute [ptime] Efficient.group Efficient.uniform Efficient.objects Efficient.names Efficient.points Efficient.onObjects
  Efficient.onNames Efficient.onPoints Efficient.x Efficient.move Efficient.h Efficient.logH Efficient.role Efficient.anchor
  Efficient.holes

theorem Efficient.pull (h : Efficient e S) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Efficient e' fun a => S (φ a) :=
  ⟨h.1.pull φ hφ, h.2.pull φ hφ, h.3.pull φ hφ, h.4.pull φ hφ, h.5.pull φ hφ, h.6.pull φ hφ, h.7.pull φ hφ, h.8.pull φ hφ,
    h.9.pull φ hφ, h.10.pull φ hφ, h.11.pull φ hφ, h.12.pull φ hφ, h.13.pull φ hφ, h.14.pull φ hφ, h.15.pull φ hφ⟩

@[ptime] theorem Efficient.masks (h : Efficient e S) : Bounded e fun a => (S a).G := h.group.bounded

@[ptime] theorem Efficient.onBoth (h : Efficient e S) : PAction e (fun a => (S a).G) fun a => (S a).W ⊕ (S a).P :=
  ⟨show PTime _ fun p : Σ a, (S a).G × ((S a).W ⊕ (S a).P) =>
    (p.2.2.elim (fun w => .inl (p.2.1 • w)) fun s => .inr (p.2.1 • s) : (S p.1).W ⊕ (S p.1).P) by polytime⟩

@[ptime] theorem ptime_test {β : α → Bool} (h : PTime e β) : PTime e fun a => Anchor.test (β a) :=
  (PTime.of_finite Anchor.test).subst (f := fun _ => Anchor.test) h

end

variable {c : ℕ} {S : Setting c}

/-- The options of a cell. -/
abbrev Opt (S : Setting c) (C : Cell S.h S.logH) : Type := {w // S.role w = .inr C}

variable {C C' : Cell S.h S.logH}

@[simp] theorem role_option (o : S.Opt C) : S.role o.1 = .inr C := o.2

theorem ne_of_role {v w : S.W} (h : S.role v ≠ S.role w) : v ≠ w := fun same => h (congrArg _ same)

@[simp] theorem anchor_inj {a b : Anchor} : S.anchor a = S.anchor b ↔ a = b :=
  ⟨fun h => by simpa using congrArg S.role h, congrArg _⟩

@[simp] theorem anchor_ne_option (a : Anchor) (o : S.Opt C) : S.anchor a ≠ o.1 := ne_of_role (by simp)

@[simp] theorem option_ne_anchor (a : Anchor) (o : S.Opt C) : o.1 ≠ S.anchor a := ne_of_role (by simp)

@[simp] theorem option_ne_option (o : S.Opt C) (o' : S.Opt C') (h : C ≠ C') : o.1 ≠ o'.1 := ne_of_role (by simpa using h)

theorem h_pos (S : Setting c) : 0 < S.h := S.h_eq ▸ Nat.two_pow_pos _

theorem h_mul_h (S : Setting c) : S.h * S.h = 2 ^ (2 * S.logH) := by rw [two_mul, pow_add, ← S.h_eq]

end Setting

end AnyHardCode
