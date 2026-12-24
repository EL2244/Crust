import AESIndependence.Rounds.Mixes

/-!
# Blocks of a state

The paper calls a set of coordinates a block. Here a block of `V` with values in `X` is given without coordinates: one
can read its value from a state, and add a value to it.
-/

noncomputable section
namespace AESIndependence
open Equiv

variable {V W X Y ι : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y]

/-- A block of `V` whose values lie in `X`. -/
structure Block (V X : Type) [AddCommGroup V] [AddCommGroup X] where
  /-- The state that has the given value in the block, and is zero elsewhere. -/
  incl : X →+ V
  /-- The value that a state has in the block. -/
  proj : V →+ X
  proj_incl : ∀ a, proj (incl a) = a

namespace Block

attribute [simp] proj_incl

theorem incl_injective (x : Block V X) : Function.Injective x.incl := Function.LeftInverse.injective x.proj_incl

@[simp] theorem incl_eq_zero (x : Block V X) {a : X} : x.incl a = 0 ↔ a = 0 :=
  map_eq_zero_iff _ x.incl_injective

/-- The map that keeps the block and sets the rest of the state to zero. -/
def part (x : Block V X) : V →+ V := x.incl.comp x.proj

@[simp] theorem part_apply (x : Block V X) (v : V) : x.part v = x.incl (x.proj v) := rfl

/-- Changing one of the two blocks does not change the other. -/
structure Disjoint (x : Block V X) (y : Block V Y) : Prop where
  left : ∀ b, x.proj (y.incl b) = 0
  right : ∀ a, y.proj (x.incl a) = 0

theorem Disjoint.symm {x : Block V X} {y : Block V Y} (h : x.Disjoint y) : y.Disjoint x := ⟨h.right, h.left⟩

/-- The two blocks are disjoint and make up the whole state. -/
structure IsCompl (x : Block V X) (y : Block V Y) : Prop extends x.Disjoint y where
  sum : ∀ v, x.incl (x.proj v) + y.incl (y.proj v) = v

theorem IsCompl.symm {x : Block V X} {y : Block V Y} (h : x.IsCompl y) : y.IsCompl x :=
  ⟨h.toDisjoint.symm, fun v => (add_comm _ _).trans (h.sum v)⟩

/-! ## Examples -/

variable (W) in
/-- Word `i` of a state. -/
def word [DecidableEq ι] (i : ι) : Block (ι → W) W where
  incl := AddMonoidHom.single (fun _ => W) i
  proj := Pi.evalAddMonoidHom (fun _ => W) i
  proj_incl a := Pi.single_eq_same (M := fun _ => W) i a

@[simp] theorem word_incl [DecidableEq ι] (i : ι) (a : W) : (word W i).incl a = Pi.single i a := rfl

@[simp] theorem word_proj [DecidableEq ι] (i : ι) (v : ι → W) : (word W i).proj v = v i := rfl

theorem word_disjoint [DecidableEq ι] {i j : ι} (h : i ≠ j) : (word W i).Disjoint (word W j) :=
  ⟨by simp [h], by simp [h.symm]⟩

/-- The whole state, read through an isomorphism. -/
def ofEquiv (e : V ≃+ X) : Block V X := ⟨e.symm.toAddMonoidHom, e.toAddMonoidHom, e.apply_symm_apply⟩

@[simp] theorem ofEquiv_incl (e : V ≃+ X) (a : X) : (ofEquiv e).incl a = e.symm a := rfl

@[simp] theorem ofEquiv_proj (e : V ≃+ X) (v : V) : (ofEquiv e).proj v = e v := rfl

/-- The first component of a pair. -/
def fst : Block (X × Y) X := ⟨AddMonoidHom.inl X Y, AddMonoidHom.fst X Y, fun _ => rfl⟩

/-- The second component of a pair. -/
def snd : Block (X × Y) Y := ⟨AddMonoidHom.inr X Y, AddMonoidHom.snd X Y, fun _ => rfl⟩

@[simp] theorem fst_incl (a : X) : (fst : Block (X × Y) X).incl a = (a, 0) := rfl

@[simp] theorem fst_proj (v : X × Y) : fst.proj v = v.1 := rfl

@[simp] theorem snd_incl (b : Y) : (snd : Block (X × Y) Y).incl b = (0, b) := rfl

@[simp] theorem snd_proj (v : X × Y) : snd.proj v = v.2 := rfl

/-- A block inside a block. -/
def comp (w : Block V W) (x : Block W X) : Block V X := ⟨w.incl.comp x.incl, x.proj.comp w.proj, by simp⟩

@[simp] theorem comp_incl (w : Block V W) (x : Block W X) (a : X) : (w.comp x).incl a = w.incl (x.incl a) := rfl

@[simp] theorem comp_proj (w : Block V W) (x : Block W X) (v : V) : (w.comp x).proj v = x.proj (w.proj v) := rfl

theorem Disjoint.comp {y : Block V Y} {w : Block V W} (h : y.Disjoint w) (x : Block W X) : y.Disjoint (w.comp x) :=
  ⟨fun _ => h.left _, by simp [h.right]⟩

/-! ## Complements -/

/-- The rest of the state. -/
def compl (x : Block V X) : Block V x.proj.ker where
  incl := x.proj.ker.subtype
  proj := .mk' (fun v => ⟨v - x.part v, by simp⟩) fun u v => Subtype.ext (by simp [add_sub_add_comm])
  proj_incl v := Subtype.ext (by simp [show x.proj v = 0 from v.2])

theorem isCompl_compl (x : Block V X) : x.IsCompl x.compl :=
  ⟨⟨fun v => v.2, fun a => Subtype.ext (by simp [compl])⟩, fun v => add_sub_cancel _ v⟩

theorem IsCompl.congr {x : Block V X} {y : Block V Y} (h : x.IsCompl y) (e : Y ≃+ W) : x.IsCompl (y.comp (ofEquiv e)) :=
  ⟨h.toDisjoint.comp _, by simp [h.sum]⟩

theorem IsCompl.card_eq [Fintype V] [Fintype X] [Fintype Y] {x : Block V X} {y : Block V Y} (h : x.IsCompl y) :
    Fintype.card V = Fintype.card X * Fintype.card Y :=
  Fintype.card_prod X Y ▸ Fintype.card_congr
    ⟨fun v => (x.proj v, y.proj v), fun p => x.incl p.1 + y.incl p.2, h.sum, fun p => by simp [h.left, h.right]⟩

/-! ## Permuting the values of a block -/

/-- A permutation of the values of a block, as a permutation of the states. -/
def act (x : Block V X) : Perm X →* Perm V where
  toFun g :=
    { toFun v := v + x.incl (g (x.proj v) - x.proj v)
      invFun v := v + x.incl (g.symm (x.proj v) - x.proj v)
      left_inv v := by simp [add_assoc]
      right_inv v := by simp [add_assoc] }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [add_assoc]

theorem act_apply (x : Block V X) (g : Perm X) (v : V) : x.act g v = v + x.incl (g (x.proj v) - x.proj v) := rfl

@[simp] theorem proj_act (x : Block V X) (g : Perm X) (v : V) : x.proj (x.act g v) = g (x.proj v) := by
  simp [act_apply]

theorem word_act [DecidableEq ι] (i : ι) : (word W i).act = onPart i := by
  ext g v j
  by_cases h : j = i <;> simp [act_apply, onPart_apply, h]

theorem comp_act (w : Block V W) (x : Block W X) (g : Perm X) : (w.comp x).act g = w.act (x.act g) := by
  ext; simp [act_apply]

end Block
end AESIndependence
