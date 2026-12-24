import Choiceless.Model.Objects
/-! A map of the atoms extends to all objects, so a group that acts on the atoms acts on the objects. -/
namespace Choiceless.HF
open Finset
noncomputable section

variable {A B C : Type} {x y : HF A}

open Classical in
/-- The extension of `f` to objects. It is determined by `map_atom` and `map_set`. -/
def map (f : A → B) (x : HF A) : HF B :=
  if h : x.IsAtom then atom (f h.choose) else set (x.elems.attach.image fun y => map f y.1)
termination_by x
decreasing_by exact y.2

@[simp] theorem map_atom (f : A → B) (a : A) : map f (atom a) = atom (f a) := by
  rw [map, dite_eq_left (isAtom_atom a), ← atom_inj.1 (isAtom_atom a).choose_spec]

@[simp] theorem map_set (f : A → B) (s : Finset (HF A)) : map f (set s) = set (s.image (map f)) := by
  rw [map, dite_eq_right (not_isAtom_set s), set_inj]
  ext w
  simp

@[simp] theorem elems_map (f : A → B) (x : HF A) : (map f x).elems = x.elems.image (map f) := by induction x <;> simp
@[simp] theorem isAtom_map (f : A → B) (x : HF A) : (map f x).IsAtom ↔ x.IsAtom := by induction x <;> simp

theorem map_id {f : A → A} (h : ∀ a, f a = a) (x : HF A) : map f x = x := by
  induction x with
  | atom a => rw [map_atom, h]
  | set s ih => rw [map_set, image_congr (g := id) ih, image_id]

theorem map_map (g : B → C) (f : A → B) (x : HF A) : map g (map f x) = map (fun a => g (f a)) x := by
  induction x with
  | atom a => simp
  | set s ih => rw [map_set, map_set, map_set, image_image]; exact congrArg _ (image_congr ih)

theorem map_bijective {E : Type} [EquivLike E A B] (g : E) : Function.Bijective (map g) :=
  Function.bijective_iff_has_inverse.2
    ⟨map (EquivLike.inv g), fun x => by simp [map_map, map_id], fun x => by simp [map_map, map_id]⟩

@[simp] theorem map_num (f : A → B) (n : ℕ) : map f (num n) = num n := by
  induction n with
  | zero => simp [zero_def]
  | succ n ih => rw [num, map_set, image_insert, ← elems_map, ih, num]

@[simp] protected theorem map_zero (f : A → B) : map f 0 = 0 := map_num f 0
@[simp] protected theorem map_one (f : A → B) : map f 1 = 1 := map_num f 1

@[simp] theorem map_truth (f : A → B) (P : Prop) : map f (truth P) = truth P := by by_cases h : P <;> simp [truth, h]

variable {G : Type} [Group G] [MulAction G A]

instance : MulAction G (HF A) where
  smul g := map (g • ·)
  one_smul := map_id (one_smul G)
  mul_smul g h x := by show map _ x = map _ (map _ x); simp only [map_map, mul_smul]

theorem smul_def (g : G) (x : HF A) : g • x = map (g • ·) x := rfl

@[simp] theorem smul_atom (g : G) (a : A) : g • atom a = atom (g • a) := map_atom _ a
@[simp] theorem isAtom_smul (g : G) (x : HF A) : (g • x).IsAtom ↔ x.IsAtom := isAtom_map _ x

theorem mem_elems_smul {g : G} : y ∈ (g • x).elems ↔ ∃ w ∈ x.elems, g • w = y := by simp [smul_def]

end
end Choiceless.HF
