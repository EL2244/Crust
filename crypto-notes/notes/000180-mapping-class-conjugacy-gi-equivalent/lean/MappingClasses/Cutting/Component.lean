import MappingClasses.Compute.Triangulations

/-!
# Gluing the triangles in another way

When the sides of the triangles of a surface are paired anew, they form one or more connected surfaces. We number the
edges of the one that contains a given edge, beginning with that edge.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity Equiv Triangulation

variable (T : Triangulation) (r : Fin T.size → Fin T.size) (root : Fin T.size)

/-- The two edges lie in the same component, if each edge `e` is glued to `r e`. -/
def Joined : Fin T.size → Fin T.size → Prop := Relation.ReflTransGen fun a b => b = r a ∨ b = T.next a

/-- The map `r` divides the edges into pairs. -/
def IsPairing : Prop := ∀ e, r (r e) = e ∧ r e ≠ e

open Classical in
/-- The edges of the component of `root`. -/
def members : List (Fin T.size) := root :: (List.finRange T.size).filter fun e => e ≠ root ∧ Joined T r root e

variable {T r root} {e e' : Fin T.size}

theorem Joined.symm (pairing : IsPairing T r) (h : Joined T r e e') : Joined T r e' e := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain rfl | rfl := step
    exacts [.head (.inl (pairing _).1.symm) ih, .head (.inr rfl) (.head (.inr (T.next_next_next _).symm) ih)]

theorem mem_members : e ∈ members T r root ↔ Joined T r root e := by
  by_cases h : e = root <;> simp [members, h, show Joined T r root root from .refl]

theorem get_members_injective : Function.Injective (members T r root).get :=
  List.nodup_iff_injective_get.1 (List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).filter _⟩)

variable (root) in
/-- A move from edge to edge, in the numbering of the component. -/
def renumber (move : Fin T.size → Fin T.size) (step : ∀ e, move e = r e ∨ move e = T.next e)
    (i : Fin (members T r root).length) : Fin (members T r root).length :=
  ⟨(members T r root).idxOf (move ((members T r root).get i)),
    List.idxOf_lt_length_of_mem (mem_members.2 (.tail (mem_members.1 (List.get_mem ..)) (step _)))⟩

theorem get_renumber {move} (step) (i : Fin (members T r root).length) :
    (members T r root).get (renumber root move step i) = move ((members T r root).get i) := List.getElem_idxOf _

variable (root) in
/-- The component of `root`. -/
def IsPairing.component (h : IsPairing T r) : Triangulation :=
  let rev := renumber root r fun _ => .inl rfl
  let next := renumber (r := r) root T.next fun _ => .inr rfl
  have two (i) : rev (rev i) = i := get_members_injective (by simp only [rev, get_renumber, (h _).1])
  have three (i) : next (next (next i)) = i :=
    get_members_injective (by simp only [next, get_renumber, T.next_next_next])
  { size := (members T r root).length
    rev := ⟨rev, rev, two, two⟩
    next := ⟨next, fun i => next (next i), three, three⟩
    size_pos := Nat.succ_pos _
    rev_rev := two
    rev_ne i eq := (h _).2 ((get_renumber (fun _ => .inl rfl) i).symm.trans (congrArg _ eq))
    next_next_next := three
    next_ne i eq := T.next_ne _ ((get_renumber (fun _ => .inr rfl) i).symm.trans (congrArg _ eq))
    connected i j := by
      have path : Joined T r ((members T r root).get i) ((members T r root).get j) :=
        .trans ((mem_members.1 (List.get_mem ..)).symm h) (mem_members.1 (List.get_mem ..))
      generalize he : (members T r root).get i = e at path
      induction path using Relation.ReflTransGen.head_induction_on generalizing i with
      | refl => exact get_members_injective he ▸ .refl
      | head step _ ih =>
        subst he
        obtain rfl | rfl := step
        exacts [.head (.inl rfl) (ih (rev i) (get_renumber _ i)), .head (.inr rfl) (ih (next i) (get_renumber _ i))] }

variable (T r root) in
open Classical in
/-- The component of `root`, if `r` is a pairing. -/
@[irreducible] def component : Triangulation := if h : IsPairing T r then h.component root else T

/-- The edges of the component are edges of the surface, with the same triangles and the new pairing. -/
theorem IsPairing.exists_names (h : IsPairing T r) {Y : Triangulation} (hY : Y = Cutting.component T r root) :
    ∃ name : Fin Y.size → Fin T.size, Function.Injective name ∧ name ⟨0, Y.size_pos⟩ = root ∧
      (∀ i, name (Y.rev i) = r (name i)) ∧ ∀ i, name (Y.next i) = T.next (name i) := by
  rw [Cutting.component, dite_eq_left h] at hY
  subst hY
  exact ⟨(members T r root).get, get_members_injective, rfl, get_renumber fun _ => .inl rfl,
    get_renumber fun _ => .inr rfl⟩

@[ptime] theorem ptime_component {A : Type} {e : A → Tree} {T : A → Triangulation}
    {r : ∀ a, Fin (T a).size → Fin (T a).size} {root : ∀ a, Fin (T a).size} (hT : PTime e T) (hr : PTime e r)
    (hroot : PTime e root) : PTime e fun a => component (T a) (r a) (root a) := by
  have : PTime e fun a => members (T a) (r a) (root a) := by polytime
  unfold component
  polytime <;> exact .equiv (by simp only [coe_fn_mk]; polytime)

end MappingClasses.Cutting
