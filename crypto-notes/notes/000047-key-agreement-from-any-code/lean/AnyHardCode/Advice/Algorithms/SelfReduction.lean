import Shared.Complexity.PermGroups

/-! # From decision to search

We want an unknown coset `D` inside a known coset `C`, and can only ask whether a smaller coset meets `D`. That is enough to
grant a wish "`v` is sent to `w`" exactly when `D` allows it. Each canonical generator of `D` is what is left after a list of such
wishes. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups

section
variable {V : Type} {C D : Set (Perm V)} {l : List (V × V)}

/-- The cosets inside `C`. -/
abbrev Subcoset (C : Set (Perm V)) : Type := {B : Set (Perm V) // IsCoset B ∧ B ⊆ C}

/-- The elements of `B` that send `p.1` to `p.2`. -/
private def obeying (B : Subcoset C) (p : V × V) : Subcoset C :=
  ⟨sending B.1 p.1 p.2, B.2.1.sending _ _, fun _ mem => B.2.2 mem.1⟩

open Classical in
/-- Keep only these, if one of them lies in `D`. -/
private def steer (D : Set (Perm V)) (B : Subcoset C) (p : V × V) : Subcoset C :=
  if ((obeying B p).1 ∩ D).Nonempty then obeying B p else B

variable {B : Subcoset C}

private theorem foldl_steer_subset : (l.foldl (steer D) B).1 ⊆ B.1 := by
  induction l generalizing B with
  | nil => rfl
  | cons p l ih => exact ih.trans (by rw [steer]; split; exacts [fun _ => And.left, subset_rfl])

private theorem foldl_steer_inter : (l.foldl (steer D) B).1 ∩ D = l.foldl grant (B.1 ∩ D) := by
  refine (List.foldl_hom (fun B : Subcoset C => B.1 ∩ D) fun B p => ?_).symm
  have same : sending (B.1 ∩ D) p.1 p.2 = (obeying B p).1 ∩ D := Set.ext fun _ => and_right_comm
  rw [grant, same, steer, apply_ite fun B : Subcoset C => B.1 ∩ D]

/-- After all wishes, nothing is left outside `D`. -/
private theorem foldl_steer_subset_of_all (all : ∀ p, p ∈ l) (meets : ((l.foldl (steer D) B).1 ∩ D).Nonempty) :
    (l.foldl (steer D) B).1 ⊆ D := by
  obtain ⟨d, left, mem⟩ := meets
  refine fun g also => Set.mem_of_eq_of_mem (Equiv.ext fun v => ?_) mem
  obtain ⟨before, after, rfl⟩ := List.append_of_mem (all (v, d v))
  rw [List.foldl_append] at left also
  have granted := foldl_steer_subset (l := after) also
  rw [steer, ite_eq_left ⟨d, ⟨foldl_steer_subset left, rfl⟩, mem⟩] at granted
  exact granted.2

end

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {C D : ∀ a, Set (Perm (V a))}

@[local ptime] private theorem ptime_obeying {B : ∀ a, Subcoset (C a)} {p : ∀ a, V a × V a} (hB : PTime e B) (hp : PTime e p) :
    PTime e fun a => obeying (B a) (p a) :=
  PTime.sending hB.subtypeVal.points .self hB.subtypeVal hp.fst hp.snd

/-- A coset `D ⊆ C` can be computed if one can decide which cosets inside `C` meet it. -/
theorem ptime_of_meets (hC : PTime e C) (outer : ∀ a, IsCoset (C a)) (inner : ∀ a, IsCoset (D a)) (subset : ∀ a, D a ⊆ C a)
    (meets : PDec (ext e fun a => Subcoset (C a)) fun p => (p.2.1 ∩ D p.1).Nonempty) : PTime e D := by
  classical
  have points := hC.points
  have bounded : Bounded e fun a => Subcoset (C a) := ((SmallIf.isCoset points).mono fun _ _ => And.left).bounded_subtype
  let left (a) (l : List (V a × V a)) : Subcoset (C a) := l.foldl (steer (D a)) ⟨C a, outer a, subset_rfl⟩
  let found (a l) := if ((left a l).1 ∩ D a).Nonempty then (left a l).1 else ∅
  have correct (a l) (all : ∀ p, p ∈ l) : found a l = l.foldl grant (D a) := by
    have same : (left a l).1 ∩ D a = l.foldl grant (D a) := by rw [foldl_steer_inter, Set.inter_eq_right.2 (subset a)]
    simp only [found, ← same]
    split_ifs with nonempty
    exacts [Set.left_eq_inter.2 (foldl_steer_subset_of_all all nonempty), (Set.not_nonempty_iff_eq_empty.1 nonempty).symm]
  let lists (a) : Finset (List (V a × V a)) :=
    insert (allOf _) ((range ((allOf (V a × V a)).length + 1) ×ˢ univ).image fun q : ℕ × V a × V a => wishes q.1 q.2)
  refine (PTime.hullUnion (s := lists) (F := found) points (by polytime) (by polytime)).congr fun a => ?_
  have wish (i p) := correct a (wishes i p) fun _ => by simp [wishes]
  rw [← (inner a).hull_eq, ← hull_generators]
  congr with g
  simp only [mem_coe, (inner a).mem_generators, lists, exists_mem_insert, exists_mem_image, correct a _ mem_allOf, wish]
  simp

end AnyHardCode.Advice
