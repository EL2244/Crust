import Shared.Complexity.PermGroups.DisjointUnions
import Shared.Complexity.PermGroups.Young

/-! Matching two colorings of the points, or two partitions, in polynomial time. Both are disjoint unions. -/

noncomputable section

namespace Complexity

open Equiv Finset PermGroups Pointwise

variable {α : Type} {e : α → Tree} {V L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (L a)] {x y : ∀ a, V a → L a}

@[ptime] protected theorem PTime.colorIsos (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => colorIsos (x a) (y a) := by
  classical
  have hV := hx.listed
  let iso (a) := tupleIsos (List.map (x a)) (List.map (y a))
  have single (a v w) (g : Perm (V a)) : g ∈ iso a {v} {w} ↔ g v = w ∧ y a (g v) = x a v :=
    and_congr (by simp [smul_finset_def]) ⟨fun h => by simpa using h [v] (by simp), fun h u hu => by
      rw [List.map_map]
      exact List.map_congr_left fun z hz => by rw [mem_singleton.1 (hu z hz)]; exact h⟩
  have points : PTime e fun a => Finset.univ.image fun v : V a => ({v} : Finset (V a)) := by polytime
  refine (PTime.componentwise (iso := iso) hV points points ?_ (fun _ => isLocal_tupleIsos _ _) (by simp)
    (by simp)).congr fun a => Set.ext fun g => by simp [componentwise, colorIsos, single]
  refine PTime.of_union (s := fun p => (p.1.2.1 ×ˢ p.1.2.2).filter fun q => y p.1.1 q.2 = x p.1.1 q.1)
    (fun p q => sending (Set.univ : Set (Perm (V p.1.1))) q.1 q.2) (by polytime) (by polytime) (by polytime)
    (fun _ => (isLocal_tupleIsos _ _).isCoset _ _) ?_
  rintro ⟨⟨a, c, c'⟩, hc, hc'⟩
  obtain ⟨v, rfl⟩ : ∃ v : V a, {v} = c := (mem_image.1 hc).imp fun _ => And.right
  obtain ⟨w, rfl⟩ : ∃ w : V a, {w} = c' := (mem_image.1 hc').imp fun _ => And.right
  intro g
  simp only [single, mem_filter, mem_product, mem_singleton, mem_sending]
  exact ⟨fun ⟨eq, h⟩ => ⟨(v, w), ⟨⟨rfl, rfl⟩, eq ▸ h⟩, trivial, eq⟩, fun ⟨q, ⟨⟨hv, hw⟩, h⟩, _, eq⟩ => by
    subst hv hw
    exact ⟨eq, (congrArg (y a) eq).trans h⟩⟩

theorem PTime.young_inter_colorIsos {J : ∀ a, Subgroup (Perm (V a))} {g : ∀ a, Perm (V a)} (hJ : PTime e J)
    (hg : PTime e g) (hx : PTime e x) (hy : PTime e y) (young : ∀ a, IsYoung (J a)) :
    PTime e fun a => g a • (J a : Set (Perm (V a))) ∩ colorIsos (x a) (y a) :=
  have := hx.listed
  PTime.congr (by polytime) fun a => (young a).smul_inter_colorIsos (g a) (x a) (y a)

/-- The permutations that map one set of points onto another. -/
theorem PTime.mapsOnto {c c' : ∀ a, Finset (V a)} (hV : Listed e V) (hc : PTime e c) (hc' : PTime e c') :
    PTime e fun a => {g : Perm (V a) | g • c a = c' a} :=
  PTime.congr (f := fun a => colorIsos (fun v => Decidable.decide (v ∈ c a)) fun v => Decidable.decide (v ∈ c' a))
    (by polytime) fun _ => Set.ext fun _ => smul_eq_iff_mem_colorIsos

/-- The permutations that map one partition onto another. -/
theorem PTime.mapsParts {P P' : ∀ a, Finset (Finset (V a))} (hV : Listed e V) (hP : PTime e P) (hP' : PTime e P')
    (cover : ∀ a v, ∃ c ∈ P a, v ∈ c) (disjoint : ∀ a, ∀ c ∈ P' a, ∀ d ∈ P' a, ∀ v ∈ c, v ∈ d → c = d) :
    PTime e fun a => {g : Perm (V a) | ∀ c ∈ P a, g • c ∈ P' a} :=
  (PTime.componentwise (iso := fun _ => tupleIsos (fun _ => ()) fun _ => ()) hV hP hP'
    ((PTime.mapsOnto (hV.pull _ Complexity.ptree_ext) PTime.var.fst PTime.var.snd).restrict.congr
      fun _ => by simp [tupleIsos])
    (fun _ => isLocal_tupleIsos _ _) cover disjoint).congr fun _ => by simp [componentwise, tupleIsos]

end Complexity
