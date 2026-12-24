import Shared.Algebra.Groups.Primitive
import Shared.Complexity.PermGroups.Homomorphisms
import Shared.Complexity.PolyTime.Search.Graphs

/-!
# Finding blocks

The finest invariant partition that joins two points consists of the components of the graph whose edges are the images
of that pair. A transitive group is primitive if each of these graphs is connected.
-/

noncomputable section

open Complexity Equiv MulAction PermGroups

namespace PermGroups

variable {Y : Type} [Fintype Y] {P : Subgroup (Perm Y)} {edge : Y × Y} {u v : Y}

/-- `u` and `v` are connected by images of `edge`. -/
def Joined (P : Subgroup (Perm Y)) (edge : Y × Y) (u v : Y) : Prop :=
  Relation.ReflTransGen (fun u v => (u, v) ∈ orb P edge ∨ (v, u) ∈ orb P edge) u v

theorem Joined.symm (h : Joined P edge u v) : Joined P edge v u := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .head step.symm ih

theorem Joined.map {g : Perm Y} (h : Joined P edge u v) (hg : g ∈ P) : Joined P edge (g u) (g v) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (step.imp (invariant_orb g hg _) (invariant_orb g hg _))

theorem joined_edge : Joined P (u, v) u v := .single (.inl mem_orb_self)

theorem Joined.eq_of_loop {w : Y} (h : Joined P (w, w) u v) : u = v := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨g, -, eq⟩ | ⟨g, -, eq⟩ := step.imp mem_orb.1 mem_orb.1 <;> cases eq <;> exact ih

theorem isPreprimitive_of_joined [IsPretransitive P Y] (h : ∀ p q, p ≠ q → ∀ u v, Joined P (p, q) u v) :
    IsPreprimitive P Y where
  isTrivialBlock_of_isBlock {B} block := or_iff_not_imp_right.2 fun proper p hp q hq => by
    by_contra ne
    have closed {v} (joined : Joined P (p, q) p v) : v ∈ B := by
      induction joined with
      | refl => exact hp
      | tail _ step ih =>
        obtain ⟨g, hg, eq⟩ | ⟨g, hg, eq⟩ := step.imp mem_orb.1 mem_orb.1 <;> cases eq
        exacts [isBlock_iff_smul_mem.1 block ⟨g, hg⟩ p hp ih q hq, isBlock_iff_smul_mem.1 block ⟨g, hg⟩ q hq ih p hp]
    exact proper (Set.eq_univ_of_forall fun v => closed (h p q ne p v))

/-- The classes of `block` on `S` form an invariant partition, which is a nontrivial one unless `G` is primitive on
`S`. -/
structure IsBlockSearch {A X κ : Type} [Group A] [MulAction A X] (G : Subgroup A) (S : Finset X) (block : X → κ) :
    Prop where
  invariant : ∀ g ∈ G, ∀ p ∈ S, ∀ q ∈ S, block p = block q → block (g • p) = block (g • q)
  proper : 2 ≤ S.card → ∃ p ∈ S, ∃ q ∈ S, block p ≠ block q
  primitive : (∀ p ∈ S, ∀ q ∈ S, block p = block q → p = q) → IsPreprimitive (induced G S) {p // p ∈ S}

end PermGroups

namespace Complexity

variable {α : Type} {e : α → Tree} {V X : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {G : ∀ a, Subgroup (Perm (V a))}

@[ptime] theorem PDec.joined {edge : ∀ a, V a × V a} {u v : ∀ a, V a} (hG : PTime e G) (hedge : PTime e edge)
    (hu : PTime e u) (hv : PTime e v) : PDec e fun a => Joined (G a) (edge a) (u a) (v a) :=
  have hV := hG.coeSubgroup.points
  .reachable (r := fun a u v => (u, v) ∈ orb (G a) (edge a) ∨ (v, u) ∈ orb (G a) (edge a)) hV (by polytime) hu hv

/-- An invariant equivalence relation that is nontrivial if there is such a relation. -/
theorem PTime.exists_congruence (hG : PTime e G) (transitive : ∀ a, IsPretransitive (G a) (V a)) :
    ∃ E : ∀ a, Finset (V a × V a), PTime e E ∧ ∀ a, Equivalence (fun u v => (u, v) ∈ E a) ∧
      (∀ g ∈ G a, ∀ u v, (u, v) ∈ E a → (g u, g v) ∈ E a) ∧ ((∀ u v, (u, v) ∈ E a) → ∀ u v : V a, u = v) ∧
      ((∀ u v, (u, v) ∈ E a → u = v) → IsPreprimitive (G a) (V a)) := by
  classical
  have hV := hG.coeSubgroup.points
  let good (a) (edge : V a × V a) := Decidable.decide (edge.1 ≠ edge.2 ∧ ¬∀ u v, Joined (G a) edge u v)
  refine ⟨fun a => ((Complexity.allOf (V a × V a)).find? (good a)).elim (Finset.univ.filter fun p => p.1 = p.2)
    fun edge => Finset.univ.filter fun p => Joined (G a) edge p.1 p.2, by polytime, fun a => ?_⟩
  dsimp only
  cases found : (Complexity.allOf (V a × V a)).find? (good a) with
  | none =>
    simp only [Option.elim_none, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun g _ _ _ => congrArg g, id,
      fun _ => isPreprimitive_of_joined fun p q ne => ?_⟩
    by_contra no
    exact List.find?_eq_none.1 found (p, q) (mem_allOf _) (decide_eq_true ⟨ne, no⟩)
  | some edge =>
    obtain ⟨ne, proper⟩ := of_decide_eq_true (List.find?_some (p := good a) found)
    simp only [Option.elim_some, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨fun _ => .refl, PermGroups.Joined.symm, Relation.ReflTransGen.trans⟩, fun _ hg _ _ h => h.map hg,
      fun all => (proper all).elim, fun eq => (ne (eq _ _ joined_edge)).elim⟩

/-- A nontrivial invariant partition of an orbit is found in polynomial time, if there is one. -/
theorem PTime.exists_blocks [∀ a, Coded (X a)] [∀ a, MulAction (Perm (V a)) (X a)] {S : ∀ a, Finset (X a)}
    (act : PAct e V X) (hG : PTime e G) (hS : PTime e S) (invariant : ∀ a, Invariant (G a) (S a))
    (transitive : ∀ a, ∀ p ∈ S a, ∀ q ∈ S a, ∃ g ∈ G a, g • p = q) :
    ∃ block : ∀ a, X a → Finset (X a), PTime (ext e X) (fun p => block p.1 p.2) ∧
      ∀ a, IsBlockSearch (G a) (S a) (block a) := by
  classical
  obtain ⟨E, hE, spec⟩ := (PTime.induced act hG hS invariant).exists_congruence fun a => ⟨fun p q =>
    let ⟨g, hg, eq⟩ := transitive a _ p.2 _ q.2
    ⟨⟨restrictTo (S a) g, g, hg, restrictTo_apply (invariant a g hg)⟩,
      Subtype.ext ((restrictTo_apply (invariant a g hg) p).trans eq)⟩⟩
  let block (a) (p : X a) := ((E a).filter fun r => r.1.1 = p).image fun r => r.2.1
  refine ⟨block, by polytime, fun a => ?_⟩
  obtain ⟨equiv, respects, proper, primitive⟩ := spec a
  have mem (p : {p // p ∈ S a}) (z) : z ∈ block a p.1 ↔ ∃ h, (p, ⟨z, h⟩) ∈ E a := by
    simp only [block, Finset.mem_image, Finset.mem_filter, ← Subtype.ext_iff]
    exact ⟨by rintro ⟨r, ⟨h, rfl⟩, rfl⟩; exact ⟨r.2.2, h⟩, fun ⟨_, h⟩ => ⟨_, ⟨h, rfl⟩, rfl⟩⟩
  have same (p q : {p // p ∈ S a}) : block a p.1 = block a q.1 ↔ (p, q) ∈ E a := by
    simp only [Finset.ext_iff, mem]
    exact ⟨fun h => ((h q.1).2 ⟨q.2, equiv.refl q⟩).2,
      fun h _ => exists_congr fun _ => ⟨equiv.trans (equiv.symm h), equiv.trans h⟩⟩
  refine ⟨fun g hg p hp q hq eq => ?_, fun two => ?_,
    fun inj => primitive fun p q h => Subtype.ext (inj _ p.2 _ q.2 ((same p q).2 h))⟩
  · have acts := restrictTo_apply (invariant a g hg)
    have := (same _ _).2 (respects _ ⟨g, hg, acts⟩ _ _ ((same ⟨p, hp⟩ ⟨q, hq⟩).1 eq))
    rwa [acts ⟨p, hp⟩, acts ⟨q, hq⟩] at this
  · by_contra all
    push Not at all
    obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.1 two
    exact ne (congrArg Subtype.val (proper (fun u v => (same u v).1 (all _ u.2 _ v.2)) ⟨p, hp⟩ ⟨q, hq⟩))

end Complexity
