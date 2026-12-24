import Nechiporuk.Definitions.Programs

/-!
# Sums over the walks of an acyclic graph

The sums over the walks to a fixed node are the unique solution of a linear recurrence. Everything that we need to know about
them follows from this.
-/

noncomputable section

namespace Nechiporuk.Graph

open Finset Quiver

variable {G : Graph} {u v t : G.Node}

theorem nonempty_walk_iff :
    Nonempty (G.Walk u v) ↔ Relation.ReflTransGen (fun a b => ∃ e, G.tail e = a ∧ G.head e = b) u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons _ e ih => exact ih.tail ⟨e.1, e.2⟩
  · intro h
    induction h with
    | refl => exact ⟨.nil⟩
    | tail _ last ih => exact last.elim fun e ends => ih.map (·.cons ⟨e, ends⟩)

/-! ## Topological orders -/

theorem rank_le_of_walk {α : Type} [Preorder α] {rank : G.Node → α} (h : ∀ e, rank (G.tail e) < rank (G.head e))
    (p : G.Walk u v) : rank u ≤ rank v := by
  induction p with
  | nil => rfl
  | cons _ e ih => obtain ⟨e, rfl, rfl⟩ := e; exact ih.trans (h e).le

/-- A graph is acyclic if some quantity increases along every edge. -/
theorem acyclic_of_rank {α : Type} [Preorder α] (rank : G.Node → α) (h : ∀ e, rank (G.tail e) < rank (G.head e)) :
    G.Acyclic := by
  rintro v (_ | ⟨p, e, rfl, rfl⟩)
  exacts [rfl, ((h e).not_ge (rank_le_of_walk h p)).elim]

/-- Conversely, the number of nodes from which a node can be reached increases along every edge of an acyclic graph. -/
theorem Acyclic.exists_rank (hG : G.Acyclic) : ∃ rank : G.Node → ℕ, ∀ e, rank (G.tail e) < rank (G.head e) := by
  refine ⟨fun v => {u | Reachable u v}.ncard, fun e => Set.ncard_lt_ncard ⟨fun u ⟨p⟩ => ⟨p.cons ⟨e, rfl, rfl⟩⟩, fun h => ?_⟩⟩
  obtain ⟨back⟩ := h (Reachable.refl (G.head e))
  exact back.cons_ne_nil ⟨e, rfl, rfl⟩ (hG _ _)

/-- Induction from the last nodes to the first. -/
theorem Acyclic.induction (hG : G.Acyclic) {motive : G.Node → Prop}
    (step : ∀ u, (∀ e, G.tail e = u → motive (G.head e)) → motive u) (u : G.Node) : motive u := by
  obtain ⟨rank, h⟩ := hG.exists_rank
  induction hn : univ.sup rank - rank u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    refine step u fun e he => ih _ ?_ _ rfl
    have := he ▸ h e
    have := le_sup (f := rank) (mem_univ (G.head e))
    omega

/-! ## The first edge of a walk -/

/-- The empty walk, or an edge followed by a walk. -/
def ofFirstEdge (u t : G.Node) : PLift (u = t) ⊕ (Σ e : {e // G.tail e = u}, G.Walk (G.head e) t) → G.Walk u t
  | .inl same => same.down ▸ .nil
  | .inr ⟨e, p⟩ => (Hom.toPath (⟨e.1, e.2, rfl⟩ : u ⟶ G.head e)).comp p

theorem ofFirstEdge_bijective (u t : G.Node) : (ofFirstEdge u t).Bijective := by
  refine ⟨fun a b same => ?_, fun p => ?_⟩
  · have edges := congrArg (fun p : G.Walk u t => (p.weight fun {a b : G.Node} (e : a ⟶ b) => FreeMonoid.of e.1).toList) same
    obtain ⟨⟨rfl⟩⟩ | ⟨e, p⟩ := a <;> obtain ⟨⟨⟨⟩⟩⟩ | ⟨e', p'⟩ := b <;> simp [ofFirstEdge, Hom.toPath] at edges
    · rfl
    · obtain rfl : e = e' := Subtype.ext edges.1
      rw [Quiver.Path.comp_injective_right _ same]
  · by_cases empty : p.length = 0
    · obtain rfl := p.eq_of_length_zero empty
      exact ⟨.inl ⟨rfl⟩, (p.eq_nil_of_length_zero empty).symm⟩
    · obtain ⟨_, ⟨e, he, rfl⟩, q, rfl, -⟩ := p.length_ne_zero_iff_eq_comp.1 empty
      exact ⟨.inr ⟨⟨e, he⟩, q⟩, rfl⟩

theorem Acyclic.finite_walks (hG : G.Acyclic) (u t : G.Node) : Finite (G.Walk u t) := by
  induction u using hG.induction with
  | step u ih =>
    have (e : {e // G.tail e = u}) := ih e e.2
    exact .of_surjective _ (ofFirstEdge_bijective u t).2

/-! ## The recurrence -/

variable {R S : Type} [CommSemiring R] [CommSemiring S]

/-- The sum of the weights of the walks from `u` to `t`. -/
def walkSum (G : Graph) (w : G.Edge → R) (u t : G.Node) : R :=
  ∑ᶠ p : G.Walk u t, p.weight fun {a b : G.Node} (e : a ⟶ b) => w e.1

theorem pathSum_eq_walkSum (w : G.Edge → R) : G.pathSum w = G.walkSum w G.source G.sink := rfl

theorem nonempty_walk_of_walkSum_ne_zero {w : G.Edge → R} (h : G.walkSum w u t ≠ 0) : Nonempty (G.Walk u t) :=
  not_isEmpty_iff.1 fun _ => h (finsum_of_isEmpty _)

theorem Acyclic.walkSum_self (hG : G.Acyclic) (w : G.Edge → R) (t : G.Node) : G.walkSum w t t = 1 :=
  (finsum_eq_single _ .nil fun p ne => (ne (hG t p)).elim).trans (Quiver.Path.weight_nil ..)

/-- With all weights equal to 1, the sum counts the walks. -/
theorem Acyclic.walkSum_one (hG : G.Acyclic) (u t : G.Node) : G.walkSum (fun _ => (1 : R)) u t = Nat.card (G.Walk u t) := by
  have one (p : G.Walk u t) : p.weight (fun _ => (1 : R)) = 1 := by induction p <;> simp [*]
  have := @Fintype.ofFinite _ (hG.finite_walks u t)
  simp [walkSum, one, finsum_eq_sum_of_fintype]

/-- A walk is empty, or has a first edge. -/
theorem Acyclic.walkSum_eq [DecidableEq G.Node] (hG : G.Acyclic) (w : G.Edge → R) (u t : G.Node) :
    G.walkSum w u t = (if u = t then 1 else 0) + ∑ e, if G.tail e = u then w e * G.walkSum w (G.head e) t else 0 := by
  have (v : G.Node) := @Fintype.ofFinite _ (hG.finite_walks v t)
  simp only [walkSum, finsum_eq_sum_of_fintype]
  rw [← (ofFirstEdge_bijective u t).sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma, ← sum_filter,
    sum_subtype (p := (G.tail · = u)) (F := inferInstance) (univ.filter _) (by simp)]
  congr 1
  · obtain rfl | ne := eq_or_ne u t
    · have : Unique (PLift (u = u)) := uniqueOfSubsingleton ⟨rfl⟩
      simp [ofFirstEdge]
    · exact (sum_eq_zero fun same _ => (ne same.down).elim).trans (ite_eq_right ne).symm
  · simp [ofFirstEdge, Hom.toPath, mul_sum]

/-- The recurrence has no other solution. -/
theorem Acyclic.walkSum_unique [DecidableEq G.Node] (hG : G.Acyclic) {w : G.Edge → R} (F : G.Node → R)
    (hF : ∀ u, F u = (if u = t then 1 else 0) + ∑ e, if G.tail e = u then w e * F (G.head e) else 0) (u : G.Node) :
    G.walkSum w u t = F u := by
  induction u using hG.induction with
  | step u ih =>
    rw [hG.walkSum_eq, hF]
    exact congrArg _ (sum_congr rfl fun e _ => ite_congr rfl (fun he => by rw [ih e he]) fun _ => rfl)

theorem Acyclic.map_walkSum (hG : G.Acyclic) (φ : R →+* S) (w : G.Edge → R) (u t : G.Node) :
    φ (G.walkSum w u t) = G.walkSum (fun e => φ (w e)) u t := by
  classical
  refine (hG.walkSum_unique (fun u => φ (G.walkSum w u t)) (fun u => ?_) u).symm
  simp [hG.walkSum_eq w u, apply_ite φ]

/-- Let each weight be a sum `w e + χ e`. A walk uses the first summand throughout, or there is a first edge at which it uses
the second. -/
theorem Acyclic.walkSum_add (hG : G.Acyclic) (w χ : G.Edge → R) (u t : G.Node) :
    G.walkSum (w + χ) u t =
      G.walkSum w u t + ∑ e, G.walkSum w u (G.tail e) * (χ e * G.walkSum (w + χ) (G.head e) t) := by
  classical
  induction u using hG.induction with
  | step u ih =>
    rw [hG.walkSum_eq (w + χ) u]
    simp only [hG.walkSum_eq w u, add_mul, sum_mul, sum_add_distrib, add_assoc]
    rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun e _ => ?_)
    by_cases he : G.tail e = u
    · simp only [he, ite_true, Pi.add_apply, mul_assoc, ← mul_sum]
      rw [ih e he]
      ring
    · simp [he, Ne.symm he]

end Nechiporuk.Graph
