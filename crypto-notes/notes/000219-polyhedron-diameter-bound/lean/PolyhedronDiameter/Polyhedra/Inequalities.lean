import Shared.LinearAlgebra.Subspaces
import PolyhedronDiameter.Definitions.Polyhedra

/-!
# Faces and vertices in terms of inequalities

Textbook facts. The faces of a polyhedron are obtained by making some of its inequalities tight, and a point is a vertex
if the inequalities that are tight at it leave no direction to move in.
-/

noncomputable section
namespace PolyhedronDiameter
open Finset Module

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q S : Set E} {p q v e : E} {T U : Finset V} {x : V}

/-- The ratio test: as `s` grows from zero, one of the inequalities `s * rate x ≤ slack x` is the first to become tight. -/
theorem ratio_test {slack rate : V → ℝ} (nonneg : ∀ x ∈ T, 0 ≤ slack x) (blocked : ∃ x ∈ T, 0 < rate x) :
    ∃ s, (∀ x ∈ T, s * rate x ≤ slack x) ∧ ∃ x ∈ T, 0 < rate x ∧ s * rate x = slack x := by
  obtain ⟨x, hx, first⟩ := exists_min_image {x ∈ T | 0 < rate x} (fun x => slack x / rate x)
    (blocked.imp fun _ => mem_filter.2)
  obtain ⟨hx, pos⟩ := mem_filter.1 hx
  refine ⟨slack x / rate x, fun y hy => ?_, x, hx, pos, div_mul_cancel₀ _ pos.ne'⟩
  obtain falls | rises := le_or_gt (rate y) 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (nonneg x hx) pos.le) falls).trans (nonneg y hy)
  · exact (le_div_iff₀ rises).1 (first y (mem_filter.2 ⟨hy, rises⟩))

/-- Inequalities `a x p ≤ β x`, one for each `x : V`, that cut `Q` out of its affine hull. -/
structure Inequalities (Q : Set E) (V : Type*) where
  a : V → E →ₗ[ℝ] ℝ
  β : V → ℝ
  valid : ∀ {p}, p ∈ Q → ∀ x, a x p ≤ β x
  complete : ∀ {p}, p ∈ affineSpan ℝ Q → (∀ x, a x p ≤ β x) → p ∈ Q

namespace Inequalities

/-- Any system of inequalities cuts out its set of solutions. -/
def ofSystem (a : V → E →ₗ[ℝ] ℝ) (β : V → ℝ) : Inequalities {p | ∀ x, a x p ≤ β x} V := ⟨a, β, id, fun _ => id⟩

variable (I : Inequalities Q V)

theorem apply_move (x : V) (p e : E) (s : ℝ) : I.a x (p + s • e) = I.a x p + s * I.a x e := by
  rw [map_add, map_smul, smul_eq_mul]

theorem move_mem {s : ℝ} (hp : p ∈ Q) (he : e ∈ vectorSpan ℝ Q) (all : ∀ x, I.a x (p + s • e) ≤ I.β x) : p + s • e ∈ Q := by
  refine I.complete ?_ all
  rw [add_comm]
  exact vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan (mem_affineSpan ℝ hp) (Submodule.smul_mem _ s he)

include I in
theorem convex : Convex ℝ Q := fun _ hp _ hq _ _ hs ht sum =>
  I.complete ((affineSpan ℝ Q).convex (mem_affineSpan ℝ hp) (mem_affineSpan ℝ hq) hs ht sum) fun x =>
    convex_halfSpace_le (I.a x).isLinear (I.β x) (I.valid hp x) (I.valid hq x) hs ht sum

/-- The directions in which one can move while the inequalities `T` stay tight. -/
def along (T : Finset V) : Submodule ℝ E := vectorSpan ℝ Q ⊓ ⨅ x ∈ T, LinearMap.ker (I.a x)

theorem mem_along : e ∈ I.along T ↔ e ∈ vectorSpan ℝ Q ∧ ∀ x ∈ T, I.a x e = 0 := by simp [along]

theorem along_empty : I.along ∅ = vectorSpan ℝ Q := by ext; simp [mem_along]

theorem along_anti (le : T ⊆ U) : I.along U ≤ I.along T := fun _ he =>
  I.mem_along.2 ⟨(I.mem_along.1 he).1, fun x hx => (I.mem_along.1 he).2 x (le hx)⟩

section Dimension
variable [FiniteDimensional ℝ E] [DecidableEq V]

/-- Each further inequality takes away at most one dimension. -/
theorem finrank_along_le (U T : Finset V) : finrank ℝ (I.along T) ≤ finrank ℝ (I.along (U ∪ T)) + #U := by
  induction U using Finset.induction_on with
  | empty => rw [empty_union]; omega
  | insert x U hx ih =>
    have cut : I.along (insert x U ∪ T) = I.along (U ∪ T) ⊓ LinearMap.ker (I.a x) := by
      ext
      simp only [insert_union, Submodule.mem_inf, mem_along, forall_mem_insert, LinearMap.mem_ker]
      tauto
    have nullity := Submodule.finrank_map_add_finrank_inf_ker (I.a x) (I.along (U ∪ T))
    have line := ((I.along (U ∪ T)).map (I.a x)).finrank_le.trans_eq (finrank_self ℝ)
    rw [cut, card_insert_of_notMem hx]
    omega

theorem dim_le (T : Finset V) : dim Q ≤ finrank ℝ (I.along T) + #T := by
  have := I.finrank_along_le T ∅
  rwa [union_empty, along_empty] at this

/-- It does take one away if it blocks some direction. -/
theorem finrank_along_lt (he : e ∈ I.along T) (blocks : I.a x e ≠ 0) :
    finrank ℝ (I.along (insert x T)) < finrank ℝ (I.along T) :=
  Submodule.finrank_lt_finrank_of_lt <| lt_of_le_not_ge (I.along_anti (subset_insert x T)) fun le =>
    blocks ((I.mem_along.1 (le he)).2 x (mem_insert_self x T))

theorem finrank_along_singleton (he : e ∈ vectorSpan ℝ Q) (blocks : I.a x e ≠ 0) : finrank ℝ (I.along {x}) + 1 = dim Q := by
  have lt := I.finrank_along_lt (I.along_empty.ge he) blocks
  rw [along_empty, insert_empty] at lt
  exact le_antisymm lt (I.dim_le {x})

end Dimension

variable [Fintype V]

/-- The inequalities that are tight at `p`. -/
def tight (p : E) : Finset V := {x | I.a x p = I.β x}

theorem mem_tight : x ∈ I.tight p ↔ I.a x p = I.β x := by simp [tight]

/-- The points of `Q` at which the inequalities `T` are tight. -/
def face (T : Finset V) : Set E := {p | p ∈ Q ∧ T ⊆ I.tight p}

theorem sub_mem_along (hp : p ∈ I.face T) (hq : q ∈ I.face T) : p - q ∈ I.along T :=
  I.mem_along.2 ⟨vsub_mem_vectorSpan ℝ hp.1 hq.1, fun x hx => by
    rw [map_sub, I.mem_tight.1 (hp.2 hx), I.mem_tight.1 (hq.2 hx), sub_self]⟩

theorem tight_move (hp : T ⊆ I.tight p) (he : e ∈ I.along T) (s : ℝ) : T ⊆ I.tight (p + s • e) := fun x hx => by
  rw [mem_tight, apply_move, (I.mem_along.1 he).2 x hx, mul_zero, add_zero, I.mem_tight.1 (hp hx)]

/-- In a direction that the tight inequalities allow, one can move until another inequality becomes tight. -/
theorem exists_last_point (hp : p ∈ Q) (he : e ∈ vectorSpan ℝ Q) (allowed : ∀ x ∈ I.tight p, I.a x e ≤ 0)
    (blocked : ∃ x, 0 < I.a x e) : ∃ s : ℝ, 0 < s ∧ p + s • e ∈ Q ∧ ∃ x ∈ I.tight (p + s • e), 0 < I.a x e := by
  obtain ⟨s, inside, x, -, rises, reached⟩ := ratio_test (T := univ) (slack := fun x => I.β x - I.a x p)
    (rate := fun x => I.a x e) (fun x _ => sub_nonneg.2 (I.valid hp x)) (by simpa using blocked)
  have slack : I.a x p < I.β x := (I.valid hp x).lt_of_ne fun eq => rises.not_ge (allowed x (I.mem_tight.2 eq))
  refine ⟨s, (mul_pos_iff_of_pos_right rises).1 (by linarith), I.move_mem hp he fun y => ?_,
    x, I.mem_tight.2 ?_, rises⟩
  · linarith [inside y (mem_univ y), I.apply_move y p e s]
  · linarith [I.apply_move x p e s]

theorem exists_move (hp : p ∈ Q) (he : e ∈ I.along (I.tight p)) : ∃ s : ℝ, 0 < s ∧ p + s • e ∈ Q := by
  obtain ⟨he, keeps⟩ := I.mem_along.1 he
  by_cases! blocked : ∃ x, 0 < I.a x e
  · exact (I.exists_last_point hp he (fun x hx => (keeps x hx).le) blocked).imp fun _ h => ⟨h.1, h.2.1⟩
  · exact ⟨1, one_pos, I.move_mem hp he fun x => by
      linarith [I.apply_move x p e 1, I.valid hp x, blocked x]⟩

/-- The sum of the inequalities `T` is largest exactly where they are all tight. -/
theorem sum_lt_of_notMem_face (hv : v ∈ I.face T) (hp : p ∈ Q) (outside : p ∉ I.face T) :
    (∑ x ∈ T, I.a x) p < (∑ x ∈ T, I.a x) v := by
  obtain ⟨x, hx, slack⟩ := not_subset.1 fun le => outside ⟨hp, le⟩
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_congr rfl fun x hx => I.mem_tight.1 (hv.2 hx)]
  exact sum_lt_sum (fun x _ => I.valid hp x) ⟨x, hx, (I.valid hp x).lt_of_ne (mt I.mem_tight.2 slack)⟩

/-- Every nonempty face arises from the inequalities that are tight at a point in its relative interior. -/
theorem exists_eq_face (face : IsExposed ℝ Q S) (ne : S.Nonempty) : ∃ z ∈ S, S = I.face (I.tight z) := by
  -- Take a point of the face with the fewest tight inequalities.
  obtain ⟨z, hz, fewest⟩ := (measure fun p => #(I.tight p)).wf.has_min _ ne
  have zQ := face.subset hz
  refine ⟨z, hz, Set.ext fun p => ⟨fun hp => ⟨face.subset hp, ?_⟩, fun hp => ?_⟩⟩
  · -- What is tight at the midpoint of `z` and `p` is tight at both.
    have both {x} (hx : x ∈ I.tight (midpoint ℝ z p)) : x ∈ I.tight z ∧ x ∈ I.tight p := by
      have sum := congrArg (I.a x) (midpoint_add_self ℝ z p)
      simp only [mem_tight, map_add] at hx sum ⊢
      constructor <;> linarith [I.valid zQ x, I.valid (face.subset hp) x]
    rw [← eq_of_subset_of_card_le (fun _ hx => (both hx).1) (not_lt.1 (fewest _ ((face.convex I.convex).midpoint_mem hz hp)))]
    exact fun _ hx => (both hx).2
  · -- The segment from `p` to `z` can be extended beyond `z`.
    obtain ⟨s, pos, beyond⟩ := I.exists_move zQ (I.sub_mem_along ⟨zQ, Subset.rfl⟩ hp)
    obtain ⟨c, rfl⟩ := face ne
    have := hz.2 _ beyond
    rw [map_add, map_smul, map_sub, smul_eq_mul] at this
    exact ⟨hp.1, fun q hq => (hz.2 q hq).trans (le_of_mul_le_mul_left (by linarith) pos)⟩

theorem vectorSpan_face (hp : p ∈ Q) : vectorSpan ℝ (I.face (I.tight p)) = I.along (I.tight p) := by
  refine le_antisymm (Submodule.span_le.2 (Set.vsub_subset_iff.2 fun _ h _ => I.sub_mem_along h)) fun e he => ?_
  obtain ⟨s, pos, inside⟩ := I.exists_move hp he
  have := vsub_mem_vectorSpan ℝ (s := I.face (I.tight p)) ⟨inside, I.tight_move Subset.rfl he s⟩ ⟨hp, Subset.rfl⟩
  rwa [vsub_eq_sub, add_sub_cancel_left, Submodule.smul_mem_iff _ pos.ne'] at this

/-- Inequalities that leave no direction to move in are tight at only one point. -/
theorem eq_of_along_eq_bot (rigid : I.along T = ⊥) (hp : p ∈ I.face T) (hq : q ∈ I.face T) : p = q :=
  sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 (rigid ▸ I.sub_mem_along hp hq))

variable [FiniteDimensional ℝ E]

/-- Making inequalities tight gives a face. -/
theorem isExposed_face (T : Finset V) : IsExposed ℝ Q (I.face T) := fun ⟨v, hv⟩ => by
  refine ⟨(∑ x ∈ T, I.a x).toContinuousLinearMap, Set.ext fun p => ⟨fun hp => ⟨hp.1, fun q hq => ?_⟩, fun hp => ?_⟩⟩
  · rw [LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, LinearMap.sum_apply]
    exact sum_le_sum fun x hx => (I.valid hq x).trans (I.mem_tight.1 (hp.2 hx)).ge
  · exact by_contra fun outside => (I.sum_lt_of_notMem_face hv hp.1 outside).not_ge (hp.2 v hv.1)

/-- The vertices are the points that their tight inequalities pin down. -/
theorem mem_vertices : v ∈ vertices Q ↔ v ∈ Q ∧ I.along (I.tight v) = ⊥ := by
  refine ⟨fun hv => ⟨hv.1, ?_⟩, fun ⟨hv, rigid⟩ => mem_exposedPoints_iff_exposed_singleton.2 ?_⟩
  · obtain ⟨z, rfl, single⟩ := I.exists_eq_face (mem_exposedPoints_iff_exposed_singleton.1 hv) (Set.singleton_nonempty v)
    rw [← I.vectorSpan_face hv.1, ← single, vectorSpan_singleton]
  · have own : v ∈ I.face (I.tight v) := ⟨hv, Subset.rfl⟩
    rw [← Set.eq_singleton_iff_unique_mem.2 ⟨own, fun _ hp => I.eq_of_along_eq_bot rigid hp own⟩]
    exact I.isExposed_face _

theorem eq_vertex (hv : v ∈ vertices Q) (hp : p ∈ I.face (I.tight v)) : p = v :=
  I.eq_of_along_eq_bot (I.mem_vertices.1 hv).2 hp ⟨exposedPoints_subset hv, Subset.rfl⟩

include I in
theorem finite_vertices : Finite (vertices Q) :=
  Finite.of_injective (fun v => I.tight v.1) fun u v same => Subtype.ext (I.eq_vertex v.2 ⟨exposedPoints_subset u.2, same.ge⟩)

end Inequalities
end PolyhedronDiameter
