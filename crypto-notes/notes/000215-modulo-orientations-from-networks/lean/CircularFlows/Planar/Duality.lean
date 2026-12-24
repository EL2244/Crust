import CircularFlows.Graphs.Boundary
import Shared.LinearAlgebra.Subspaces

/-! # Dual graphs, and the dual of a minor

All that we need of the dual of a plane graph is that its flows are the potential differences of the graph. We take this as
the definition. Deleting an edge contracts it in the dual, and conversely, so a minor of a graph with a dual has a dual. -/

namespace CircularFlows.Multigraph
open CircularFlows Finset

variable {V W E A F : Type}

/-! ## Minors -/

/-- The vertex `v` can be reached from `u` in the subgraph induced on `S`. -/
def ReachableIn (G : Multigraph W A) (S : Set W) (u v : W) : Prop :=
  ∃ (hu : u ∈ S) (hv : v ∈ S), (G.toSimpleGraph.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩

namespace ReachableIn
variable {G : Multigraph W A} {S T : Set W} {u v w : W}

theorem refl (h : u ∈ S) : G.ReachableIn S u u := ⟨h, h, .rfl⟩

theorem start_mem (h : G.ReachableIn S u v) : u ∈ S := h.fst

theorem mem (h : G.ReachableIn S u v) : v ∈ S := h.snd.fst

theorem symm (h : G.ReachableIn S u v) : G.ReachableIn S v u := ⟨h.mem, h.start_mem, h.snd.snd.symm⟩

theorem step (h : G.ReachableIn S u v) (a : A) (ends : G.ends a = s(v, w)) (mem : w ∈ S) : G.ReachableIn S u w := by
  obtain rfl | ne := eq_or_ne v w
  exacts [h, ⟨h.start_mem, mem, h.snd.snd.trans (SimpleGraph.Adj.reachable ⟨⟨a, ends⟩, ne⟩)⟩]

/-- What holds at the start of a walk, and passes along each of its edges, holds at its end. -/
theorem spreads {P : W → Prop} (h : G.ReachableIn S u v) (start : P u)
    (next : ∀ a v w, G.ends a = s(v, w) → G.ReachableIn S u v → G.ReachableIn S u w → P v → P w) : P v := by
  obtain ⟨hu, _, r⟩ := h
  refine (r.imp (P := fun w : S => G.ReachableIn S u w ∧ P w) ?_ ⟨refl hu, start⟩).2
  rintro v w ⟨⟨a, ends⟩, -⟩ ⟨before, holds⟩
  exact ⟨before.step a ends w.2, next a v w ends before (before.step a ends w.2) holds⟩

/-- Only the vertices that can be reached matter. -/
theorem mono (h : G.ReachableIn S u v) (le : ∀ w, G.ReachableIn S u w → w ∈ T) : G.ReachableIn T u v :=
  h.spreads (refl (le u (refl h.start_mem))) fun a _ w ends _ reached before => before.step a ends (le w reached)

theorem apply_eq {x : W → ℝ} (h : G.ReachableIn S u v)
    (level : ∀ a, G.tail a ∈ S → G.head a ∈ S → x (G.tail a) = x (G.head a)) : x u = x v := by
  refine h.spreads (P := (x u = x ·)) rfl fun a v w ends hv hw same => ?_
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := G.ends_eq_iff.1 ends
  exacts [same.trans (level a hv.mem hw.mem), same.trans (level a hw.mem hv.mem).symm]

end ReachableIn

/-- A copy of `H` as a minor of `G`. The vertices of `H` get disjoint sets of vertices of `G`, each with a root. An edge
of `H` gets an edge of `G` with the same direction, whose two ends are joined to the two roots within their sets. -/
structure Minor (H : Multigraph V E) (G : Multigraph W A) where
  branch : V → Set W
  root : V → W
  edge : E ↪ A
  disjoint : ∀ {u v w}, w ∈ branch u → w ∈ branch v → u = v
  tail_joined : ∀ e, G.ReachableIn (branch (H.tail e)) (root (H.tail e)) (G.tail (edge e))
  head_joined : ∀ e, G.ReachableIn (branch (H.head e)) (root (H.head e)) (G.head (edge e))

/-! ## Duals -/

/-- `f` gives the differences of some potential along the edges. -/
def IsTension (G : Multigraph V E) (f : E → ℝ) : Prop := ∃ x : V → ℝ, ∀ e, f e = x (G.tail e) - x (G.head e)

/-- `D` is a dual of `G`: it has the same edges, and its flows are the potential differences of `G`. -/
def IsDualOf [Fintype E] (D : Multigraph F E) (G : Multigraph V E) : Prop := ∀ f, D.IsFlow f ↔ G.IsTension f

/-- `G` has a finite dual. -/
def HasDual [Fintype E] (G : Multigraph V E) : Prop := ∃ (F : Type) (_ : Fintype F) (D : Multigraph F E), D.IsDualOf G

namespace Minor
variable {H : Multigraph V E} {G : Multigraph W A} (M : Minor H G)

/-- The edges of `G` inside the set of one vertex of `H` are contracted. -/
def Contracts (a : A) : Prop := ∃ v, G.tail a ∈ M.branch v ∧ G.head a ∈ M.branch v

theorem not_contracts_edge (loopless : H.IsLoopless) (e : E) : ¬M.Contracts (M.edge e) := fun ⟨_, tail, head⟩ =>
  loopless e ((M.disjoint (M.tail_joined e).mem tail).trans (M.disjoint head (M.head_joined e).mem))

/-- The tensions of a minor are the restrictions of the tensions that vanish on the contracted edges. -/
theorem isTension_iff (f : E → ℝ) :
    H.IsTension f ↔ ∃ g, G.IsTension g ∧ (∀ a, M.Contracts a → g a = 0) ∧ ∀ e, g (M.edge e) = f e := by
  constructor
  · rintro ⟨x, hx⟩
    have lift (w : W) : ∃ y, ∀ v, w ∈ M.branch v → y = x v := by
      by_cases h : ∃ v, w ∈ M.branch v
      · exact h.elim fun u hu => ⟨x u, fun v hv => by rw [M.disjoint hu hv]⟩
      · exact ⟨0, fun v hv => (h ⟨v, hv⟩).elim⟩
    choose y hy using lift
    refine ⟨fun a => y (G.tail a) - y (G.head a), ⟨y, fun _ => rfl⟩, fun a ⟨v, tail, head⟩ => ?_, fun e => ?_⟩
    · simp only [hy _ v tail, hy _ v head, sub_self]
    · simp only [hy _ _ (M.tail_joined e).mem, hy _ _ (M.head_joined e).mem, hx]
  · rintro ⟨g, ⟨y, hy⟩, zero, agree⟩
    have level {v w} (h : G.ReachableIn (M.branch v) (M.root v) w) : y (M.root v) = y w :=
      h.apply_eq fun a tail head => sub_eq_zero.1 (hy a ▸ zero a ⟨v, tail, head⟩)
    exact ⟨fun v => y (M.root v), fun e => by simp only [← agree, hy, level (M.tail_joined e), level (M.head_joined e)]⟩

end Minor

variable [Fintype E] [Fintype A] [Fintype F]

/-- If the edges `S` are contracted, every flow of the smaller graph extends over them. -/
theorem exists_flow_of_contract (D : Multigraph F A) (S : Set A) {f : A → ℝ}
    (flow : (D.identify (Quot.mk fun u v => ∃ a ∈ S, D.tail a = u ∧ D.head a = v)).IsFlow f) :
    ∃ g, D.IsFlow g ∧ ∀ a ∉ S, g a = f a := by
  classical
  let B : Matrix F A ℝ := .of fun v a =>
    if a ∈ S then (if D.tail a = v then 1 else 0) - if D.head a = v then 1 else 0 else 0
  -- The boundary of `f` is orthogonal to the functions that are constant along `S`, so the edges `S` can cancel it.
  obtain ⟨g, same⟩ := (B.exists_mulVec_eq_iff (D.boundary f)).2 fun x orthogonal => by
    have level (a) (ha : a ∈ S) : x (D.tail a) = x (D.head a) := by
      simpa [B, Matrix.vecMul, dotProduct, ha, mul_sub, sum_sub_distrib, sub_eq_zero] using congrFun orthogonal a
    let r (u v : F) := ∃ a ∈ S, D.tail a = u ∧ D.head a = v
    have : Fintype (Quot r) := .ofFinite _
    have := (D.identify (Quot.mk r)).sum_mul_boundary (Quot.lift x (by rintro _ _ ⟨a, ha, rfl, rfl⟩; exact level a ha)) f
    exact (D.sum_mul_boundary x f).trans (this.symm.trans (sum_eq_zero fun v _ => by rw [flow v, mul_zero]))
  refine ⟨fun a => f a - if a ∈ S then g a else 0, fun v => ?_, fun a ha => by simp [ha]⟩
  rw [boundary_sub, sub_eq_zero, ← same, boundary_eq]
  exact sum_congr rfl fun a _ => by by_cases ha : a ∈ S <;> simp [B, ha, sub_mul]

/-- Keep some edges of `D`, delete those with the property `deleted`, and contract the rest. The flows of the result are the
restrictions of the flows that vanish on the deleted edges. -/
theorem exists_minor_isFlow_iff (D : Multigraph F A) (keep : E ↪ A) (deleted : A → Prop) (kept : ∀ e, ¬deleted (keep e)) :
    ∃ (F' : Type) (_ : Fintype F') (D' : Multigraph F' E), ∀ f : E → ℝ,
      D'.IsFlow f ↔ ∃ g, D.IsFlow g ∧ (∀ a, deleted a → g a = 0) ∧ ∀ e, g (keep e) = f e := by
  classical
  let S : Set A := {a | ¬deleted a ∧ ∀ e, keep e ≠ a}
  let π := Quot.mk fun u v => ∃ a ∈ S, D.tail a = u ∧ D.head a = v
  let D' : Multigraph _ E := ⟨fun e => π (D.tail (keep e)), fun e => π (D.head (keep e))⟩
  -- The contracted edges have become loops, so only the kept edges contribute to a boundary.
  have restrict {g : A → ℝ} (zero : ∀ a, deleted a → g a = 0) (v) :
      D'.boundary (fun e => g (keep e)) v = (D.identify π).boundary g v := by
    rw [boundary_eq, boundary_eq, ← sum_subset (subset_univ (univ.map keep)), sum_map]
    · rfl
    · intro a _ ha
      by_cases h : deleted a
      · simp [zero a h]
      · have : π (D.tail a) = π (D.head a) := Quot.sound ⟨a, ⟨h, by simpa using ha⟩, rfl, rfl⟩
        exact sub_eq_zero.2 (if_congr (Eq.congr_left this) rfl rfl)
  refine ⟨_, .ofFinite _, D', fun f => ⟨fun flow => ?_, fun ⟨g, flow, zero, agree⟩ v => ?_⟩⟩
  · obtain ⟨f', zero, rfl⟩ : ∃ f' : A → ℝ, (∀ a, deleted a → f' a = 0) ∧ (fun e => f' (keep e)) = f :=
      ⟨Function.extend keep f 0, fun a ha => Function.extend_apply' _ _ _ fun ⟨e, eq⟩ => kept e (eq ▸ ha),
        funext (keep.injective.extend_apply _ _)⟩
    obtain ⟨g, flow, agree⟩ := D.exists_flow_of_contract S fun v => (restrict zero v).symm.trans (flow v)
    exact ⟨g, flow, fun a ha => (agree a fun h => h.1 ha).trans (zero a ha), fun e => agree _ fun h => h.2 e rfl⟩
  · rw [← funext agree, restrict zero, boundary_identify]
    exact sum_eq_zero fun v _ => flow v

/-- **A minor of a graph with a dual has a dual.** -/
theorem HasDual.minor {H : Multigraph V E} {G : Multigraph W A} (h : G.HasDual) (M : Minor H G) (loopless : H.IsLoopless) :
    H.HasDual := by
  obtain ⟨F, _, D, dual⟩ := h
  obtain ⟨F', finite, D', flows⟩ := D.exists_minor_isFlow_iff M.edge M.Contracts (M.not_contracts_edge loopless)
  exact ⟨F', finite, D', fun f => by simp only [flows, M.isTension_iff, dual _]⟩

end CircularFlows.Multigraph
