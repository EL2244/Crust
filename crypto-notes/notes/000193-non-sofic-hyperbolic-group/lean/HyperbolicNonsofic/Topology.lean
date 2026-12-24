import HyperbolicNonsofic.Curvature.SimplicialCover
import HyperbolicNonsofic.Topology.Covers
import HyperbolicNonsofic.Topology.Dismantling

/-!
# Proposition 3.4: the universal cover is contractible

The cover that `Curvature` builds can be dismantled along its tree of straight paths, so its space is contractible. The
presented group acts on that space by deck transformations, and is therefore the fundamental group.
-/

noncomputable section

namespace HyperbolicNonsofic.TriangleComplex

open AbstractSimplicialComplex Finset

variable {V : Type} {Y : TriangleComplex V} {o v w : V}

/-! ## Dismantling the cover

Each vertex slides to its parent, from the top down. A horizontal edge spans a triangle with the parent of its first
vertex, so that vertex must slide before the other. The only difficulty is to put the vertices of each height in such an
order, and `run` does this. -/

namespace Combing

variable (C : Y.Combing o)

/-- The height of a vertex is its distance from the base point. -/
local notation "height" => Y.graph.dist o

theorem height_parent_lt (h : v ≠ o) : height (C.parent v) < height v :=
  C.height_parent v ▸ Nat.sub_one_lt (C.connected.pos_dist_of_ne h.symm).ne'

open Classical in
/-- For how many steps the tree leads down from `v` against the orientation of the edges. -/
def run {V : Type} {Y : TriangleComplex V} {o : V} (C : Y.Combing o) (v : V) : ℕ :=
  if _h : v ≠ o ∧ Y.Arc (C.parent v) v then run C (C.parent v) + 1 else 0
termination_by Y.graph.dist o v
decreasing_by exact C.height_parent_lt _h.1

theorem run_le_height (v : V) : C.run v ≤ height v := by
  fun_induction run with
  | case1 v h ih => exact ih.trans_lt (C.height_parent_lt h.1)
  | case2 => exact Nat.zero_le _

/-- The run decreases along a horizontal edge, because it does so along the edge beneath. -/
theorem run_lt (arc : Y.Arc v w) (level : height w = height v) : C.run w < C.run v := by
  induction hn : height v using Nat.strong_induction_on generalizing v w with | _ n ih
  obtain ⟨tri, lower⟩ := C.beneath arc level
  rw [run.eq_1 C v, dite_eq_left ⟨by rintro rfl; simp at lower, tri.arc₁₂⟩, run.eq_1 C w]
  split_ifs with h
  · exact Nat.succ_lt_succ <| ih _ (by omega)
      (C.between_parents arc level fun e => h.2.asymm (e ▸ tri.arc₃₁)).arc₃₁ (by simp [C.height_parent, level]) rfl
  · exact Nat.succ_pos _

/-- Vertices are ranked by height, and those of the same height by their runs. -/
def rank (v : V) : ℕ := height v ^ 2 + C.run v

theorem rank_lt_of_height_lt (h : height w < height v) : C.rank w < C.rank v := by
  unfold rank
  nlinarith [C.run_le_height w]

theorem rank_lt_of_arc (arc : Y.Arc v w) (le : height w ≤ height v) : C.rank w < C.rank v :=
  le.lt_or_eq.elim C.rank_lt_of_height_lt fun level => by simpa [rank, level] using C.run_lt arc level

/-- Neighbours have different ranks. -/
theorem eq_of_rank_eq (near : Y.Near v w) (e : C.rank v = C.rank w) : v = w := by
  have ne {v w} (arc : Y.Arc v w) : C.rank v ≠ C.rank w :=
    (lt_or_ge (height v) (height w)).elim (C.rank_lt_of_height_lt · |>.ne) (C.rank_lt_of_arc arc · |>.ne')
  exact near.resolve_right fun adj => adj.elim (ne · e) (ne · e.symm)

/-- A face spans a face with the parent of its top vertex `v`. An edge of it that ends at `v` goes upwards, and so comes
from the parent. An edge that starts at `v` does not, and so leads to the parent or spans a triangle with it. -/
theorem insert_parent_mem_faces [DecidableEq V] {s : Finset V} (hs : s ∈ Y.toSimplicial.faces) (hv : v ∈ s)
    (high : v ≠ o) (top : ∀ w ∈ s, C.rank w ≤ C.rank v) : insert (C.parent v) s ∈ Y.toSimplicial.faces := by
  obtain ⟨a, b, tri, sub⟩ := exists_tri_of_mem_face hs hv
  by_cases mem : C.parent v ∈ s
  · rwa [insert_eq_of_mem mem]
  have hb : b ∉ s := fun hb =>
    have up : height b < height v := not_le.1 fun le => (top b hb).not_gt (C.rank_lt_of_arc tri.arc₃₁ le)
    mem (C.parent_eq tri.arc₃₁ up ▸ hb)
  by_cases ha : a ∈ s
  · have down : height a ≤ height v := not_lt.1 fun lt => (top a ha).not_gt (C.rank_lt_of_height_lt lt)
    exact (C.tri_parent tri.arc₁₂ down fun e => mem (e ▸ ha)).insert_mem_faces (by grind)
  · obtain ⟨_, h⟩ | ⟨_, h⟩ := C.adj_parent high <;> exact h.insert_mem_faces (by grind)

/-- A complex that is combed can be dismantled. -/
def dismantling [DecidableEq V] : Y.toSimplicial.Dismantling where
  root := o
  parent := C.parent
  rank := C.rank
  rank_parent h := C.rank_lt_of_height_lt (C.height_parent_lt h)
  exists_top s hs ne := by
    obtain ⟨v, hv, top⟩ := exists_max_image s C.rank hs.1
    have high : v ≠ o := by
      rintro rfl
      refine ne (eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => by_contra fun ne => (top w hw).not_gt ?_⟩)
      exact C.rank_lt_of_height_lt (SimpleGraph.dist_self.trans_lt (C.connected.pos_dist_of_ne (Ne.symm ne)))
    exact ⟨v, hv, high, C.insert_parent_mem_faces hs hv high top,
      fun w hw ne => (top w hw).lt_of_ne (mt (C.eq_of_rank_eq (near_of_mem_face hs hw hv)) ne)⟩

end Combing

/-! ## The deck transformations -/

namespace Presentation

variable {Λ : Type} [Group Λ] [DecidableEq V] [DecidableEq Λ] {T : SimpleGraph V} (P : Y.Presentation T Λ)

/-- **The universal cover is contractible.** -/
theorem contractibleSpace_cover [Fintype V] (curved : Y.NegativelyCurved) :
    ContractibleSpace P.cover.toSimplicial.realization := by
  obtain ⟨o⟩ := P.connected_cover.nonempty
  obtain ⟨C⟩ := P.simplyConnected_cover.nonempty_combing (P.negativelyCurved_cover curved).nonpositive o
  exact C.dismantling.contractibleSpace fun _ =>
    .of_finite_image (f := Prod.fst) (Set.toFinite _) fun _ hb _ hc => P.isCover.eq_of_pair_mem hb hc

theorem shift_mem_realization (l : Λ) (q : P.cover.toSimplicial.realization) :
    (fun a => q.1 (a.1, l⁻¹ * a.2)) ∈ P.cover.toSimplicial.realization := by
  obtain ⟨s, ⟨nonempty, a, b, c, tri, sub⟩, hq⟩ := mem_realization.1 q.2
  let shift (a : V × Λ) := (a.1, l * a.2)
  have zero := (mem_simplex.1 hq).2.2
  have face : s.image shift ∈ P.cover.toSimplicial.faces := ⟨nonempty.image _, shift a, shift b, shift c,
    by simpa [cover, shift, mul_assoc] using tri, by simpa using image_subset_image (f := shift) sub⟩
  exact simplex_subset face <| (mem_simplex_congr (fun _ _ _ _ => by simp [shift, Prod.ext_iff]) (by simp [shift]) zero
    fun w hw => zero _ fun mem => hw (mem_image.2 ⟨_, mem, by simp [shift]⟩)).1 hq

/-- An element `l` carries the weights of a point from each sheet `j` to the sheet `l * j`. -/
instance : MulAction Λ P.cover.toSimplicial.realization where
  smul l q := ⟨_, P.shift_mem_realization l q⟩
  one_smul q := Subtype.ext (funext fun _ => congrArg q.1 (by simp))
  mul_smul _ _ q := Subtype.ext (funext fun _ => congrArg q.1 (by simp [mul_assoc]))

theorem weight_smul (l : Λ) (q : P.cover.toSimplicial.realization) (a : V × Λ) :
    (l • q).1 a = q.1 (a.1, l⁻¹ * a.2) := rfl

/-- The space of the complex is the quotient of the space of the cover by `Λ`, which moves each open star off itself. -/
theorem isQuotientCoveringMap : IsQuotientCoveringMap P.isCover.map Λ where
  toIsQuotientMap := P.isCover.isOpenMap_map.isQuotientMap P.isCover.continuous_map fun x =>
    let ⟨v, hv⟩ := exists_weight_ne_zero x
    (P.isCover.exists_map_eq (a := (v, 1)) hv).imp fun _ => And.right
  continuous_const_smul _ := (continuous_pi fun _ => continuous_weight _).subtype_mk _
  apply_eq_iff_mem_orbit {q q'} := by
    have invariant (l : Λ) : P.isCover.map (l • q') = P.isCover.map q' := Subtype.ext <| funext fun v =>
      finsum_comp_equiv ((Equiv.refl V).prodCongr (.mulLeft l⁻¹)) (f := fun w => if w.1 = v then q'.1 w else 0)
    refine ⟨fun e => ?_, fun ⟨l, e⟩ => e ▸ invariant l⟩
    obtain ⟨v, hv⟩ := exists_weight_ne_zero (P.isCover.map q)
    obtain ⟨⟨_, j⟩, rfl, hj⟩ := exists_of_push_ne_zero hv
    rw [e] at hv
    obtain ⟨⟨v, k⟩, ⟨⟩, hk⟩ := exists_of_push_ne_zero hv
    exact ⟨j * k⁻¹, P.isCover.eq_of_map_eq (by simpa [weight_smul]) hj ((invariant _).trans e.symm)⟩
  disjoint q := by
    obtain ⟨a, ha⟩ := exists_weight_ne_zero q
    refine ⟨_, eventually_weight_ne_zero ha, ?_⟩
    rintro l ⟨_, ⟨q, ha, rfl⟩, moved : q.1 (a.1, l⁻¹ * a.2) ≠ 0⟩
    simpa [Prod.ext_iff] using
      P.isCover.eq_of_pair_mem (pair_mem_of_weight_ne_zero q ha moved) (pair_mem_of_weight_ne_zero q ha ha) rfl

include P in
/-- **The presented group is the fundamental group**, at any base point. -/
theorem nonempty_mulEquiv_fundamentalGroup [Fintype V] (curved : Y.NegativelyCurved) (x : Y.toSimplicial.realization) :
    Nonempty (Λ ≃* FundamentalGroup Y.toSimplicial.realization x) := by
  have := P.contractibleSpace_cover curved
  obtain ⟨q, hq⟩ := P.isQuotientCoveringMap.surjective x
  exact ⟨(MulEquiv.inv' Λ).trans (P.isQuotientCoveringMap.fundamentalGroupEquiv ⟨q, hq⟩).symm⟩

end Presentation

end HyperbolicNonsofic.TriangleComplex
