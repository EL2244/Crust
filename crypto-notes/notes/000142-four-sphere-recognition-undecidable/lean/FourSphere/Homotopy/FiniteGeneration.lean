import FourSphere.Homotopy.Marking
import FourSphere.Semilinear.Cells

/-!
# The fundamental group of a semilinear set is finitely generated

The set is a union of finitely many convex cells, and the open star of each cell is simply connected. A path is a
product of paths within stars, and passing from one star to another in a given cell always contributes the same element.
-/
namespace FourSphere

open Set

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [Group G] {X : Set E}

theorem Marking.fg (m : Marking X G) (h : IsSemilinear X) : Group.FG G := by
  classical
  obtain ⟨L, cells⟩ := h.exists_cells
  obtain ⟨P, inX, represents, -⟩ := exists_representatives L X
  choose! rep inP inCell using represents
  let star (p : E) : Set E := {y | p ∈ closedCell L y} ∩ X
  have isOpen (p : P) : IsOpenIn (star p) X :=
    ⟨_, isOpen_iff_eventually.2 fun y hy => (eventually_mem_closedCell L y).mono fun _ hz =>
      closedCell_subset hz hy, rfl⟩
  have saturated {p y} (hy : y ∈ star p) : cell L y ⊆ star p :=
    fun z hz => ⟨closedCell_subset hz.2 hy.1, cells y hy.2 hz⟩
  have simplyConnected (p) (hp : p ∈ P) : IsSimplyConnected (star p) :=
    have centre : p ∈ star p := ⟨mem_closedCell_self, inX p hp⟩
    StarConvex.isSimplyConnected (ne := ⟨p, centre⟩) <| (starConvex_iff_forall_pos centre).2 fun y hy s t hs pos sum => by
      rw [show s • p + t • y = p + t • (y - p) by rw [eq_sub_of_add_eq sum]; module]
      exact saturated hy (line_mem_cell hy.1 pos (by linarith))
  choose! a ha using fun p hp => (simplyConnected p hp).exists_potential (m.restrict inter_subset_right)
  let generators : Finset G := (P ×ˢ P).image fun (p, q) => a q q * (a p q)⁻¹
  let S := Subgroup.closure (generators : Set G)
  have change {p x} (hp : p ∈ P) (hx : x ∈ star p) : a (rep x) x * (a p x)⁻¹ ∈ S := by
    have hq := inP x hx.2
    let s := convex_cell.path ⟨_, mem_cell_self⟩ ⟨_, inCell x hx.2⟩
    have eq := (ha _ hq _ _ (s.mono (saturated ⟨mem_closedCell_self, inX _ hq⟩))).symm.trans
      (ha p hp _ _ (s.mono (saturated (saturated hx (inCell x hx.2).symm))))
    refine Subgroup.subset_closure (Finset.mem_image.2 ⟨(p, rep x), Finset.mem_product.2 ⟨hp, hq⟩, ?_⟩)
    rw [eq_mul_of_inv_mul_eq eq]
    group
  have paths {x y : X} (p : Path x y) : a (rep x) x * m.hol p * (a (rep y) y)⁻¹ ∈ S := by
    refine Path.induction_on_cover isOpen (fun x hx => ⟨⟨_, inP x hx⟩, (inCell x hx).2, hx⟩)
      (P := fun {x y} p => a (rep x) x * m.hol p * (a (rep y) y)⁻¹ ∈ S) (fun i _ _ p mem => ?_) (fun p q hp hq => ?_)
      (fun k hp => ?_) p
    · rw [show m.hol p = _ from ha i i.2 _ _ (p.restrict mem)]
      simpa [mul_assoc] using
        S.mul_mem (change i.2 (p.source_mem mem)) (S.inv_mem (change i.2 (p.target_mem mem)))
    · simpa [m.hol_trans, mul_assoc] using S.mul_mem hp hq
    · rwa [← m.hol_homotopic k]
  refine ⟨generators, eq_top_iff.2 fun g _ => ?_⟩
  obtain ⟨x⟩ := m.nonempty.to_subtype
  obtain ⟨p, hp⟩ := m.surjective x x ((a (rep x) x)⁻¹ * g * a (rep x) x)
  simpa [hp, mul_assoc] using paths p

end FourSphere
