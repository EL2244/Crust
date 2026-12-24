import RelationGap.Background.Homology.Excision

/-!
# The homology of attached cells

If B is A with n-cells attached, then Hₖ(B, A) is zero for k ≠ n, and Hₙ(B, A) is free on the cells. This is Lemma 2.34(a)
of Hatcher's *Algebraic Topology*, on which cellular homology rests.

By excision it is enough to treat one disc, and that is done by induction on n. The cube retracts onto the box, which is
its boundary less one face, so Hₖ₊₁(cube, sphere) ≅ Hₖ(sphere, box); and the sphere is the box with one cell attached, its
lid.
-/

noncomputable section

open Set
open Finsupp (single)

namespace RelationGap

variable {X J : Type} [TopologicalSpace X] {k n : ℕ} {A B : Set X} {Φ : J → C(Disc n, X)} {c : Chain (Disc n) n}

/-- The class of the chain `c` freely generates Hₙ(disc, sphere). -/
structure IsFundamental (c : Chain (Disc n) n) : Prop where
  mem : c ∈ relCycles univ (Disc.sphere n) n
  generates : ∀ z ∈ relCycles univ (Disc.sphere n) n, ∃ m : ℤ, z - m • c ∈ relBoundaries univ (Disc.sphere n) n
  free (m : ℤ) : m • c ∈ relBoundaries univ (Disc.sphere n) n → m = 0

/-- A combination of cells, as a singular chain: each cell stands for its image of `c`. -/
def cellChain (Φ : J → C(Disc n, X)) (c : Chain (Disc n) n) : (J →₀ ℤ) →ₗ[ℤ] Chain X n :=
  Finsupp.linearCombination ℤ fun j => Chain.map (Φ j) c

@[simp] theorem cellChain_single (j : J) (m : ℤ) : cellChain Φ c (single j m) = m • Chain.map (Φ j) c :=
  Finsupp.linearCombination_single ..

/-! ## From one disc to many cells -/

namespace Attachment

theorem map_relBoundary (h : Attachment A B Φ) (j : J) {z : Chain (Disc n) k}
    (hz : z ∈ relBoundaries univ (Disc.sphere n) k) : Chain.map (Φ j) z ∈ relBoundaries B A k :=
  map_mem_relBoundaries (fun x _ => h.cell_mem j x) (fun _ => h.cell_mem_iff.2) hz

theorem cellChain_mem (h : Attachment A B Φ) (hc : IsFundamental c) (m : J →₀ ℤ) : cellChain Φ c m ∈ relCycles B A n :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (m j) <|
    map_mem_relCycles (fun x _ => h.cell_mem j x) (fun _ => h.cell_mem_iff.2) hc.mem

/-- The cells generate Hₙ(B, A). -/
theorem exists_cellChain (h : Attachment A B Φ) (hc : IsFundamental c) {z : Chain X n} (hz : z ∈ relCycles B A n) :
    ∃ m, z - cellChain Φ c m ∈ relBoundaries B A n := by
  obtain ⟨s, y, hy, hs⟩ := h.exists_discCycles hz
  choose m hm using fun j : s => hc.generates _ (hy j j.2)
  refine ⟨∑ j : s, single j.1 (m j), ?_⟩
  rw [← Finset.sum_coe_sort] at hs
  simpa using add_mem hs (Submodule.sum_mem _ fun (j : s) (_ : j ∈ Finset.univ) => h.map_relBoundary j (hm j))

/-- The cells are independent in Hₙ(B, A). -/
theorem eq_zero_of_cellChain (h : Attachment A B Φ) (hc : IsFundamental c) {m : J →₀ ℤ}
    (hm : cellChain Φ c m ∈ relBoundaries B A n) : m = 0 := by
  ext j
  by_contra hj
  refine hj (hc.free _ (h.discCycle_bounds (s := m.support) (c := fun j => m j • c) (by simp +contextual) ?_
    (Finsupp.mem_support_iff.2 hj) (Submodule.smul_mem _ _ hc.mem)))
  simp only [map_smul]
  exact hm

private theorem homologyVanishes_of_disc (h : Attachment A B Φ) (hk : HomologyVanishes univ (Disc.sphere n) k) :
    HomologyVanishes B A k := by
  intro z hz
  obtain ⟨s, y, hy, hs⟩ := h.exists_discCycles hz
  simpa using add_mem hs (Submodule.sum_mem _ fun j hj => h.map_relBoundary j (hk (hy j hj)))

end Attachment

/-! ## One disc -/

namespace Disc

private theorem box_subset : box n ⊆ sphere (n + 1) := (attachment_lid n).subset

theorem homologyVanishes_box : HomologyVanishes univ (box n) k := by
  intro z hz
  obtain ⟨r, hr, hfix⟩ := exists_retraction n
  have := homotopy_invariance (f := r) (g := .id _) (A' := box n) { toFun p := lineMap (r p.2) p.2 p.1 } (by simp)
    (fun _ _ _ => mem_univ _) (fun t x hx => by simpa [hfix x hx]) hz
  simpa using add_mem this (chainsIn_le_relBoundaries (map_mem_chainsIn_of_forall hr z))

theorem boundary_mem_relCycles {z : Chain (Disc (n + 1)) (k + 1)} (hz : z ∈ relCycles univ (sphere (n + 1)) (k + 1)) :
    boundary z ∈ relCycles (sphere (n + 1)) (box n) k := by
  cases k
  exacts [hz.2, mem_relCycles_succ.2 ⟨hz.2, by simp⟩]

/-- The boundary map Hₖ₊₁(cube, sphere) → Hₖ(sphere, box) is well defined and injective. -/
theorem bounds_iff {z : Chain (Disc (n + 1)) (k + 1)} :
    z ∈ relBoundaries univ (sphere (n + 1)) (k + 1) ↔ boundary z ∈ relBoundaries (sphere (n + 1)) (box n) k := by
  constructor <;> intro h <;> obtain ⟨y, hy, h⟩ := mem_relBoundaries.1 h
  · exact mem_relBoundaries.2 ⟨_, h, by simp⟩
  · have : z - y ∈ relBoundaries univ (box n) (k + 1) := homologyVanishes_box (mem_relCycles_succ.2 ⟨by simp, by simpa⟩)
    simpa using add_mem (relBoundaries_mono subset_rfl box_subset this) (chainsIn_le_relBoundaries hy)

theorem homologyVanishes (hk : k ≠ n) : HomologyVanishes univ (sphere n) k := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
    intro z hz
    have affine : z ∈ affineChains _ _ := fun σ _ => ⟨0, ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
    rw [← boundary_cone 0 affine (by simpa [sphere_zero] using (mem_relCycles_succ.1 hz).2)]
    exact boundary_mem_relBoundaries (by simp)
  | succ n ih =>
    intro z hz
    cases k with
    | zero => exact relBoundaries_mono subset_rfl box_subset (homologyVanishes_box hz)
    | succ k =>
      exact bounds_iff.2 ((attachment_lid n).homologyVanishes_of_disc (ih (by omega)) (boundary_mem_relCycles hz))

end Disc

theorem isFundamental_point : IsFundamental (single (.const _ 0) 1 : Chain (Disc 0) 0) where
  mem := by simp [relCycles]
  generates z _ := ⟨augmentation z, by
    rw [← boundary_cone_zero 0 (z := z - _) (by simp)]
    exact boundary_mem_relBoundaries (by simp)⟩
  free m h := by
    rw [Disc.sphere_zero, relBoundaries_univ_empty] at h
    obtain ⟨y, hy⟩ := h
    simpa using congrArg augmentation hy.symm

/-- A chain in the cube is fundamental if its boundary, apart from the box, is a fundamental chain of the lid. -/
theorem IsFundamental.succ (hc : IsFundamental c) {c' : Chain (Disc (n + 1)) (n + 1)}
    (h : boundary c' - Chain.map Disc.lid c ∈ chainsIn (Disc.box n) n) : IsFundamental c' := by
  have lid := Disc.attachment_lid n
  have multiple (m : ℤ) : boundary (m • c') - cellChain (fun _ : Unit => Disc.lid) c (single () m) ∈
      relBoundaries (Disc.sphere (n + 1)) (Disc.box n) n := by
    simpa [smul_sub] using chainsIn_le_relBoundaries (Submodule.smul_mem _ m h)
  refine ⟨mem_relCycles_succ.2 ⟨by simp, ?_⟩, fun z hz => ?_, fun m hm => ?_⟩
  · simpa using add_mem (chainsIn_mono lid.subset h) (map_mem_chainsIn_of_forall (lid.cell_mem ()) c)
  · obtain ⟨m, hm⟩ := lid.exists_cellChain hc (Disc.boundary_mem_relCycles hz)
    rw [Finsupp.unique_single m] at hm
    exact ⟨m (), Disc.bounds_iff.2 (by simpa only [sub_sub_sub_cancel_right, map_sub] using sub_mem hm (multiple (m ())))⟩
  · have := sub_mem (Disc.bounds_iff.1 hm) (multiple m)
    rw [sub_sub_cancel] at this
    simpa using lid.eq_zero_of_cellChain hc this

theorem IsFundamental.exists_succ (hc : IsFundamental c) :
    ∃ c', IsFundamental c' ∧ boundary c' - Chain.map Disc.lid c ∈ chainsIn (Disc.box n) n := by
  obtain ⟨c', -, h⟩ := mem_relBoundaries.1 <| Disc.homologyVanishes_box <|
    map_mem_relCycles (f := Disc.lid) (fun _ _ => mem_univ _) (fun _ => Disc.lid_mem_box.2) hc.mem
  have h' := neg_sub _ (boundary c') ▸ neg_mem h
  exact ⟨c', hc.succ h', h'⟩

theorem exists_isFundamental (n : ℕ) : ∃ c : Chain (Disc n) n, IsFundamental c := by
  induction n with
  | zero => exact ⟨_, isFundamental_point⟩
  | succ n ih => exact ih.choose_spec.exists_succ.imp fun _ h => h.1

theorem isFundamental_interval : IsFundamental (single (Disc.along (.id _)) 1) := by
  refine isFundamental_point.succ ?_
  have right : Disc.lid.comp (.const (Δ 0) 0) = .const _ Disc.right := ContinuousMap.ext fun _ => Disc.lid_eq_right _
  rw [Disc.along, boundary_edge, Chain.map_single, right, ContinuousMap.id_apply, sub_sub_cancel_left]
  exact neg_mem (single_mem_chainsIn fun _ => Disc.left_mem_box)

/-- Any chain that is bounded by the four sides of the square is fundamental. -/
theorem isFundamental_square {c : Chain (Disc 2) 2} (h : boundary c = ∑ i, single (Disc.side (.id _) i) 1) :
    IsFundamental c := by
  refine isFundamental_interval.succ ?_
  have lid : Disc.lid.comp (Disc.along (.id _)) = Disc.side (.id _) 0 := (Disc.side_zero (.id _)).symm
  rw [h, Fin.sum_univ_succ, Chain.map_single, lid, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i _ => single_mem_chainsIn (Disc.side_mem_box i.succ_ne_zero)

/-- Attaching n-cells gives relative homology in degree n only. -/
theorem Attachment.homologyVanishes (h : Attachment A B Φ) (hk : k ≠ n) : HomologyVanishes B A k :=
  h.homologyVanishes_of_disc (Disc.homologyVanishes hk)

end RelationGap
