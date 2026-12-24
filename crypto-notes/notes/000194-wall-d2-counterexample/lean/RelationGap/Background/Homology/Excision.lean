import RelationGap.Background.Homology.HomotopyInvariance
import RelationGap.Background.Homology.Subdivision
import RelationGap.Background.Cells.Attachment

/-!
# Excision for attached cells

If B is A with cells attached, then H(B, A) is the direct sum of copies of H(disc, sphere), one for each cell.

Cover B by the open cells and by a *collar*, which consists of A and the outer halves of the cells. A chain that is small
for this cover splits into a chain in the collar and chains in the discs. Pushing the cells outwards then takes the collar
into A.
-/

noncomputable section

open Set Filter Topology
open Finsupp (single)

namespace RelationGap

variable {X J : Type} [TopologicalSpace X] {k n : ℕ} {A B : Set X} {Φ : J → C(Disc n, X)}

namespace Disc

variable (n) in
/-- The outer half of the disc. -/
def rim : Set (Disc n) := {x | 1 / 2 < ‖x.1‖}

theorem isOpen_compl_sphere : IsOpen (sphere n)ᶜ := isClosed_sphere.isOpen_compl

variable (n) in
/-- The cover of the disc by its rim and its interior. -/
def cover (b : Bool) : Set (Disc n) := bif b then rim n else (sphere n)ᶜ

theorem cover_mem_nhds (x : Disc n) : ∃ b, cover n b ∈ 𝓝 x := by
  by_cases hx : ‖x.1‖ = 1
  · exact ⟨true, (isOpen_lt continuous_const (by fun_prop) : IsOpen (rim n)).mem_nhds (by norm_num [rim, hx])⟩
  · exact ⟨false, isOpen_compl_sphere.mem_nhds hx⟩

theorem expand_rim : ∀ x ∈ rim n, expand.curry 1 x ∈ sphere n := fun _ h => expand_one_mem_sphere (le_of_lt h)

end Disc

/-- Everything but the inner halves of the cells. -/
def collar (Φ : J → C(Disc n, X)) : Set X := {b | ∀ j x, Φ j x = b → x ∈ Disc.rim n}

/-- The cover by the collar and the open cells. -/
def cellCover (Φ : J → C(Disc n, X)) : Option J → Set X
  | none => collar Φ
  | some j => Φ j '' (Disc.sphere n)ᶜ

namespace Attachment

/-! ## When B is the whole space -/

section Whole

variable (h : Attachment A univ Φ)
include h

theorem subset_collar : A ⊆ collar Φ := by
  rintro _ ha j x rfl
  have : ‖x.1‖ = 1 := h.cell_mem_iff.1 ha
  norm_num [Disc.rim, this]

theorem isOpen_image (j : J) {V : Set (Disc n)} (hV : IsOpen V) (hS : V ⊆ (Disc.sphere n)ᶜ) : IsOpen (Φ j '' V) :=
  isOpen_iff_mem_nhds.2 fun b hb => nhdsWithin_univ b ▸ h.openIn_image j hV hS b trivial hb

theorem cellCover_mem_nhds (b : X) : ∃ i, cellCover Φ i ∈ 𝓝 b := by
  by_cases hb : b ∈ A
  · exact ⟨none, nhdsWithin_univ b ▸ h.openIn_collar b trivial (h.subset_collar hb)⟩
  · obtain ⟨j, x, rfl⟩ := (h.mem_iff.1 (mem_univ b)).resolve_left hb
    exact ⟨some j, (h.isOpen_image j Disc.isOpen_compl_sphere subset_rfl).mem_nhds ⟨x, mt h.cell_mem_iff.2 hb, rfl⟩⟩

/-- A simplex in an open cell comes from the open disc. -/
theorem exists_simplex {j : J} {σ : C(Δ k, X)} (hσ : ∀ x, σ x ∈ Φ j '' (Disc.sphere n)ᶜ) :
    ∃ τ : C(Δ k, Disc n), (∀ x, τ x ∉ Disc.sphere n) ∧ (Φ j).comp τ = σ := by
  choose τ hτ hστ using hσ
  refine ⟨⟨τ, continuous_def.2 fun V hV => ?_⟩, hτ, ContinuousMap.ext hστ⟩
  have : τ ⁻¹' V = σ ⁻¹' (Φ j '' (V ∩ (Disc.sphere n)ᶜ)) := Set.ext fun x =>
    ⟨fun hx => ⟨τ x, ⟨hx, hτ x⟩, hστ x⟩, fun ⟨y, hy, e⟩ =>
      show τ x ∈ V from (h.injective hy.2 (e.trans (hστ x).symm)).2 ▸ hy.1⟩
  exact this ▸ (h.isOpen_image j (hV.inter Disc.isOpen_compl_sphere) inter_subset_right).preimage σ.continuous

/-- A small chain is a sum of chains from finitely many open discs and a chain in the collar. -/
theorem split_small {z : Chain X k} (hz : z ∈ smallChains (cellCover Φ) k) (s : Finset J) :
    ∃ t ⊇ s, ∃ y : J → Chain (Disc n) k, (∀ j, y j ∈ chainsIn (Disc.sphere n)ᶜ k) ∧
      z - ∑ j ∈ t, Chain.map (Φ j) (y j) ∈ chainsIn (collar Φ) k := by
  classical
  let fromDiscs := Finsupp.lsum ℤ fun j => Chain.map (Φ j) ∘ₗ (chainsIn (Disc.sphere n)ᶜ k).subtype
  have : z ∈ chainsIn (collar Φ) k ⊔ LinearMap.range fromDiscs := by
    refine apply_mem_of_spanned .id hz ?_
    rintro σ ⟨_ | j, hσ⟩
    · exact Submodule.mem_sup_left (single_mem_chainsIn hσ)
    · obtain ⟨τ, hτ, rfl⟩ := h.exists_simplex hσ
      exact Submodule.mem_sup_right ⟨single j ⟨single τ 1, single_mem_chainsIn hτ⟩, by simp [fromDiscs]⟩
  obtain ⟨a, ha, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 this
  refine ⟨s ∪ y.support, Finset.subset_union_left, fun j => y j, fun j => (y j).2, ?_⟩
  rwa [show fromDiscs y = ∑ j ∈ s ∪ y.support, Chain.map (Φ j) (y j) from
    Finsupp.sum_of_support_subset y Finset.subset_union_right _ fun _ _ => map_zero _, add_sub_cancel_right]

/-- Simplices that reach the inner half of a cell cannot be cancelled from outside that cell. -/
theorem mem_rim_of_sum {s : Finset J} {y : J → Chain (Disc n) k}
    (hsum : ∑ i ∈ s, Chain.map (Φ i) (y i) ∈ chainsIn (collar Φ) k) {j : J} (hj : j ∈ s)
    (hsmall : y j ∈ smallChains (Disc.cover n) k) : y j ∈ chainsIn (Disc.rim n) k := by
  refine mem_spanned.2 fun τ hτ => ?_
  obtain ⟨_ | _, hin⟩ := mem_spanned.1 hsmall τ hτ
  case true => exact hin
  have unique {i : J} {τ' : C(Δ k, Disc n)} (e : (Φ j).comp τ = (Φ i).comp τ') : j = i ∧ τ = τ' :=
    have := fun x => h.injective (hin x) (DFunLike.congr_fun e x)
    ⟨(this (vertex 0)).1, ContinuousMap.ext fun x => (this x).2⟩
  have own : Chain.map (Φ j) (y j) ((Φ j).comp τ) = y j τ := by
    classical
    have same (τ' : C(Δ k, Disc n)) : (Φ j).comp τ' = (Φ j).comp τ ↔ τ' = τ := ⟨fun e => (unique e.symm).2.symm, congrArg _⟩
    induction y j using Finsupp.induction_linear <;> simp [*, Finsupp.single_apply]
  have others (i : J) (hi : i ≠ j) : Chain.map (Φ i) (y i) ((Φ j).comp τ) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, e⟩ => hi (unique e.symm).1.symm
  refine fun x => mem_spanned.1 hsum ((Φ j).comp τ) ?_ x j _ rfl
  rwa [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem j hj fun i _ => others i, own]

private theorem exists_discCycles_univ {z : Chain X k} (hz : z ∈ relCycles univ A k) :
    ∃ (s : Finset J) (c : J → Chain (Disc n) k), (∀ j ∈ s, c j ∈ relCycles univ (Disc.sphere n) k) ∧
      z - ∑ j ∈ s, Chain.map (Φ j) (c j) ∈ relBoundaries univ A k := by
  obtain ⟨l, hl⟩ := (eventually_small h.cellCover_mem_nhds z).exists
  obtain ⟨s, -, y, hy, hrest⟩ := h.split_small hl ∅
  have hz' := subdivide_mem_relCycles l hz
  refine ⟨s, fun j => Chain.map (Disc.expand.curry 1) (y j), fun j hj => ?_, ?_⟩
  · refine map_mem_relCycles (B := univ) (fun _ _ => mem_univ _) Disc.expand_rim ?_
    cases k
    · simp [relCycles]
    refine mem_relCycles_succ.2 ⟨by simp, h.mem_rim_of_sum (y := fun j => boundary (y j)) ?_ hj
      (spanned_mono (fun _ hσ => ⟨false, hσ⟩) (boundary_mem_chainsIn (hy j)))⟩
    simpa [boundary_map] using
      sub_mem (chainsIn_mono h.subset_collar (mem_relCycles_succ.1 hz').2) (boundary_mem_chainsIn hrest)
  obtain ⟨H, hH, hA, hΦ⟩ := h.exists_push
  let push : C(I × X, X) := ⟨H, continuousOn_univ.1 (by simpa using hH)⟩
  have start (b : X) : H (0, b) = b := by
    obtain ha | ⟨j, x, rfl⟩ := h.mem_iff.1 (mem_univ b)
    exacts [hA 0 b ha, by rw [hΦ, Disc.expand_zero]]
  have cells (j : J) : (push.curry 1).comp (Φ j) = (Φ j).comp (Disc.expand.curry 1) := ContinuousMap.ext (hΦ 1 j)
  have into : ∀ b ∈ collar Φ, H (1, b) ∈ A := fun b hb => by
    obtain ha | ⟨j, x, rfl⟩ := h.mem_iff.1 (mem_univ b)
    · rwa [hA 1 b ha]
    · exact hΦ 1 j x ▸ h.cell_mem_iff.2 (Disc.expand_rim x (hb j x rfl))
  have pushed := homotopy_invariance (f := .id X) (g := push.curry 1) (A' := A) push (fun b => ⟨start b, rfl⟩)
    (fun _ _ _ => mem_univ _) (fun t a ha => show H _ ∈ A by rwa [hA t a ha]) hz'
  have rest := chainsIn_le_relBoundaries (B := univ) (map_mem_chainsIn (f := push.curry 1) into hrest)
  simp only [map_sub, map_sum, Chain.map_map, cells, Chain.map_id] at pushed rest ⊢
  exact mem_of_rearrange (sub_mem (sub_mem rest pushed) (subdivide_homologous l hz))

private theorem discCycle_bounds_univ {s : Finset J} {c : J → Chain (Disc n) k} (hs : ∀ i ∉ s, c i = 0)
    (hsum : ∑ i ∈ s, Chain.map (Φ i) (c i) ∈ relBoundaries univ A k) {j : J} (hj : j ∈ s)
    (hc : c j ∈ relCycles univ (Disc.sphere n) k) : c j ∈ relBoundaries univ (Disc.sphere n) k := by
  obtain ⟨w, -, hw⟩ := mem_relBoundaries.1 hsum
  obtain ⟨l, hl, hcl⟩ :=
    ((eventually_small h.cellCover_mem_nhds w).and (eventually_small Disc.cover_mem_nhds (c j))).exists
  obtain ⟨t, hst, y, hy, hrest⟩ := h.split_small hl s
  rw [Finset.sum_subset hst fun i _ hi => by rw [hs i hi, map_zero]] at hw
  have hrim : subdivide l (c j) - boundary (y j) ∈ chainsIn (Disc.rim n) k := by
    refine h.mem_rim_of_sum (y := fun i => subdivide l (c i) - boundary (y i)) ?_ (hst hj)
      (sub_mem hcl (spanned_mono (fun _ hσ => ⟨false, hσ⟩) (boundary_mem_chainsIn (hy j))))
    simpa [boundary_map, boundary_subdivide, map_subdivide] using
      add_mem (chainsIn_mono h.subset_collar (subdivide_mem_chainsIn l hw)) (boundary_mem_chainsIn hrest)
  have bounds := map_mem_relBoundaries (B := univ) (fun _ _ => mem_univ _) Disc.expand_rim
    (mem_relBoundaries.2 ⟨y j, by simp, hrim⟩)
  have pushed := homotopy_invariance (f := .id _) (g := Disc.expand.curry 1) (A' := Disc.sphere n) Disc.expand
    (fun x => ⟨Disc.expand_zero x, rfl⟩) (fun _ _ _ => mem_univ _) (fun t x hx => by rwa [Disc.expand_of_mem_sphere t hx])
    (subdivide_mem_relCycles l hc)
  rw [Chain.map_id] at pushed
  exact mem_of_rearrange (sub_mem (sub_mem bounds pushed) (subdivide_homologous l hc))

end Whole

/-! ## When B is a subspace -/

variable (B) in
private abbrev inclusion : C(B, X) := .restrict B (.id X)

private theorem exists_map_inclusion {z : Chain X k} (hz : z ∈ chainsIn B k) : ∃ z', Chain.map (inclusion B) z' = z :=
  apply_mem_of_spanned .id (S := LinearMap.range (Chain.map (inclusion B))) hz fun σ hσ =>
    ⟨single ⟨fun x => ⟨σ x, hσ x⟩, σ.continuous.subtype_mk _⟩ 1, Chain.map_single _ _ _⟩

private theorem mem_of_map_inclusion {z : Chain B k} (hz : Chain.map (inclusion B) z ∈ chainsIn A k) :
    z ∈ chainsIn (Subtype.val ⁻¹' A) k := by
  have injective : Function.Injective ((inclusion B).comp (α := Δ k)) := fun _ _ e =>
    ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun e x)
  exact mem_spanned.2 fun σ hσ =>
    mem_spanned.1 hz ((inclusion B).comp σ) ((Finsupp.mapDomain_apply_of_injective injective z σ).trans_ne hσ)

/-- Every relative cycle is homologous to a sum of relative cycles of the discs. -/
theorem exists_discCycles (h : Attachment A B Φ) {z : Chain X k} (hz : z ∈ relCycles B A k) :
    ∃ (s : Finset J) (c : J → Chain (Disc n) k), (∀ j ∈ s, c j ∈ relCycles univ (Disc.sphere n) k) ∧
      z - ∑ j ∈ s, Chain.map (Φ j) (c j) ∈ relBoundaries B A k := by
  obtain ⟨z, rfl⟩ := exists_map_inclusion (relCycles_le_chainsIn hz)
  obtain ⟨s, c, hc, hs⟩ := exists_discCycles_univ h.restrict (z := z) <| by
    cases k
    · simp [relCycles]
    · exact mem_relCycles_succ.2 ⟨by simp, mem_of_map_inclusion (boundary_map (inclusion B) z ▸ hz.2)⟩
  have := map_mem_relBoundaries (f := inclusion B) (B' := B) (A' := A) (fun b _ => b.2) (fun _ ha => ha) hs
  simp only [map_sub, map_sum, Chain.map_map] at this
  exact ⟨s, c, hc, this⟩

/-- If such a sum bounds, then each of its terms bounds in its own disc. -/
theorem discCycle_bounds (h : Attachment A B Φ) {s : Finset J} {c : J → Chain (Disc n) k} (hs : ∀ i ∉ s, c i = 0)
    (hsum : ∑ i ∈ s, Chain.map (Φ i) (c i) ∈ relBoundaries B A k) {j : J} (hj : j ∈ s)
    (hc : c j ∈ relCycles univ (Disc.sphere n) k) : c j ∈ relBoundaries univ (Disc.sphere n) k := by
  obtain ⟨w, hwB, hw⟩ := mem_relBoundaries.1 hsum
  obtain ⟨w, rfl⟩ := exists_map_inclusion hwB
  refine discCycle_bounds_univ h.restrict hs (mem_relBoundaries.2 ⟨w, by simp, mem_of_map_inclusion ?_⟩) hj hc
  simp only [map_sub, map_sum, Chain.map_map, ← boundary_map]
  exact hw

end Attachment

end RelationGap
