import FourSphere.Triangulation.Barycentric
import FourSphere.Codes

/-!
# An algorithm triangulates compact semilinear sets

It reads the hyperplanes off the formulas, searches for a rational point in each cell, and lists the chains.
-/
noncomputable section

namespace FourSphere

open Complexity Set

variable {α E : Type} [Coded α] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]

theorem exists_represents {L : List Inequality} {N : Set E} (cells : IsUnionOfCells L N) :
    ∃ l : List Formula, Represents L N l.length fun v => Formula.toPoint (l[v]?.getD []) := by
  obtain ⟨P, mem, cover, distinct⟩ := exists_representatives L N
  have name (p : E) : ∃ φ : Formula, φ.toPoint ∈ cell L p := by
    obtain ⟨x, hx, rational⟩ := isSemilinear_cell.exists_isRational ⟨p, mem_cell_self (L := L)⟩
    exact rational.exists_formula.imp fun _ e => by rwa [← e]
  choose φ same using name
  have trans {x y z : E} (h : y ∈ cell L x) (h' : z ∈ cell L y) : z ∈ cell L x :=
    ⟨closedCell_subset h.1 h'.1, closedCell_subset h'.2 h.2⟩
  have get {v} (hv : v < P.toList.length) : (P.toList.map φ)[v]?.getD [] = φ P.toList[v] := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hv]; rfl
  refine ⟨P.toList.map φ, ?_, fun x hx => ?_, ?_⟩ <;> simp only [List.mem_range, List.length_map]
  · exact fun v hv => get hv ▸ cells _ (mem _ (Finset.mem_toList.1 (List.getElem_mem hv))) (same _)
  · obtain ⟨p, hp, hx⟩ := cover x hx
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hp)
    exact ⟨v, hv, get hv ▸ trans (same _).symm hx⟩
  · intro u hu v hv h
    rw [get hu, get hv] at h
    exact (List.Nodup.getElem_inj_iff P.nodup_toList).1 (distinct _ (Finset.mem_toList.1 (List.getElem_mem hu)) _
      (Finset.mem_toList.1 (List.getElem_mem hv)) (trans (trans (same _) h) (same _).symm))

theorem computable_powerset_range : TuringComputable fun n => (Finset.range n).powerset :=
  (TuringComputable.nat_rec (F := fun (_ : ℕ) n => (Finset.range n).powerset) (fun _ n s => s ∪ s.image fun σ => insert n σ)
    (fun _ n => by rw [Finset.range_add_one, Finset.powerset_insert]) (by computable) (by computable)).comp
    (g := fun n : ℕ => (n, n)) (by computable)

theorem computable_barycentric {L : α → List Inequality} {C : α → Set E} {n : α → ℕ} {p : α → ℕ → E}
    (hL : TuringComputable L) (hC : Effective C) (hn : TuringComputable n)
    (hp : EffectivePoint fun q : α × ℕ => p q.1 q.2) :
    TuringComputable fun a => barycentric (L a) (C a) (n a) (p a) := by
  classical
  obtain ⟨D, hD, iff⟩ : ∃ D : Set (α × ℕ × ℕ), IsDecidable D ∧
      ∀ a u v, Incident (L a) (C a) (p a u) (p a v) ↔ (a, u, v) ∈ D :=
    ⟨{q | Incident (L q.1) (C q.1) (p q.1 q.2.1) (p q.1 q.2.2)}, by semilinear, fun _ _ _ => .rfl⟩
  obtain ⟨all, hall, eq⟩ : ∃ all : α → Finset (Finset ℕ), TuringComputable all ∧
      ∀ a, (Finset.range (n a)).powerset = all a :=
    ⟨_, computable_powerset_range.comp hn, fun _ => rfl⟩
  show TuringComputable fun a => (barycentric (L a) (C a) (n a) (p a)).faces
  simp only [barycentric, iff, eq]
  computable

/-- With the vertex `v` at the point `p v`, the complex `K` is a triangulation of `N`. -/
structure IsTriangulation (K : SimplicialComplex) (n : ℕ) (p : ℕ → E) (N : Set E) : Prop where
  below : K.VerticesBelow n
  bijOn : BijOn (combination n p) K.space N

/-- **An algorithm triangulates a compact semilinear set so that a given subset is a subcomplex.** -/
theorem exists_triangulation_pair {N C : α → Set E} (hN : Effective N) (hC : Effective C) (sub : ∀ a, C a ⊆ N a)
    (compact : ∀ a, IsCompact (N a)) (compact' : ∀ a, IsCompact (C a)) :
    ∃ (K K' : α → SimplicialComplex) (n : α → ℕ) (p : α → ℕ → E),
      TuringComputable K ∧ TuringComputable K' ∧ TuringComputable n ∧ (EffectivePoint fun q : α × ℕ => p q.1 q.2) ∧
      ∀ a, (K' a).faces ⊆ (K a).faces ∧ IsTriangulation (K a) (n a) (p a) (N a) ∧
        IsTriangulation (K' a) (n a) (p a) (C a) ∧ ∀ v < n a, p a v ∈ N a := by
  obtain ⟨L, hL, cells⟩ : ∃ L : α → List Inequality, TuringComputable L ∧
      ∀ a, IsUnionOfCells (L a) (N a) ∧ IsUnionOfCells (L a) (C a) := by
    obtain ⟨φ, hφ, h⟩ := hN
    obtain ⟨ψ, hψ, h'⟩ := hC
    exact ⟨fun a => (φ a).flatten ++ (ψ a).flatten, by computable, fun a =>
      ⟨Formula.isUnionOfCells (h a) (List.subset_append_left ..),
        Formula.isUnionOfCells (h' a) (List.subset_append_right ..)⟩⟩
  obtain ⟨l, hl, h⟩ := search
    (fun a (l : List Formula) => Represents (L a) (N a) l.length fun v => Formula.toPoint (l[v]?.getD []))
    (by semilinear) fun a => exists_represents (cells a).1
  let p (a : α) (v : ℕ) : E := Formula.toPoint ((l a)[v]?.getD [])
  have hn : TuringComputable fun a => (l a).length := by computable
  have hp : EffectivePoint fun q : α × ℕ => p q.1 q.2 := by semilinear
  exact ⟨_, _, _, p, computable_barycentric hL hN hn hp, computable_barycentric hL hC hn hp, hn, hp, fun a =>
    ⟨barycentric_mono (sub a), ⟨verticesBelow_barycentric, (h a).bijOn Subset.rfl (cells a).1 (compact a)⟩,
      ⟨verticesBelow_barycentric, (h a).bijOn (sub a) (cells a).2 (compact' a)⟩,
      fun v hv => (h a).mem v (List.mem_range.2 hv)⟩⟩

theorem IsTriangulation.plHomeomorphic {K : SimplicialComplex} {n : ℕ} {p : ℕ → E} {N : Set E}
    (h : IsTriangulation K n p N) (rational : ∀ v, IsRational (p v)) : PLHomeomorphic K.space N := by
  have : (combination n p ∘ pad) = fun x : R n => ∑ i, x i • p i :=
    funext fun x => by simp [combination, Finset.sum_range]
  exact .trans ⟨_, h.below.isPLHomeomorphism_truncate⟩ (IsPLEquiv.of_bijOn (f := fun x : R n => ∑ i, x i • p i)
    (by semilinear) K.isSemilinear_model K.isCompact_model
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).continuousOn
    (this ▸ h.bijOn.comp h.below.isPLHomeomorphism_pad.bijOn)).plHomeomorphic

/-- **An algorithm triangulates every member of an effective family of compact sets.** -/
theorem exists_computable_triangulation {N : α → Set E} (hN : Effective N) (compact : ∀ a, IsCompact (N a)) :
    ∃ K : α → SimplicialComplex, TuringComputable K ∧ ∀ a, PLHomeomorphic (K a).space (N a) :=
  let ⟨K, _, _, _, hK, _, _, hp, h⟩ := exists_triangulation_pair hN hN (fun _ => Subset.rfl) compact compact
  ⟨K, hK, fun a => (h a).2.1.plHomeomorphic fun v => hp.isRational (a, v)⟩

end FourSphere
