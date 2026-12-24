import FourSphere.Semilinear.Tactic

/-!
# The cells of a semilinear set

The hyperplanes that occur in a formula cut space into finitely many convex cells, and the set that the formula
describes is a union of cells. So it is a cone near each point, and a semilinear map is affine on each of finitely many
pieces.
-/
noncomputable section

namespace FourSphere

open Set Metric Filter Topology RealTuple

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] {S : Set E} {x y z : E}

/-- The value of the variable `i` is a linear function of the point. -/
def Coords.proj (i : ℕ) : E →ₗ[ℝ] ℝ where
  toFun x := values x i
  map_add' x y := by by_cases h : i < dim E <;> simp [values, h, entries_add]
  map_smul' c x := by by_cases h : i < dim E <;> simp [values, h, entries_smul]

/-- The elements of `ι` name affine functions on `E`. -/
class Hyperplanes (ι E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  form : ι → E →ᵃ[ℝ] ℝ

export Hyperplanes (form)

instance : Hyperplanes (E →ᵃ[ℝ] ℝ) E := ⟨id⟩

namespace Inequality

/-- The affine function that the inequality compares with zero. -/
def affine (a : Inequality) : E →ᵃ[ℝ] ℝ where
  toFun x := a.value (values x)
  linear := (a.1.map fun t => (t.2 : ℝ) • Coords.proj t.1).sum
  map_vadd' x v := by
    simp only [value, vadd_eq_add]
    induction a.1 with
    | nil => simp
    | cons t l ih =>
      have : values (v + x) t.1 = Coords.proj t.1 v + values x t.1 := (Coords.proj t.1).map_add v x
      simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, this]
      linarith

instance : Hyperplanes Inequality E := ⟨affine⟩

theorem effective_sign (s : Bool) :
    Effective fun a : Inequality => {x : E | if s then 0 < form a x else 0 ≤ form a x} :=
  ⟨fun a => [[(a.1, a.2.1, s)]], by computable, fun a x => by
    simp only [Formula.Holds, List.mem_singleton, exists_eq_left, forall_eq]; rfl⟩

@[semilinear] theorem effective_pos : Effective fun a : Inequality => {x : E | 0 < form a x} := effective_sign true

@[semilinear] theorem effective_nonneg : Effective fun a : Inequality => {x : E | 0 ≤ form a x} := effective_sign false

end Inequality

section

variable {ι : Type} [Hyperplanes ι E] {L : List ι}

theorem continuous_form (a : ι) : Continuous fun x : E => form a x := (form a).continuous_of_finiteDimensional

omit [Coords E] in
theorem form_line (a : ι) (x y : E) (t : ℝ) : form a (x + t • (y - x)) = (1 - t) * form a x + t * form a y := by
  rw [add_comm, ← AffineMap.lineMap_apply_module', AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]

/-- The closure of the cell of `x`: the points that are not on the other side of any hyperplane of `L`, and lie on the
hyperplanes that contain `x`. -/
def closedCell (L : List ι) (x : E) : Set E :=
  {y | ∀ a ∈ L, (0 ≤ form a x → 0 ≤ form a y) ∧ (0 < form a y → 0 < form a x)}

/-- The points at which the functions of `L` have the same signs as at `x`. -/
def cell (L : List ι) (x : E) : Set E := {y | y ∈ closedCell L x ∧ x ∈ closedCell L y}

/-- The set `S` is a union of cells. -/
def IsUnionOfCells (L : List ι) (S : Set E) : Prop := ∀ x ∈ S, cell L x ⊆ S

theorem mem_closedCell_self : x ∈ closedCell L x := fun _ _ => ⟨id, id⟩

theorem mem_cell_self : x ∈ cell L x := ⟨mem_closedCell_self, mem_closedCell_self⟩

theorem closedCell_subset (h : y ∈ closedCell L x) : closedCell L y ⊆ closedCell L x :=
  fun _ hz a ha => ⟨(hz a ha).1 ∘ (h a ha).1, (h a ha).2 ∘ (hz a ha).2⟩

theorem isClosed_closedCell : IsClosed (closedCell L x) := by
  have (a : ι) : IsClosed {y : E | (0 ≤ form a x → 0 ≤ form a y) ∧ (0 < form a y → 0 < form a x)} := by
    refine .and ?_ ?_
    · by_cases h : 0 ≤ form a x <;> simp [h, isClosed_le continuous_const (continuous_form a)]
    · by_cases h : 0 < form a x <;> simp [h, isClosed_le (continuous_form a) continuous_const]
  convert isClosed_biInter (s := {a | a ∈ L}) fun a _ => this a using 1
  exact Set.ext fun y => by simp only [mem_iInter]; rfl

/-- A segment from a point of a closed cell to a point of the cell enters the cell at once. -/
theorem line_mem_cell (h : y ∈ closedCell L x) {t : ℝ} (pos : 0 < t) (le : t ≤ 1) : y + t • (x - y) ∈ cell L x := by
  refine forall₂_and.1 fun a ha => ?_
  obtain ⟨weak, strict⟩ := h a ha
  rw [form_line a]
  rcases lt_trichotomy (form a x) 0 with s | s | s
  · have : form a y ≤ 0 := by grind
    have : (1 - t) * form a y + t * form a x < 0 := by nlinarith
    simp [not_le.2 s, not_le.2 this, not_lt.2 s.le, not_lt.2 this.le]
  · have : form a y = 0 := by grind
    simp [s, this]
  · have : 0 < (1 - t) * form a y + t * form a x := by nlinarith [weak s.le]
    simp [s, this, s.le, this.le]

theorem convex_of_line (h : ∀ y ∈ S, ∀ z ∈ S, ∀ t : ℝ, 0 < t → t ≤ 1 → y + t • (z - y) ∈ S) : Convex ℝ S := by
  intro y hy z hz s t hs ht sum
  obtain rfl : s = 1 - t := by linarith
  rcases ht.eq_or_lt with rfl | pos
  · simpa using hy
  · exact (show y + t • (z - y) = (1 - t) • y + t • z by module) ▸ h y hy z hz t pos (by linarith)

theorem convex_cell : Convex ℝ (cell L x) := convex_of_line fun _ hy _ hz _ pos le =>
  have := line_mem_cell (closedCell_subset hz.2 hy.1) pos le
  ⟨closedCell_subset hz.1 this.1, closedCell_subset this.2 hz.2⟩

theorem convex_closedCell : Convex ℝ (closedCell L x) := convex_of_line fun y hy z hz t pos le a ha => by
  rw [form_line a]
  refine ⟨fun s => by nlinarith [(hy a ha).1 s, (hz a ha).1 s], fun s => by_contra fun no => ?_⟩
  nlinarith [not_lt.1 (mt (hy a ha).2 no), not_lt.1 (mt (hz a ha).2 no)]

theorem closedCell_subset_closure : closedCell L x ⊆ closure (cell L x) := fun y hy =>
  mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun t => y + t • (x - y))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun _ ht => line_mem_cell hy ht.1 ht.2)

theorem IsUnionOfCells.closedCell_subset (h : IsUnionOfCells L S) (closed : IsClosed S) (hx : x ∈ S) :
    closedCell L x ⊆ S := closedCell_subset_closure.trans (closure_minimal (h x hx) closed)

/-- A point lies in the closure of every cell near it. -/
theorem eventually_mem_closedCell (L : List ι) (x : E) : ∀ᶠ y in 𝓝 x, x ∈ closedCell L y := by
  classical
  have (a : ι) : ∀ᶠ y in 𝓝 x, (0 ≤ form a y → 0 ≤ form a x) ∧ (0 < form a x → 0 < form a y) := by
    rcases lt_trichotomy (form a x) 0 with s | s | s
    · exact (((continuous_form a).tendsto x).eventually_lt_const s).mono fun _ _ => by grind
    · exact .of_forall fun _ => by grind
    · exact (((continuous_form a).tendsto x).eventually_const_lt s).mono fun _ _ => by grind
  exact ((eventually_all_finset L.toFinset).2 fun a _ => this a).mono fun _ h a ha => h a (List.mem_toFinset.2 ha)

/-- There are finitely many cells: one point can be chosen in each cell that meets `S`. -/
theorem exists_representatives (L : List ι) (S : Set E) : ∃ P : Finset E, (∀ p ∈ P, p ∈ S) ∧
    (∀ x ∈ S, ∃ p ∈ P, x ∈ cell L p) ∧ ∀ p ∈ P, ∀ q ∈ P, q ∈ cell L p → p = q := by
  classical
  let signs (x : E) (a : L.toFinset) : Bool × Bool := (0 ≤ form a.1 x, 0 < form a.1 x)
  have same (x y : E) : y ∈ cell L x ↔ signs x = signs y := by
    simp only [cell, closedCell, mem_ofPred_eq, ← forall₂_and, funext_iff, signs, Prod.mk.injEq, decide_eq_decide,
      Subtype.forall, List.mem_toFinset]
    exact forall₂_congr fun _ _ => by tauto
  refine ⟨(Finset.univ.filter fun s => ∃ x ∈ S, signs x = s).image (Function.invFunOn signs S), ?_⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, same]
  refine ⟨?_, fun x hx => ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact Function.invFunOn_mem hs
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
    rw [Function.invFunOn_eq hs, Function.invFunOn_eq ht] at e
    rw [e]

end

variable {L : List Inequality}

theorem isSemilinear_closedCell : IsSemilinear (closedCell L x) := by
  simp only [closedCell, List.forall_mem_iff_get]; semilinear

theorem isSemilinear_cell : IsSemilinear (cell L x) := by
  simp only [cell, closedCell, List.forall_mem_iff_get]; semilinear

theorem Formula.isUnionOfCells {φ : Formula} (h : ∀ x, x ∈ S ↔ φ.Holds (values x)) (sub : φ.flatten ⊆ L) :
    IsUnionOfCells L S := fun x hx y hy => by
  obtain ⟨c, hc, holds⟩ := (h x).1 hx
  refine (h y).2 ⟨c, hc, fun a ha => ?_⟩
  have mem := sub (List.mem_flatten.2 ⟨c, hc, ha⟩)
  have := holds a ha
  unfold Inequality.Holds at this ⊢
  split_ifs at this ⊢
  exacts [(hy.2 a mem).2 this, (hy.1 a mem).1 this]

namespace IsSemilinear

theorem exists_cells (h : IsSemilinear S) : ∃ L : List Inequality, IsUnionOfCells L S :=
  let ⟨_, h⟩ := h
  ⟨_, Formula.isUnionOfCells h (List.Subset.refl _)⟩

/-- **A semilinear set is a cone near each point.** -/
theorem exists_starShaped (h : IsSemilinear S) (x : E) :
    ∃ ε > 0, ∀ y ∈ ball x ε, ∀ t : ℝ, 0 < t → t ≤ 1 → (x + t • (y - x) ∈ S ↔ y ∈ S) := by
  obtain ⟨L, hL⟩ := h.exists_cells
  obtain ⟨ε, pos, near⟩ := Metric.mem_nhds_iff.1 (eventually_mem_closedCell L x)
  exact ⟨ε, pos, fun y hy t ht le =>
    have := line_mem_cell (near hy) ht le
    ⟨fun h => hL _ h this.symm, fun h => hL _ h this⟩⟩

/-- A compact semilinear set is a finite union of compact convex ones. -/
theorem exists_convex_cover (h : IsSemilinear S) (compact : IsCompact S) : ∃ pieces : List (Set E),
    (∀ x, x ∈ S ↔ ∃ C ∈ pieces, x ∈ C) ∧ ∀ C ∈ pieces, IsSemilinear C ∧ IsCompact C ∧ Convex ℝ C := by
  obtain ⟨L, hL⟩ := h.exists_cells
  obtain ⟨P, mem, cover, -⟩ := exists_representatives L S
  have sub (p) (hp : p ∈ P) := hL.closedCell_subset compact.isClosed (mem p hp)
  refine ⟨P.toList.map (closedCell L), ?_⟩
  simp only [List.forall_mem_map, Finset.mem_toList]
  simp only [List.mem_map, exists_exists_and_eq_and, Finset.mem_toList]
  exact ⟨fun x => ⟨fun hx => (cover x hx).imp fun _ h => ⟨h.1, h.2.1⟩, fun ⟨p, hp, hx⟩ => sub p hp hx⟩,
    fun p hp => ⟨isSemilinear_closedCell, compact.of_isClosed_subset isClosed_closedCell (sub p hp), convex_closedCell⟩⟩

end IsSemilinear

omit [Coords E] [Coords F] in
/-- A convex part of the graph of a map lies in the graph of an affine map. -/
theorem exists_affine_of_convex {f : E → F} {C : Set (E × F)} (convex : Convex ℝ C) (graph : ∀ p ∈ C, f p.1 = p.2) :
    ∃ (A : E →ₗ[ℝ] F) (b : F), ∀ p ∈ C, p.2 = A p.1 + b := by
  obtain rfl | ⟨o, ho⟩ := C.eq_empty_or_nonempty
  · exact ⟨0, 0, nofun⟩
  -- the directions of `C` form a subspace that has no vertical vector
  let V : Submodule ℝ (E × F) :=
    { carrier := {v | ∃ t : ℝ, 0 < t ∧ ∃ p ∈ C, ∃ q ∈ C, v = t • (p - q)}
      zero_mem' := ⟨1, one_pos, o, ho, o, ho, by simp⟩
      add_mem' := by
        rintro _ _ ⟨s, hs, p, hp, q, hq, rfl⟩ ⟨t, ht, p', hp', q', hq', rfl⟩
        have mix {p p'} (h : p ∈ C) (h' : p' ∈ C) : (s + t)⁻¹ • (s • p + t • p') ∈ C := by
          rw [smul_add, smul_smul, smul_smul]
          exact convex h h' (by positivity) (by positivity) (by field_simp)
        refine ⟨s + t, by positivity, _, mix hp hp', _, mix hq hq', ?_⟩
        rw [← smul_sub, smul_inv_smul₀ (by positivity)]; module
      smul_mem' := by
        rintro c _ ⟨t, ht, p, hp, q, hq, rfl⟩
        rcases lt_trichotomy c 0 with h | rfl | h
        · exact ⟨-c * t, by nlinarith, q, hq, p, hp, by module⟩
        · exact ⟨1, one_pos, o, ho, o, ho, by simp⟩
        · exact ⟨c * t, by positivity, p, hp, q, hq, by module⟩ }
  obtain ⟨g, hg⟩ := ((LinearMap.fst ℝ E F).comp V.subtype).exists_leftInverse_of_injective <| by
    refine LinearMap.ker_eq_bot'.2 ?_
    rintro ⟨_, t, ht, p, hp, q, hq, rfl⟩ (e : t • (p.1 - q.1) = 0)
    have e : p.1 = q.1 := sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left ht.ne')
    obtain rfl : p = q := Prod.ext e (by rw [← graph p hp, e, graph q hq])
    exact Subtype.ext (by simp)
  refine ⟨(LinearMap.snd ℝ E F).comp (V.subtype.comp g), o.2 - (g o.1).1.2, fun p hp => ?_⟩
  have : (g (p.1 - o.1)).1.2 = p.2 - o.2 :=
    congrArg (fun v : V => v.1.2) (LinearMap.congr_fun hg ⟨p - o, 1, one_pos, p, hp, o, ho, (one_smul ..).symm⟩)
  rw [map_sub] at this
  show p.2 = (g p.1).1.2 + _
  rw [sub_eq_iff_eq_add.1 (this : (g p.1).1.2 - (g o.1).1.2 = _)]; abel

/-- **A semilinear map is affine on each of finitely many convex semilinear pieces.** -/
theorem IsSemilinearMap.exists_affine_pieces {f : E → F} (h : IsSemilinearMap f) : ∃ pieces : List (Set E),
    (∀ x, ∃ C ∈ pieces, x ∈ C) ∧
    ∀ C ∈ pieces, IsSemilinear C ∧ Convex ℝ C ∧ ∃ (A : E →ₗ[ℝ] F) (b : F), ∀ x ∈ C, f x = A x + b := by
  obtain ⟨L, hL⟩ := IsSemilinear.exists_cells h
  obtain ⟨P, mem, cover, -⟩ := exists_representatives L {p : E × F | f p.1 = p.2}
  refine ⟨P.toList.map fun p => {x | ∃ y, (x, y) ∈ cell L p}, fun x => ?_, List.forall_mem_map.2 fun p hp => ?_⟩
  · obtain ⟨p, hp, hx⟩ := cover (x, f x) rfl
    exact ⟨_, List.mem_map.2 ⟨p, Finset.mem_toList.2 hp, rfl⟩, _, hx⟩
  · have graph := hL p (mem p (Finset.mem_toList.1 hp))
    obtain ⟨A, b, eq⟩ := exists_affine_of_convex (f := f) convex_cell graph
    refine ⟨by semilinear [isSemilinear_cell], ?_, A, b, fun x ⟨y, h⟩ => (graph h).trans (eq _ h)⟩
    rintro x ⟨y, h⟩ x' ⟨y', h'⟩ s t hs ht sum
    exact ⟨s • y + t • y', convex_cell h h' hs ht sum⟩

end FourSphere
