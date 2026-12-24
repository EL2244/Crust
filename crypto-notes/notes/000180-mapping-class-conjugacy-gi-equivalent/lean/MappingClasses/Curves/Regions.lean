import MappingClasses.Curves.Finite

/-!
# The regions between the lifts of a curve system

The lifts of a curve system cut the plane into *regions*, which are the universal covers of the paper's pieces. A region
need not contain a cusp, so we describe it by the side of every axis on which it lies. The axes on its boundary are its
*walls*. Two regions are separated by finitely many axes, which are nested. Hence the regions are the vertices of a
tree, whose edges are the axes. This is the Bass–Serre tree of the system, and a deck transformation fixes one of its
vertices exactly if it crosses no curve of the system.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A region between the axes in `R`, given by the set `V` of the oriented axes that have it on their right. Each axis
is chosen in one direction, the choices are consistent, and finitely many axes lie between the region and any cusp. -/
structure IsRegion (R V : Set (Perm Cusp)) : Prop where
  subset : V ⊆ R
  inv_mem_iff : ∀ γ ∈ R, γ⁻¹ ∈ V ↔ γ ∉ V
  mem_of_subset : ∀ γ ∈ V, ∀ β ∈ R, leftOf β ⊆ leftOf γ → β ∈ V
  finite : ∀ x, {γ ∈ V | x ∈ leftOf γ}.Finite

/-- The region in which a cusp lies. -/
def regionAt (R : Set (Perm Cusp)) (x : Cusp) : Set (Perm Cusp) := {γ ∈ R | x ∉ leftOf γ}

/-- The region just to the right of an axis. -/
def regionRight (R : Set (Perm Cusp)) (γ : Perm Cusp) : Set (Perm Cusp) :=
  {β ∈ R | leftOf β ⊆ leftOf γ ∨ leftOf β ⊂ leftOf γ⁻¹}

/-- The central region of a triangle. No axis separates it from two of the corners. -/
def regionAmid (R : Set (Perm Cusp)) (x y z : Cusp) : Set (Perm Cusp) :=
  {γ ∈ R | x ∉ leftOf γ ∧ y ∉ leftOf γ ∨ y ∉ leftOf γ ∧ z ∉ leftOf γ ∨ z ∉ leftOf γ ∧ x ∉ leftOf γ}

/-- The boundary lines of a region, oriented so that the region lies on their right. -/
def walls (V : Set (Perm Cusp)) : Set (Perm Cusp) := {γ ∈ V | ∀ β ∈ V, leftOf γ ⊆ leftOf β → β = γ}

variable {T : Triangulation} {β γ δ φ : Perm Cusp} {R V W : Set (Perm Cusp)} {x y z : Cusp}

theorem conjSet_regionAt (hφ : PreservesOrder φ) : conjSet φ (regionAt R x) = regionAt (conjSet φ R) (φ x) :=
  conjSet_eq_iff.2 fun γ => by simp only [regionAt, Set.mem_ofPred_eq, conj_mem_conjSet, apply_mem_leftOf_conj hφ]

theorem conjSet_regionRight (hφ : PreservesOrder φ) :
    conjSet φ (regionRight R γ) = regionRight (conjSet φ R) (φ * γ * φ⁻¹) := conjSet_eq_iff.2 fun β => by
  simp only [regionRight, Set.mem_ofPred_eq, conj_mem_conjSet, Set.ssubset_def, conj_inv, leftOf_conj_subset hφ]

theorem conjSet_regionAmid (hφ : PreservesOrder φ) :
    conjSet φ (regionAmid R x y z) = regionAmid (conjSet φ R) (φ x) (φ y) (φ z) :=
  conjSet_eq_iff.2 fun γ => by simp only [regionAmid, Set.mem_ofPred_eq, conj_mem_conjSet, apply_mem_leftOf_conj hφ]

theorem conjSet_walls (hφ : PreservesOrder φ) : conjSet φ (walls V) = walls (conjSet φ V) :=
  conjSet_eq_iff.2 fun γ => by
    simp only [walls, Set.mem_ofPred_eq, conj_mem_conjSet, forall_mem_conjSet, leftOf_conj_subset hφ, mul_left_inj,
      mul_right_inj]

theorem IsRegion.conj (hV : IsRegion R V) (hφ : PreservesOrder φ) : IsRegion (conjSet φ R) (conjSet φ V) where
  subset := Set.image_mono hV.subset
  inv_mem_iff := by simpa only [forall_mem_conjSet, conj_inv, conj_mem_conjSet] using hV.inv_mem_iff
  mem_of_subset := by simpa only [forall_mem_conjSet, leftOf_conj_subset hφ, conj_mem_conjSet] using hV.mem_of_subset
  finite x := ((hV.finite (φ⁻¹ x)).image fun γ => φ * γ * φ⁻¹).subset <| by
    rintro _ ⟨⟨γ, mem, rfl⟩, left⟩
    exact ⟨γ, ⟨mem, (mem_leftOf_conj hφ).1 left⟩, rfl⟩

theorem IsRegion.eq_of_subset (hV : IsRegion R V) (hW : IsRegion R W) (h : V ⊆ W) : V = W :=
  h.antisymm fun γ mem => by_contra fun right =>
    (hW.inv_mem_iff γ (hW.subset mem)).1 (h ((hV.inv_mem_iff γ (hW.subset mem)).2 right)) mem

namespace Triangulation.IsCurveSystem

variable (hR : T.IsCurveSystem R)
include hR

theorem isRegion_regionAmid (x y z : Cusp) : IsRegion R (regionAmid R x y z) where
  subset _ := And.left
  inv_mem_iff γ mem := by
    simp only [regionAmid, Set.mem_ofPred_eq, mem, hR.inv_mem γ mem, (hR.isHyperbolic mem).mem_leftOf_inv]
    tauto
  mem_of_subset γ hγ β hβ inside :=
    have k {w} : w ∉ leftOf γ → w ∉ leftOf β := mt (inside ·)
    ⟨hβ, hγ.2.imp (.imp k k) (.imp (.imp k k) (.imp k k))⟩
  finite w := ((hR.finite_between w x).union (hR.finite_between w y)).subset <| by
    rintro γ ⟨⟨mem, h | h | h⟩, hw⟩
    exacts [.inl ⟨mem, hw, h.1⟩, .inr ⟨mem, hw, h.1⟩, .inl ⟨mem, hw, h.2⟩]

theorem isRegion_regionAt (x : Cusp) : IsRegion R (regionAt R x) := by
  simpa only [regionAmid, regionAt, and_self, or_self] using hR.isRegion_regionAmid x x x

theorem isRegion_regionRight (hγ : γ ∈ R) : IsRegion R (regionRight R γ) := by
  have axis := hR.isHyperbolic hγ
  obtain ⟨x, y, -, hx, hy⟩ := axis.exists_farey
  refine ⟨fun _ => And.left, fun β hβ => ?_,
    fun β hβ α hα inside => ⟨hα, hβ.2.imp inside.trans (lt_of_le_of_lt inside)⟩,
    fun w => ((hR.finite_between w y).union (hR.finite_between w x)).subset ?_⟩
  · obtain ⟨a, b, -, ha, hb⟩ := (hR.isHyperbolic hβ).exists_farey
    have nested := hR.nested hβ hγ
    simp only [regionRight, Set.mem_ofPred_eq, hβ, hR.inv_mem β hβ, Set.ssubset_def, Set.subset_def,
      axis.mem_leftOf_inv, (hR.isHyperbolic hβ).mem_leftOf_inv, true_and] at nested ⊢
    grind
  · rintro β ⟨⟨mem, h | h⟩, hw⟩
    exacts [.inl ⟨mem, hw, mt (h ·) hy⟩, .inr ⟨mem, hw, fun left => axis.mem_leftOf_inv.1 (h.1 left) hx⟩]

/-- Two axes that have a region on their right do not cover the circle with their left sides. -/
theorem not_inv_subset (hV : IsRegion R V) (hγ : γ ∈ V) (hβ : β ∈ V) : ¬ leftOf β⁻¹ ⊆ leftOf γ := fun cover =>
  (hV.inv_mem_iff β (hV.subset hβ)).1 (hV.mem_of_subset γ hγ _ (hR.inv_mem β (hV.subset hβ)) cover) hβ

/-! ## Walls -/

/-- Every axis is a wall of the region or lies behind one. -/
theorem exists_wall (hV : IsRegion R V) (hγ : γ ∈ V) : ∃ β ∈ walls V, leftOf γ ⊆ leftOf β := by
  obtain ⟨x, hx⟩ := (hR.isHyperbolic (hV.subset hγ)).exists_left
  obtain ⟨β, ⟨hβ, inside⟩, outermost⟩ := Set.Finite.exists_maximalFor leftOf {β ∈ V | leftOf γ ⊆ leftOf β}
    ((hV.finite x).subset fun _ h => ⟨h.1, h.2 hx⟩) ⟨γ, hγ, le_rfl⟩
  exact ⟨β, ⟨hβ, fun α hα outside => hR.eq_of_leftOf_eq (hV.subset hα) (hV.subset hβ)
    (le_antisymm (outermost ⟨hα, inside.trans outside⟩ outside) outside)⟩, inside⟩

theorem eq_regionAt_iff (hV : IsRegion R V) : V = regionAt R x ↔ ∀ γ ∈ walls V, x ∉ leftOf γ :=
  ⟨fun eq _ wall => (eq ▸ wall.1).2, fun all => hV.eq_of_subset (hR.isRegion_regionAt x) fun _ mem =>
    let ⟨β, wall, inside⟩ := hR.exists_wall hV mem
    ⟨hV.subset mem, mt (inside ·) (all β wall)⟩⟩

/-- An axis is a wall of the region just to its right, and of no other. -/
theorem mem_walls_iff (hV : IsRegion R V) : γ ∈ walls V ↔ γ ∈ R ∧ V = regionRight R γ := by
  constructor
  · rintro ⟨mem, outermost⟩
    have hγ := hV.subset mem
    refine ⟨hγ, hV.eq_of_subset (hR.isRegion_regionRight hγ) fun β hβ => ⟨hV.subset hβ, ?_⟩⟩
    have := hR.not_inv_subset hV hβ mem
    obtain h | h | h | h := hR.nested (hV.subset hβ) hγ
    exacts [.inl h, .inl (outermost β hβ h ▸ le_rfl), .inr ⟨h, this⟩, absurd h this]
  · rintro ⟨hγ, rfl⟩
    obtain ⟨x, hx⟩ := (hR.isHyperbolic hγ).exists_left
    exact ⟨⟨hγ, .inl le_rfl⟩, fun β ⟨hβ, side⟩ outside => side.elim
      (fun h => hR.eq_of_leftOf_eq hβ hγ (h.antisymm outside))
      fun h => absurd hx ((hR.isHyperbolic hγ).mem_leftOf_inv.1 (h.1 (outside hx)))⟩

theorem mem_walls_regionRight (hγ : γ ∈ R) : γ ∈ walls (regionRight R γ) :=
  (hR.mem_walls_iff (hR.isRegion_regionRight hγ)).2 ⟨hγ, rfl⟩

/-- Different walls of a region cut off disjoint intervals. -/
theorem eq_of_mem_walls (hV : IsRegion R V) (hγ : γ ∈ walls V) (hβ : β ∈ walls V) (hx : x ∈ leftOf γ)
    (hx' : x ∈ leftOf β) : γ = β := by
  obtain h | h | h | h := hR.nested (hV.subset hγ.1) (hV.subset hβ.1)
  exacts [(hγ.2 β hβ.1 h).symm, hβ.2 γ hγ.1 h, absurd hx' ((hR.isHyperbolic (hV.subset hβ.1)).mem_leftOf_inv.1 (h hx)),
    absurd h (hR.not_inv_subset hV hγ.1 hβ.1)]

/-- Every region is the central region of some triangle. -/
theorem exists_eq_regionAmid (hV : IsRegion R V) : ∃ x y z, FareyTriangle x y z ∧ V = regionAmid R x y z := by
  obtain rfl | ⟨β, hβ⟩ := V.eq_empty_or_nonempty
  · exact ⟨_, _, _, fareyTriangle_base, hV.eq_of_subset (hR.isRegion_regionAmid ..) (Set.empty_subset _)⟩
  obtain ⟨γ, wall, -⟩ := hR.exists_wall hV hβ
  obtain ⟨hγ, rfl⟩ := (hR.mem_walls_iff hV).1 wall
  obtain ⟨x, y, z, triangle, hx, hy, hz, outermost⟩ := hR.exists_corner hγ
  refine ⟨x, y, z, triangle,
    ((hR.mem_walls_iff (hR.isRegion_regionAmid x y z)).1 ⟨⟨hγ, .inr (.inl ⟨hy, hz⟩)⟩, ?_⟩).2.symm⟩
  rintro β ⟨hβ, h | h | h⟩ outside
  exacts [absurd (outside hx) h.1, hR.eq_of_leftOf_eq hβ hγ ((outermost β hβ (outside hx) h.1 h.2).antisymm outside),
    absurd (outside hx) h.2]

/-! ## The tree -/

/-- Finitely many axes lie between two regions. -/
theorem finite_sdiff (hV : IsRegion R V) (hW : IsRegion R W) : (V \ W).Finite :=
  ((hV.finite ⊤).union ((hW.finite ⊤).image (·⁻¹))).subset fun γ ⟨mem, right⟩ =>
    have hγ := hV.subset mem
    (em (⊤ ∈ leftOf γ)).imp (⟨mem, ·⟩) fun h =>
      ⟨γ⁻¹, ⟨(hW.inv_mem_iff γ hγ).2 right, (hR.isHyperbolic hγ).mem_leftOf_inv.2 h⟩, inv_inv γ⟩

/-- The axes between two regions are nested. -/
theorem total_sdiff (hV : IsRegion R V) (hW : IsRegion R W) (hγ : γ ∈ V \ W) (hβ : β ∈ V \ W) :
    leftOf γ ⊆ leftOf β ∨ leftOf β ⊆ leftOf γ := by
  obtain h | h | h | h := hR.nested (hV.subset hγ.1) (hV.subset hβ.1)
  exacts [.inl h, .inr h,
    absurd (hW.mem_of_subset _ ((hW.inv_mem_iff β (hV.subset hβ.1)).2 hβ.2) γ (hV.subset hγ.1) h) hγ.2,
    absurd h (hR.not_inv_subset hV hγ.1 hβ.1)]

/-- The regions on the two sides of an axis are separated by no other. -/
theorem regionRight_inv (hγ : γ ∈ R) : regionRight R γ⁻¹ = insert γ⁻¹ (regionRight R γ \ {γ}) := by
  ext β
  have := hR.eq_of_leftOf_eq (γ := β) (β := γ)
  have := hR.eq_of_leftOf_eq (γ := β) (β := γ⁻¹)
  have := hR.inv_mem γ hγ
  obtain ⟨x, hx⟩ := (hR.isHyperbolic hγ).exists_left
  have := (hR.isHyperbolic hγ).mem_leftOf_inv (x := x)
  simp only [regionRight, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, inv_inv,
    Set.ssubset_iff_subset_ne]
  grind

/-- Exactly one wall of a region lies between it and another region. -/
theorem existsUnique_wall (hV : IsRegion R V) (hW : IsRegion R W) (ne : V ≠ W) : ∃! γ, γ ∈ walls V ∧ γ ∉ W := by
  obtain ⟨β, hβ, right⟩ := Set.not_subset.1 (mt (hV.eq_of_subset hW) ne)
  obtain ⟨γ, wall, inside⟩ := hR.exists_wall hV hβ
  have between : γ ∉ W := fun mem => right (hW.mem_of_subset γ mem β (hV.subset hβ) inside)
  exact ⟨γ, ⟨wall, between⟩, fun α h => (hR.total_sdiff hV hW ⟨wall.1, between⟩ ⟨h.1.1, h.2⟩).elim (wall.2 α h.1.1)
    fun inside => (h.1.2 γ wall.1 inside).symm⟩

/-- Crossing an axis away from a region adds one to the distance from it. -/
theorem ncard_sdiff_regionRight_inv (hV : IsRegion R V) (hγ : γ ∈ V) :
    (V \ regionRight R γ⁻¹).ncard = (V \ regionRight R γ).ncard + 1 := by
  have mem := hV.subset hγ
  rw [← Set.ncard_insert_of_notMem (a := γ) (fun h => h.2 ⟨mem, .inl le_rfl⟩)
    (hR.finite_sdiff hV (hR.isRegion_regionRight mem)), hR.regionRight_inv mem]
  have := hV.inv_mem_iff γ mem
  congr 1
  ext β
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  grind

/-- The regions form a connected graph. -/
theorem region_induction {P : Set (Perm Cusp) → Prop} (hV : IsRegion R V) (base : P V)
    (step : ∀ γ ∈ V, P (regionRight R γ) → P (regionRight R γ⁻¹)) (hW : IsRegion R W) : P W := by
  induction hn : (V \ W).ncard using Nat.strong_induction_on generalizing W with | _ n ih => ?_
  obtain rfl | ne := eq_or_ne W V
  · exact base
  obtain ⟨γ, ⟨wall, between⟩, -⟩ := hR.existsUnique_wall hW hV ne
  obtain ⟨hγ, rfl⟩ := (hR.mem_walls_iff hW).1 wall
  have back := (hV.inv_mem_iff γ hγ).2 between
  have nearer := hR.ncard_sdiff_regionRight_inv hV back
  rw [inv_inv] at nearer
  exact step γ⁻¹ back (ih _ (by omega) (hR.isRegion_regionRight (hR.inv_mem γ hγ)) rfl)

/-- The graph is a tree. So a choice for one region extends to all of them if it extends across each wall. -/
theorem region_recursion {X : Sort*} (P : Set (Perm Cusp) → X → Prop) (Across : Perm Cusp → X → X → Prop)
    (step : ∀ γ ∈ R, ∀ a, P (regionRight R γ) a → ∃ b, P (regionRight R γ⁻¹) b ∧ Across γ a b ∧ Across γ⁻¹ b a)
    (hV : IsRegion R V) {a : X} (base : P V a) : ∃ F : Set (Perm Cusp) → X, F V = a ∧ (∀ W, IsRegion R W → P W (F W)) ∧
      ∀ γ ∈ R, Across γ (F (regionRight R γ)) (F (regionRight R γ⁻¹)) := by
  have : Nonempty X := ⟨a⟩
  choose! next spec using step
  -- Recursion on the distance from `V`. The wall `back W` leads from `W` towards `V`.
  choose! back _ unique using fun W hW => hR.existsUnique_wall (V := W) hW hV
  let G (n : ℕ) : Set (Perm Cusp) → X := n.rec (fun _ => a) fun _ G W => next (back W)⁻¹ (G (regionRight R (back W)⁻¹))
  let F (W : Set (Perm Cusp)) : X := G (V \ W).ncard W
  have start : F V = a := by simp [F, G]
  have across {γ} (hγ : γ ∈ V) : F (regionRight R γ⁻¹) = next γ (F (regionRight R γ)) := by
    have mem := hR.inv_mem γ (hV.subset hγ)
    have wall := hR.mem_walls_regionRight mem
    have away := mt (hV.inv_mem_iff γ (hV.subset hγ)).1 (not_not.2 hγ)
    have := unique _ (hR.isRegion_regionRight mem) (fun eq => away (eq ▸ wall.1)) γ⁻¹ ⟨wall, away⟩
    simp only [F, G, hR.ncard_sdiff_regionRight_inv hV hγ, ← this, inv_inv]
  have good (W) (hW : IsRegion R W) : P W (F W) := hR.region_induction (P := fun W => P W (F W)) hV (start ▸ base)
    (fun γ hγ ih => across hγ ▸ (spec γ (hV.subset hγ) _ ih).1) hW
  have both {γ} (hγ : γ ∈ V) :=
    across hγ ▸ (spec γ (hV.subset hγ) _ (good _ (hR.isRegion_regionRight (hV.subset hγ)))).2
  exact ⟨F, start, good,
    fun γ mem => (em (γ ∈ V)).elim (fun h => (both h).1) fun h => (both ((hV.inv_mem_iff γ mem).2 h)).2⟩

/-! ## Maps that keep a region -/

/-- A map that keeps a region moves no axis towards it or away from it, since only finitely many lie in between. -/
theorem not_ssubset_conj (hφ : PreservesOrder φ) (hV : IsRegion R V) (eq : conjSet φ V = V) (hγ : γ ∈ V) :
    ¬ (leftOf (φ * γ * φ⁻¹) ⊂ leftOf γ ∨ leftOf γ ⊂ leftOf (φ * γ * φ⁻¹)) := by
  have key {φ γ : Perm Cusp} (hφ : PreservesOrder φ) (keeps : Preserves φ V) (hγ : γ ∈ V)
      (outside : leftOf γ ⊂ leftOf (φ * γ * φ⁻¹)) : False := by
    have grows : StrictMono fun n : ℕ => leftOf (φ ^ n * γ * (φ ^ n)⁻¹) := strictMono_nat_of_lt_succ fun n => by
      rw [show φ ^ (n + 1) * γ * (φ ^ (n + 1))⁻¹ = φ ^ n * (φ * γ * φ⁻¹) * (φ ^ n)⁻¹ by simp [pow_succ, mul_assoc]]
      exact ⟨(leftOf_conj_subset (hφ.pow n)).2 outside.1, mt (leftOf_conj_subset (hφ.pow n)).1 outside.2⟩
    obtain ⟨x, hx⟩ := (hR.isHyperbolic (hV.subset hγ)).exists_left
    refine Set.infinite_of_injective_forall_mem (.of_comp (f := leftOf) grows.injective) (fun n => ?_) (hV.finite x)
    exact ⟨(keeps.pow n γ).2 hγ, grows.monotone n.zero_le (by simpa using hx)⟩
  have keeps := preserves_iff.2 eq
  exact fun h => h.elim (fun inside => key hφ.inv keeps.inv ((keeps γ).2 hγ) (by simpa [mul_assoc] using inside))
    (key hφ keeps hγ)

/-- A map that keeps two regions keeps every axis between them. -/
theorem conj_eq_of_conjSet_eq (hφ : PreservesOrder φ) (hV : IsRegion R V) (hW : IsRegion R W) (eqV : conjSet φ V = V)
    (eqW : conjSet φ W = W) (hγ : γ ∈ V) (hγ' : γ ∉ W) : φ * γ * φ⁻¹ = γ := by
  have image : φ * γ * φ⁻¹ ∈ V \ W := ⟨(preserves_iff.2 eqV γ).2 hγ, mt (preserves_iff.2 eqW γ).1 hγ'⟩
  refine hR.eq_of_leftOf_eq (hV.subset image.1) (hV.subset hγ) (by_contra fun ne => hR.not_ssubset_conj hφ hV eqV hγ ?_)
  exact (hR.total_sdiff hV hW image ⟨hγ, hγ'⟩).imp (lt_of_le_of_ne · ne) (lt_of_le_of_ne · (Ne.symm ne))

/-- A deck transformation keeps some region exactly when it crosses no curve of the system. -/
theorem exists_conjSet_eq_iff (hδ : δ ∈ T.deck) :
    (∃ V, IsRegion R V ∧ conjSet δ V = V) ↔ ∀ γ ∈ R, ¬ Crosses γ δ := by
  have order := preservesOrder_of_mem hδ
  have keeps := preserves_iff.1 (hR.preserves hδ)
  constructor
  · rintro ⟨V, hV, eq⟩ γ hγ
    have apart {γ} (mem : γ ∈ V) :=
      mt ((hR.isCurve γ (hV.subset mem)).crosses_iff_ssubset hδ).1 (hR.not_ssubset_conj order hV eq mem)
    exact (em (γ ∈ V)).elim apart fun h => mt crosses_inv_left.2 (apart ((hV.inv_mem_iff γ hγ).2 h))
  -- A step from a region towards its image brings the image nearer as well.
  intro apart
  obtain ⟨V, hV⟩ : ∃ V, IsRegion R V := ⟨_, hR.isRegion_regionAt ⊤⟩
  induction hn : (V \ conjSet δ V).ncard using Nat.strong_induction_on generalizing V with | _ n ih => ?_
  have hW : IsRegion R (conjSet δ V) := by simpa only [keeps] using hV.conj order
  obtain eq | ne := eq_or_ne V (conjSet δ V)
  · exact ⟨V, hV, eq.symm⟩
  obtain ⟨γ, ⟨wall, between⟩, -⟩ := hR.existsUnique_wall hV hW ne
  have hγ := hV.subset wall.1
  have curve := hR.isCurve γ hγ
  have image : δ * γ * δ⁻¹ ∈ walls (conjSet δ V) := by rwa [← conjSet_walls order, conj_mem_conjSet]
  have back := (hW.inv_mem_iff γ hγ).2 between
  have flip : δ * γ * δ⁻¹ ≠ γ⁻¹ := fun eq => curve.not_sameCurve_inv ⟨δ, hδ, eq⟩
  have facing : δ * γ * δ⁻¹ ∉ V := fun mem => by
    have outside := mt (hW.mem_of_subset _ image.1 γ hγ) between
    obtain h | h | h | h := hR.nested (hW.subset image.1) hγ
    exacts [apart γ hγ (curve.crosses_of_ssubset hδ ⟨h, outside⟩), outside h, flip (image.2 _ back h).symm,
      hR.not_inv_subset hV mem wall.1 h]
  refine ih _ (hn ▸ Set.ncard_lt_ncard ?_ (hR.finite_sdiff hV hW)) _ (hR.isRegion_regionRight (hR.inv_mem γ hγ)) rfl
  rw [conjSet_regionRight order, keeps, ← conj_inv, hR.regionRight_inv hγ, hR.regionRight_inv (hW.subset image.1),
    ← ((hR.mem_walls_iff hV).1 wall).2, ← ((hR.mem_walls_iff hW).1 image).2]
  refine ⟨fun β => ?_, fun all => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    clear ih
    grind
  · exact (all ⟨wall.1, between⟩).1.elim (fun eq => between (eq ▸ back)) fun h => h.2 rfl

end Triangulation.IsCurveSystem

end MappingClasses
