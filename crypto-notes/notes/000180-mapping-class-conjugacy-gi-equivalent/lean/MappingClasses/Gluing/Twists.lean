import MappingClasses.TwistWords
import MappingClasses.Curves.Regions
import MappingClasses.Groups.DehnNielsenBaer

/-!
# Multitwists

We construct the multitwist `tw^d` of Section 6.3. We show that it is a mapping class, that exponents add, and that a
conjugate of a multitwist is the multitwist about the images of its curves. For a single curve it is the Dehn twist that
`TwistWords` defines (`isTwist_iff`).

On each region of the universal cover, a multitwist agrees with a deck transformation. From one region to the next, this
transformation changes by a power of the axis between them. Everything follows from this by walking through the tree of
regions.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {R R' : Set (Perm Cusp)} {d d' : Perm Cusp → ℤ} {β γ δ φ : Perm Cusp} {x y : Cusp}

/-- The axes in `R` that the arc from `x` to `y` crosses from right to left, in order. -/
def axesCrossed (R : Set (Perm Cusp)) (x y : Cusp) : List (Perm Cusp) := Classical.epsilon (AxesCrossed R x y)

/-- `d` assigns an integer to each curve of the system `R`. -/
structure Triangulation.IsTwisting (T : Triangulation) (R : Set (Perm Cusp)) (d : Perm Cusp → ℤ) : Prop where
  isCurveSystem : T.IsCurveSystem R
  inv : ∀ γ ∈ R, d γ⁻¹ = d γ
  conj : ∀ γ ∈ R, ∀ δ ∈ T.deck, d (δ * γ * δ⁻¹) = d γ

/-- The deck transformation by which a multitwist moves the cusp `y`, if it is lifted so as to fix the region of the
cusp `x`. -/
def twistShift (R : Set (Perm Cusp)) (d : Perm Cusp → ℤ) (x y : Cusp) : Perm Cusp :=
  ((axesCrossed R x y).map fun β => β ^ d β).prod

/-- The product of `d γ` twists about each curve `γ` of `R`, lifted so as to fix `∞`. -/
def multitwist (R : Set (Perm Cusp)) (d : Perm Cusp → ℤ) : Perm Cusp :=
  Classical.epsilon fun φ : Perm Cusp => ∀ x, φ x = twistShift R d ⊤ x x

/-- The Dehn twist about a curve. -/
def Triangulation.twist (T : Triangulation) (γ : Perm Cusp) : Perm Cusp :=
  multitwist {β | T.SameCurve γ β ∨ T.SameCurve γ⁻¹ β} 1

/-! ## The axes that an arc crosses -/

theorem Triangulation.IsCurveSystem.axesCrossed_spec (hR : T.IsCurveSystem R) (x y : Cusp) :
    AxesCrossed R x y (axesCrossed R x y) := by
  classical
  -- The left sides of these axes are nested, so we can sort them by any linear order that extends inclusion.
  let after : Perm Cusp → Perm Cusp → Prop := (fun β => toLinearExtension (leftOf β)) ⁻¹'o (· ≥ ·)
  let L := (hR.finite_between y x).toFinset.toList
  have perm := L.perm_insertionSort after
  refine Classical.epsilon_spec (p := AxesCrossed R x y) ⟨L.insertionSort after, fun β => by simp [L, and_comm],
    ((L.pairwise_insertionSort after).and (perm.nodup_iff.2 (Finset.nodup_toList _))).imp_of_mem ?_⟩
  rintro β γ hβ hγ ⟨le, ne⟩
  simp only [perm.mem_iff, L, Finset.mem_toList, Set.Finite.mem_toFinset] at hβ hγ
  have not_le : ¬ leftOf β ⊆ leftOf γ := fun ge =>
    ne (hR.eq_of_leftOf_eq hβ.1 hγ.1 ((toLinearExtension.monotone ge).antisymm le))
  exact ⟨(hR.subset_total hγ.1 hβ.1 hγ.2.1 hβ.2.1 hγ.2.2 hβ.2.2).resolve_right not_le, not_le⟩

theorem AxesCrossed.eq {L : List (Perm Cusp)} (h : AxesCrossed R x y L) : axesCrossed R x y = L :=
  have h' : AxesCrossed R x y (axesCrossed R x y) := Classical.epsilon_spec ⟨L, h⟩
  List.Pairwise.eq_of_mem_iff (r := leftOf ⁻¹'o (· > ·)) h'.2 h.2 fun β => (h'.1 β).trans (h.1 β).symm

theorem twistShift_eq_one (h : ∀ β ∈ R, ¬ Separates β x y) : twistShift R d x y = 1 := by
  rw [twistShift, AxesCrossed.eq (L := []) ⟨fun β => by grind [Separates], .nil⟩]
  rfl

theorem Triangulation.IsCurveSystem.isTwisting_const (hR : T.IsCurveSystem R) (k : ℤ) : T.IsTwisting R fun _ => k :=
  ⟨hR, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ## Region by region -/

/-- On each region `V` the multitwist agrees with `P V`. -/
structure Triangulation.TwistsRegions (T : Triangulation) (R : Set (Perm Cusp)) (d : Perm Cusp → ℤ)
    (P : Set (Perm Cusp) → Perm Cusp) : Prop extends T.IsTwisting R d where
  base : P (regionAt R ⊤) = 1
  across : ∀ γ ∈ R, P (regionRight R γ⁻¹) = P (regionRight R γ) * γ ^ d γ

theorem Triangulation.IsTwisting.exists_twistsRegions (h : T.IsTwisting R d) : ∃ P, T.TwistsRegions R d P := by
  obtain ⟨P, base, -, across⟩ := h.isCurveSystem.region_recursion (fun _ _ => True) (fun γ p q => q = p * γ ^ d γ)
    (fun γ hγ p _ => ⟨_, trivial, rfl, by simp [h.inv γ hγ]⟩) (h.isCurveSystem.isRegion_regionAt ⊤) (a := 1) trivial
  exact ⟨P, h, base, across⟩

namespace Triangulation.TwistsRegions

variable {P P' : Set (Perm Cusp) → Perm Cusp} {V W : Set (Perm Cusp)}

theorem mem (h : T.TwistsRegions R d P) (hV : IsRegion R V) : P V ∈ T.deck :=
  h.isCurveSystem.region_induction (P := fun V => P V ∈ T.deck) (h.isCurveSystem.isRegion_regionAt ⊤)
    (h.base ▸ one_mem _)
    (fun γ hγ ih => h.across γ hγ.1 ▸ mul_mem ih (zpow_mem (h.isCurveSystem.isCurve γ hγ.1).mem _)) hV

/-- Between any two regions, the transformation changes by the product over the axes that separate them. -/
theorem eq_mul_prod (h : T.TwistsRegions R d P) (hV : IsRegion R V) (hW : IsRegion R W) {L : List (Perm Cusp)}
    (mem : ∀ β, β ∈ L ↔ β ∈ V ∧ β ∉ W) (sorted : L.Pairwise fun β β' => leftOf β' ⊂ leftOf β) :
    P W = P V * (L.map fun β => β ^ d β).prod := by
  have hR := h.isCurveSystem
  induction L generalizing V with
  | nil => simp [hV.eq_of_subset hW fun β hβ => by simpa [hβ] using mem β]
  | cons γ L ih =>
    obtain ⟨first, sorted⟩ := List.pairwise_cons.1 sorted
    obtain ⟨inside, outside⟩ := (mem γ).1 List.mem_cons_self
    obtain ⟨hγ, rfl⟩ := (hR.mem_walls_iff hV).1 ⟨inside, fun β hβ le =>
      (List.mem_cons.1 ((mem β).2 ⟨hβ, fun h => outside (hW.mem_of_subset β h γ (hV.subset inside) le)⟩)).resolve_right
        fun later => (first β later).2 le⟩
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ← h.across γ hγ]
    refine ih (hR.isRegion_regionRight (hR.inv_mem γ hγ)) (fun β => ?_) sorted
    have := (hW.inv_mem_iff γ hγ).2 outside
    have : γ ∉ L := fun again => lt_irrefl (leftOf γ) (first γ again)
    have := mem β
    simp only [hR.regionRight_inv hγ, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, List.mem_cons] at this ⊢
    grind

theorem twistShift_eq (h : T.TwistsRegions R d P) (x y : Cusp) :
    twistShift R d x y = (P (regionAt R x))⁻¹ * P (regionAt R y) := by
  have hR := h.isCurveSystem
  refine eq_inv_mul_of_mul_eq (h.eq_mul_prod (hR.isRegion_regionAt x) (hR.isRegion_regionAt y) (fun β => ?_)
    (hR.axesCrossed_spec x y).2).symm
  simp only [(hR.axesCrossed_spec x y).1, regionAt, Set.mem_ofPred_eq]
  grind

/-- A class that takes the curves of one multitwist to those of another intertwines the two, region by region. -/
theorem natural (h : T.TwistsRegions R d P) (h' : T'.TwistsRegions R' d' P') (order : PreservesOrder φ)
    (image : conjSet φ R = R') (eq : ∀ γ ∈ R, d' (φ * γ * φ⁻¹) = d γ) (hV : IsRegion R V) :
    P' (conjSet φ V) * φ = P' (regionAt R' (φ ⊤)) * φ * P V := by
  refine h.isCurveSystem.region_induction (P := fun V => P' (conjSet φ V) * φ = P' (regionAt R' (φ ⊤)) * φ * P V)
    (h.isCurveSystem.isRegion_regionAt ⊤) (by simp [conjSet_regionAt order, image, h.base]) (fun γ hγ ih => ?_) hV
  simp only [conjSet_regionRight order, image] at ih ⊢
  rw [h.across γ hγ.1, ← mul_assoc, ← ih, ← conj_inv, h'.across _ (image ▸ conj_mem_conjSet.2 hγ.1), eq γ hγ.1,
    conj_zpow]
  simp [mul_assoc]

theorem deck (h : T.TwistsRegions R d P) (hδ : δ ∈ T.deck) (hV : IsRegion R V) :
    P (conjSet δ V) * δ = P (regionAt R (δ ⊤)) * δ * P V :=
  h.natural h (preservesOrder_of_mem hδ) (preserves_iff.1 (h.isCurveSystem.preserves hδ))
    (fun γ hγ => h.conj γ hγ δ hδ) hV

theorem deck_apply (h : T.TwistsRegions R d P) (hδ : δ ∈ T.deck) (x : Cusp) :
    P (regionAt R (δ x)) = P (regionAt R (δ ⊤)) * δ * P (regionAt R x) * δ⁻¹ := by
  rw [← h.deck hδ (h.isCurveSystem.isRegion_regionAt x), conjSet_regionAt (preservesOrder_of_mem hδ),
    preserves_iff.1 (h.isCurveSystem.preserves hδ), mul_inv_cancel_right]

/-- The multitwist exists, by the theorem of Dehn, Nielsen and Baer. -/
theorem spec (h : T.TwistsRegions R d P) : IsLift T T (multitwist R d) ∧ (∀ x, multitwist R d x = P (regionAt R x) x) ∧
    ∀ δ ∈ T.deck, multitwist R d * δ * (multitwist R d)⁻¹ = P (regionAt R (δ ⊤)) * δ := by
  have mem (x : Cusp) := h.mem (h.isCurveSystem.isRegion_regionAt x)
  have loop (p : Cusp) : P (regionAt R (T.loop p ⊤)) * T.loop p = T.loop (P (regionAt R p) p) := by
    have eq := h.deck_apply (T.loop_mem p) p
    rw [loop_apply_self, eq_mul_inv_iff_mul_eq] at eq
    rw [loop_deck_apply (mem p), eq, mul_inv_cancel_right]
  obtain ⟨φ, lift, conj⟩ := IsPeripheralHom.exists_isLift (T := T) (T' := T) (h := fun δ => P (regionAt R (δ ⊤)) * δ)
    ⟨fun γ hγ => mul_mem (mem _) hγ, fun γ hγ δ _ => by simp [h.deck_apply hγ (δ ⊤), mul_assoc], fun p => ⟨_, loop p⟩⟩
    le_rfl
  have apply (p : Cusp) : φ p = P (regionAt R p) p :=
    T.loop_injective (by rw [lift.loop_apply, conj _ (T.loop_mem p), loop])
  have formula := Classical.epsilon_spec (p := fun φ : Perm Cusp => ∀ x, φ x = twistShift R d ⊤ x x)
    ⟨φ, by simp [apply, h.twistShift_eq, h.base]⟩
  obtain rfl : multitwist R d = φ := Equiv.ext fun x => (formula x).trans (by simp [apply, h.twistShift_eq, h.base])
  exact ⟨lift, apply, conj⟩

/-- A closed path that stays in one region moves with that region. -/
theorem conj_eq (h : T.TwistsRegions R d P) (hV : IsRegion R V) (hδ : δ ∈ T.deck) (keeps : conjSet δ V = V) :
    multitwist R d * δ * (multitwist R d)⁻¹ = P V * δ * (P V)⁻¹ := by
  have eq := h.deck hδ hV
  rw [keeps] at eq
  rw [h.spec.2.2 δ hδ, eq, mul_inv_cancel_right]

theorem conj_axis (h : T.TwistsRegions R d P) (hγ : γ ∈ R) :
    multitwist R d * γ * (multitwist R d)⁻¹ = P (regionRight R γ) * γ * (P (regionRight R γ))⁻¹ := by
  have mem := (h.isCurveSystem.isCurve γ hγ).mem
  refine h.conj_eq (h.isCurveSystem.isRegion_regionRight hγ) mem ?_
  rw [conjSet_regionRight (preservesOrder_of_mem mem), preserves_iff.1 (h.isCurveSystem.preserves mem),
    mul_inv_cancel_right]

end Triangulation.TwistsRegions

/-! ## Multitwists -/

namespace Triangulation.IsTwisting

theorem twistShift_mem (h : T.IsTwisting R d) (x y : Cusp) : twistShift R d x y ∈ T.deck :=
  let ⟨_, hP⟩ := h.exists_twistsRegions
  hP.twistShift_eq x y ▸
    mul_mem (inv_mem (hP.mem (h.isCurveSystem.isRegion_regionAt x))) (hP.mem (h.isCurveSystem.isRegion_regionAt y))

theorem twistShift_mul (h : T.IsTwisting R d) (x y z : Cusp) :
    twistShift R d x y * twistShift R d y z = twistShift R d x z := by
  obtain ⟨P, hP⟩ := h.exists_twistsRegions
  simp [hP.twistShift_eq, mul_assoc]

theorem twistShift_deck (h : T.IsTwisting R d) (hδ : δ ∈ T.deck) (x y : Cusp) :
    twistShift R d (δ x) (δ y) = δ * twistShift R d x y * δ⁻¹ := by
  obtain ⟨P, hP⟩ := h.exists_twistsRegions
  rw [hP.twistShift_eq, hP.twistShift_eq, hP.deck_apply hδ x, hP.deck_apply hδ y]
  simp [mul_assoc]

theorem multitwist_apply (h : T.IsTwisting R d) (x : Cusp) : multitwist R d x = twistShift R d ⊤ x x := by
  obtain ⟨P, hP⟩ := h.exists_twistsRegions
  simp [hP.spec.2.1, hP.twistShift_eq, hP.base]

/-- A multitwist is a mapping class. -/
theorem isLift (h : T.IsTwisting R d) : IsLift T T (multitwist R d) := h.exists_twistsRegions.choose_spec.spec.1

/-- A loop at `∞` makes a detour around each curve that it crosses. -/
theorem multitwist_conj (h : T.IsTwisting R d) (hδ : δ ∈ T.deck) :
    multitwist R d * δ * (multitwist R d)⁻¹ = twistShift R d ⊤ (δ ⊤) * δ := by
  obtain ⟨P, hP⟩ := h.exists_twistsRegions
  simp [hP.spec.2.2 δ hδ, hP.twistShift_eq, hP.base]

/-- A multitwist fixes every curve that does not cross its system. -/
theorem sameCurve (h : T.IsTwisting R d) (hγ : T.IsCurve γ) (apart : ∀ β ∈ R, ¬ Crosses β γ) :
    T.SameCurve γ (multitwist R d * γ * (multitwist R d)⁻¹) :=
  let ⟨_, hP⟩ := h.exists_twistsRegions
  let ⟨_, hV, keeps⟩ := (h.isCurveSystem.exists_conjSet_eq_iff hγ.mem).2 apart
  ⟨_, hP.mem hV, (hP.conj_eq hV hγ.mem keeps).symm⟩

theorem preserves (h : T.IsTwisting R d) : Preserves (multitwist R d) R :=
  have hR := h.isCurveSystem
  hR.preserves_of_mapsTo h.isLift fun γ hγ =>
    hR.mem_of_sameCurve hγ (h.sameCurve (hR.isCurve γ hγ) fun β hβ => hR.not_crosses β hβ γ hγ)

/-- When two multitwists about one system are multiplied, their exponents add. -/
theorem multitwist_add (h : T.IsTwisting R d) (h' : T.IsTwisting R d') :
    multitwist R (d + d') = multitwist R d * multitwist R d' := by
  obtain ⟨P, hP⟩ := h.exists_twistsRegions
  obtain ⟨P', hP'⟩ := h'.exists_twistsRegions
  have order := h'.isLift.preservesOrder
  have same := preserves_iff.1 h'.preserves
  have both : T.TwistsRegions R (d + d') fun V => P (conjSet (multitwist R d') V) * P' V := by
    refine ⟨⟨h.isCurveSystem, fun γ hγ => by simp [h.inv γ hγ, h'.inv γ hγ],
      fun γ hγ δ hδ => by simp [h.conj γ hγ δ hδ, h'.conj γ hγ δ hδ]⟩,
      by simp [conjSet_regionAt order, same, hP'.spec.2.1, hP.base, hP'.base], fun γ hγ => ?_⟩
    simp only [conjSet_regionRight order, same]
    rw [← conj_inv, hP.across _ ((h'.preserves γ).2 hγ), hP'.across γ hγ, hP'.conj_axis hγ,
      h.conj γ hγ _ (hP'.mem (h.isCurveSystem.isRegion_regionRight hγ)), conj_zpow]
    simp [mul_assoc, zpow_add]
  refine Equiv.ext fun x => ?_
  rw [both.spec.2.1, conjSet_regionAt order, same, Perm.mul_apply, Perm.mul_apply, hP.spec.2.1, hP'.spec.2.1]

theorem multitwist_zpow (h : T.IsTwisting R d) (k : ℤ) : multitwist R d ^ k = multitwist R fun β => k * d β := by
  have scaled (k : ℤ) : T.IsTwisting R fun β => k * d β :=
    ⟨h.isCurveSystem, fun γ hγ => by rw [h.inv γ hγ], fun γ hγ δ hδ => by rw [h.conj γ hγ δ hδ]⟩
  let powers : Multiplicative ℤ →* Perm Cusp := .mk' (fun k => multitwist R fun β => k.toAdd * d β) fun k l => by
    simp only [← (scaled _).multitwist_add (scaled _), toAdd_mul, add_mul, Pi.add_def]
  simpa [powers] using (powers.apply_mint _ (.ofAdd k)).symm

/-- Curves without any twisting can be left out. -/
theorem multitwist_congr (h : T.IsTwisting R d) (_ : T.IsCurveSystem R') (sub : R' ⊆ R)
    (eq : ∀ β ∈ R', d' β = d β) (zero : ∀ β ∈ R, β ∉ R' → d β = 0) : multitwist R' d' = multitwist R d := by
  classical
  suffices ∀ x, twistShift R' d' ⊤ x = twistShift R d ⊤ x by simp only [multitwist, this]
  intro x
  obtain ⟨mem, sorted⟩ := h.isCurveSystem.axesCrossed_spec ⊤ x
  rw [twistShift, twistShift, AxesCrossed.eq (R := R') (L := (axesCrossed R ⊤ x).filter (· ∈ R'))
    ⟨fun β => by have := @sub β; simp only [List.mem_filter, mem, decide_eq_true_eq]; grind, sorted.filter _⟩]
  have inside (β) (hβ : β ∈ axesCrossed R ⊤ x) := ((mem β).1 hβ).1
  generalize axesCrossed R ⊤ x = L at inside
  induction L with
  | nil => rfl
  | cons β L ih =>
    obtain ⟨hβ, inside⟩ := List.forall_mem_cons.1 inside
    by_cases kept : β ∈ R' <;> simp [kept, ih inside, eq β, zero β hβ]

/-- The conjugate of a multitwist is the multitwist about the images of its curves, lifted so as to fix the image of
`∞`. -/
theorem multitwist_image (h : T.IsTwisting R d) (hφ : IsLift T T' φ) (image : ∀ γ, φ * γ * φ⁻¹ ∈ R' ↔ γ ∈ R)
    (eq : ∀ γ ∈ R, d' (φ * γ * φ⁻¹) = d γ) :
    T'.IsTwisting R' d' ∧ multitwist R' d' = twistShift R' d' ⊤ (φ ⊤) * (φ * multitwist R d * φ⁻¹) := by
  obtain rfl : conjSet φ R = R' := conjSet_eq_iff.2 image
  have pull (γ) (hγ : γ ∈ conjSet φ R) : d' γ = d (φ⁻¹ * γ * φ) := by simpa [mul_assoc] using eq _ (mem_conjSet.1 hγ)
  have hR' := h.isCurveSystem.conj hφ
  have h' : T'.IsTwisting (conjSet φ R) d' := by
    refine ⟨hR', fun γ hγ => ?_, fun γ hγ δ hδ => ?_⟩
    · rw [pull _ hγ, pull _ (hR'.inv_mem γ hγ), ← h.inv _ (mem_conjSet.1 hγ)]
      simp [mul_assoc]
    · rw [pull _ hγ, pull _ (hR'.conj_mem γ hγ δ hδ), ← h.conj _ (mem_conjSet.1 hγ) _ (hφ.inv_conj_mem hδ)]
      simp [mul_assoc]
  obtain ⟨P, hP⟩ := h.exists_twistsRegions
  obtain ⟨P', hP'⟩ := h'.exists_twistsRegions
  refine ⟨h', Equiv.ext (φ.surjective.forall.2 fun x => ?_)⟩
  simpa [hP.spec.2.1, hP'.spec.2.1, hP'.twistShift_eq, hP'.base, conjSet_regionAt hφ.preservesOrder] using
    congrArg (fun g : Perm Cusp => g x) (hP.natural hP' hφ.preservesOrder rfl eq (h.isCurveSystem.isRegion_regionAt x))

theorem conjugates (h : T.IsTwisting R d) (hφ : IsLift T T' φ) (image : ∀ γ, φ * γ * φ⁻¹ ∈ R' ↔ γ ∈ R)
    (eq : ∀ γ ∈ R, d' (φ * γ * φ⁻¹) = d γ) : Conjugates T T' φ (multitwist R d) (multitwist R' d') := by
  obtain ⟨h', formula⟩ := h.multitwist_image hφ image eq
  exact ⟨hφ, by simpa [formula, mul_assoc] using h'.twistShift_mem ⊤ (φ ⊤)⟩

end Triangulation.IsTwisting

/-! ## The twist about one curve -/

theorem Triangulation.axes_eq : T.axes γ = {β | T.SameCurve γ β ∨ T.SameCurve γ⁻¹ β} := rfl

namespace Triangulation.IsCurve

theorem isTwisting (hγ : T.IsCurve γ) (k : ℤ) :
    T.IsTwisting {β | T.SameCurve γ β ∨ T.SameCurve γ⁻¹ β} fun _ => k :=
  IsCurveSystem.isTwisting_const (by simpa [saturate] using hγ.isCurveSystem) k

/-- Each curve has exactly one twist in the sense of `TwistWords`. -/
theorem isTwist_iff (hγ : T.IsCurve γ) : T.IsTwist γ φ ↔ φ = T.twist γ := by
  rw [IsTwist, axes_eq, Equiv.ext_iff]
  refine forall_congr' fun x => ?_
  rw [show T.twist γ x = _ from (hγ.isTwisting 1).multitwist_apply x]
  simp only [twistShift, zpow_one, List.map_id']
  exact ⟨fun ⟨L, spec, eq⟩ => spec.eq ▸ eq, fun eq => ⟨_, (hγ.isTwisting 1).isCurveSystem.axesCrossed_spec ⊤ x, eq⟩⟩

theorem isLift_twist (hγ : T.IsCurve γ) : IsLift T T (T.twist γ) := (hγ.isTwisting 1).isLift

theorem twist_zpow (hγ : T.IsCurve γ) (k : ℤ) :
    T.twist γ ^ k = multitwist {β | T.SameCurve γ β ∨ T.SameCurve γ⁻¹ β} fun _ => k :=
  ((hγ.isTwisting 1).multitwist_zpow k).trans (by simp)

/-- The conjugate of a twist is the twist about the image of its curve. -/
theorem conjugates_twist (hγ : T.IsCurve γ) (hφ : IsLift T T' φ) :
    Conjugates T T' φ (T.twist γ) (T'.twist (φ * γ * φ⁻¹)) := by
  have same (γ β : Perm Cusp) : T'.SameCurve (φ * γ * φ⁻¹) (φ * β * φ⁻¹) ↔ T.SameCurve γ β :=
    ⟨fun h => by simpa [mul_assoc] using h.conj hφ.inv, fun h => h.conj hφ⟩
  exact (hγ.isTwisting 1).conjugates hφ (fun β => by simp only [Set.mem_ofPred_eq, conj_inv, same]) fun _ _ => rfl

end Triangulation.IsCurve

end MappingClasses
