import MappingClasses.Tracing.Follow
import MappingClasses.Curves.Finite
import MappingClasses.Arcs.Crossings

/-!
# The strands of a curve system

The axes of a curve system form a family of strands. Following one of them until it closes up gives the deck
transformation that runs along it (`IsCurveSystem.follow_eq`).

In the other direction, the coordinates of a curve `γ` are those of the arc from `y` to `γ (γ y)`, minus those of the
arc from `y` to `γ y`, for any cusp `y` on its right (`IsCurve.systemCode_eq`). The way to the curve and back cancels.
This takes the place of reducing a cutting sequence cyclically.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- The side of an axis on which a cusp lies. -/
def Strand.ofAxis (γ : Perm Cusp) (x : Cusp) : ℤ := open Classical in if x ∈ leftOf γ then 1 else -1

namespace Triangulation

open Strand

variable {T : Triangulation} {R : Set (Perm Cusp)} {β γ : Perm Cusp} {u v x y : Cusp}

theorem ofAxis_le_iff : ofAxis β ≤ ofAxis γ ↔ leftOf β ⊆ leftOf γ := forall_congr' fun x => by
  unfold ofAxis
  split_ifs <;> simp [*]

theorem across_ofAxis : across (ofAxis '' R) x y = ofAxis '' {γ ∈ R | x ∈ leftOf γ ∧ y ∉ leftOf γ} := by
  have sides (γ) : ofAxis γ x = 1 ∧ ofAxis γ y = -1 ↔ x ∈ leftOf γ ∧ y ∉ leftOf γ := by simp [ofAxis]
  ext s
  exact ⟨fun ⟨⟨γ, hγ, eq⟩, h⟩ => ⟨γ, ⟨hγ, (sides γ).1 (eq ▸ h)⟩, eq⟩,
    fun ⟨γ, ⟨hγ, h⟩, eq⟩ => ⟨⟨γ, hγ, eq⟩, eq ▸ (sides γ).2 h⟩⟩

/-- The axes of a curve system form a family of strands. -/
theorem IsCurveSystem.isSideFamily (h : T.IsCurveSystem R) : T.IsSideFamily (ofAxis '' R) where
  range := by
    rintro _ ⟨γ, -, rfl⟩ x
    unfold ofAxis
    split_ifs <;> simp
  neg_mem := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨_, h.inv_mem γ hγ, funext fun x => by
      by_cases left : x ∈ leftOf γ <;> simp [ofAxis, (h.isHyperbolic hγ).mem_leftOf_inv, left]⟩
  comp_mem := by
    rintro _ ⟨γ, hγ, rfl⟩ δ hδ
    exact ⟨_, h.conj_mem γ hγ _ (T.deck.inv_mem hδ), funext fun x =>
      open Classical in if_congr (mem_leftOf_conj (preservesOrder_of_mem hδ).inv) rfl rfl⟩
  nested := by
    rintro _ ⟨β, hβ, rfl⟩ _ ⟨γ, hγ, rfl⟩
    rw [show -ofAxis β = ofAxis β⁻¹ from funext fun x => by
      by_cases left : x ∈ leftOf β <;> simp [ofAxis, (h.isHyperbolic hβ).mem_leftOf_inv, left]]
    simpa only [ofAxis_le_iff] using (or_left_comm.1 (h.nested hγ hβ)).imp_right (.imp_right .symm)
  finite x y := (across_ofAxis ▸ (h.finite_between x y).image _ : (across (ofAxis '' R) x y).Finite)

theorem IsCurveSystem.strandCode_eq (h : T.IsCurveSystem R) : T.strandCode (ofAxis '' R) = T.systemCode R := by
  refine congrArg List.ofFn (funext fun e => congrArg Binary.mk ?_)
  rw [across_ofAxis]
  exact Set.InjOn.ncard_image fun β hβ γ hγ eq =>
    h.eq_of_leftOf_eq hβ.1 hγ.1 ((ofAxis_le_iff.1 eq.le).antisymm (ofAxis_le_iff.1 eq.ge))

/-- A strand closes up after exactly one period of its curve. -/
theorem IsCurveSystem.follow_eq (h : T.IsCurveSystem R) (hγ : γ ∈ R) (edge : Farey x y) (hx : x ∈ leftOf γ)
    (hy : y ∉ leftOf γ) : T.follow (T.systemCode R) (x, y) (position (ofAxis '' R) (ofAxis γ) x y) = (γ x, γ y) := by
  have curve := h.isCurve γ hγ
  have hyp := curve.isHyperbolic
  rw [← h.strandCode_eq]
  obtain ⟨-, beyond, stops | ⟨δ, hδ, keeps, ne, eq, first⟩⟩ :=
    h.isSideFamily.follow_spec edge (across_ofAxis ▸ ⟨γ, ⟨hγ, hx, hy⟩, rfl⟩ : ofAxis γ ∈ across _ x y) rfl
  · rw [ofAxis] at stops
    split_ifs at stops <;> omega
  obtain ⟨k, rfl⟩ := curve.exists_zpow hδ fun z => by
    have := congrFun keeps z
    simp only [Function.comp, ofAxis] at this
    split_ifs at this <;> simp_all only [reduceCtorEq]
  rw [eq] at beyond ⊢
  have ahead {i j : ℤ} : Beyond ((γ ^ i) x) ((γ ^ i) y) ((γ ^ j) x) ((γ ^ j) y) ↔ i ≤ j := by
    have left (i : ℤ) := (hyp.zpow_apply_mem_leftOf i).2 hx
    have right (i : ℤ) := mt (hyp.zpow_apply_mem_leftOf i).1 hy
    have step {i j : ℤ} (lt : i < j) :
        Ccw ((γ ^ j) x) ((γ ^ i) y) ((γ ^ j) y) ∧ Ccw ((γ ^ i) y) ((γ ^ j) x) ((γ ^ i) x) :=
      ⟨(hyp.ccw_zpow_right (left j) hy).2 lt, (hyp.ccw_zpow_left hx (right i)).2 lt⟩
    obtain lt | rfl | gt := lt_trichotomy i j
    · exact iff_of_true (by by_picture [step lt]) lt.le
    · exact iff_of_true (.refl ..) le_rfl
    · exact iff_of_false (by by_picture [step gt]) gt.not_ge
  have pos : 1 ≤ k := lt_of_le_of_ne (ahead.1 (by simpa using beyond) : 0 ≤ k) fun zero =>
    ne (by rw [← zero, zpow_zero])
  obtain one | same := first γ curve.mem (funext fun z => open Classical in if_congr hyp.apply_mem_leftOf rfl rfl)
    (by simpa using ahead.2 (zero_le_one' ℤ)) (by simpa using ahead.2 pos)
  exacts [(curve.apply_ne x (by rw [one]; rfl)).elim, by rw [← same]]

/-! ## The coordinates of one curve -/

/-- The translates of the edge `u → v` that cross the chord from `a` to `b`, and begin on its right. -/
private def fromRight (T : Triangulation) (u v a b : Cusp) : Set (Perm Cusp) :=
  {δ | δ ∈ T.deck ∧ Ccw a (δ u) b ∧ Ccw b (δ v) a}

private theorem finite_fromRight (u v a b : Cusp) : (T.fromRight u v a b).Finite :=
  (T.finite_crossers (a, b) (u, v)).subset fun _ h => ⟨h.1, .inl h.2⟩

private theorem crossings_eq_add {e : Fin T.size} (h : T.Over u v e) (a b : Cusp) :
    T.crossings a b e = (T.fromRight u v a b).ncard + (T.fromRight v u a b).ncard := by
  rw [crossings_eq_arcInter h, ← Set.ncard_union_eq _ (finite_fromRight ..) (finite_fromRight ..)]
  · exact congrArg Set.ncard (Set.ext fun _ => and_or_left)
  · exact Set.disjoint_left.2 fun δ h h' => by by_picture [h.2.1, h'.2.2]

private theorem ccw_base (hyp : IsHyperbolic γ) (hx : x ∈ leftOf γ) (hy : y ∈ leftOf γ) (hu : u ∉ leftOf γ)
    (hv : v ∉ leftOf γ) : Ccw x u v ↔ Ccw y u v := by
  by_picture [ne_of_mem_of_not_mem hx hu, ne_of_mem_of_not_mem hx hv, ne_of_mem_of_not_mem hy hu,
    ne_of_mem_of_not_mem hy hv, hyp.not_linked hx hy hu hv]

/-- The lifts of a curve that cross an edge correspond to the translates of the edge that cross one period of one
lift. -/
private theorem IsCurve.ncard_period (h : T.IsCurve γ) (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) :
    {δ | δ ∈ T.deck ∧ δ v ∈ leftOf γ ∧ δ u ∉ leftOf γ ∧ ¬ Ccw x (δ u) y ∧ Ccw x (δ u) (γ y)}.ncard =
      {β | T.SameCurve γ β ∧ v ∈ leftOf β ∧ u ∉ leftOf β}.ncard := by
  have hyp := h.isHyperbolic
  have side {δ} (hδ : δ ∈ T.deck) (z) : z ∈ leftOf (δ⁻¹ * γ * δ) ↔ δ z ∈ leftOf γ :=
    mem_leftOf_conj (preservesOrder_of_mem (inv_mem hδ))
  have shift {z} (hz : z ∉ leftOf γ) (k j : ℤ) : Ccw x ((γ ^ (-k)) z) ((γ ^ j) y) ↔ Ccw x z ((γ ^ (k + j)) y) := by
    have hx' := (hyp.zpow_apply_mem_leftOf k).2 hx
    have hy' := mt (hyp.zpow_apply_mem_leftOf (k + j)).1 hy
    rw [← (hyp.preservesOrder.zpow k).ccw_iff, ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add,
      add_neg_cancel, zpow_zero, Perm.one_apply]
    exact ccw_base hyp hx' hx hz hy'
  refine Set.ncard_congr (fun δ _ => δ⁻¹ * γ * δ)
    (fun δ ⟨hδ, hv, hu, _⟩ => ⟨⟨_, inv_mem hδ, rfl⟩, (side hδ _).2 hv, mt (side hδ _).1 hu⟩)
    (fun δ ε ⟨hδ, _, hu, inside⟩ ⟨hε, _, _, inside'⟩ eq => ?_) ?_
  · obtain ⟨k, hk⟩ := h.exists_zpow_of_conj_eq (mul_mem hδ (inv_mem hε))
      (by simpa [mul_assoc] using congrArg (δ * · * δ⁻¹) eq.symm)
    obtain rfl : γ ^ (-k) * δ = ε := by simp [← hk]
    obtain rfl : k = 0 := (hyp.existsUnique_floor hx hy hu).unique
      ⟨fun low => inside'.1 (by simpa using (shift hu k 0).2 (by simpa using low)),
        (shift hu k 1).1 (by simpa using inside'.2)⟩
      (by simpa using inside)
    simp
  · rintro _ ⟨⟨δ, hδ, rfl⟩, hv, hu⟩
    rw [mem_leftOf_conj (preservesOrder_of_mem hδ)] at hu hv
    obtain ⟨k, ⟨low, high⟩, -⟩ := hyp.existsUnique_floor hx hy hu
    refine ⟨γ ^ (-k) * δ⁻¹, ⟨mul_mem (zpow_mem h.mem _) (inv_mem hδ), (hyp.zpow_apply_mem_leftOf _).2 hv,
      mt (hyp.zpow_apply_mem_leftOf _).1 hu, fun lt => low ?_, by simpa using (shift hu k 1).2 high⟩, ?_⟩
    · simpa using (shift hu k 0).1 (by simpa using lt)
    · group

/-- An edge on one side of an axis spans at most one period, since it does not cross its own translate. -/
private theorem edge_short {z : Cusp} (hyp : IsHyperbolic γ) (hx : x ∈ leftOf γ) (edge : Farey u v) (hu : u ∉ leftOf γ)
    (hv : v ∉ leftOf γ) (hz : z ∉ leftOf γ) : (Ccw x (γ z) v → Ccw x z u) ∧ (Ccw x u z → Ccw x v (γ z)) := by
  have mono {p q} (hp : p ∉ leftOf γ) (hq : q ∉ leftOf γ) : Ccw x p q ↔ Ccw x (γ p) (γ q) := by
    rw [← hyp.preservesOrder.ccw_iff]
    exact ccw_base hyp (hyp.apply_mem_leftOf.2 hx) hx (mt hyp.apply_mem_leftOf.1 hp) (mt hyp.apply_mem_leftOf.1 hq)
  have short : ¬ Ccw x (γ u) v := by
    by_picture [hyp.ccw_right hx hu, hyp.ccw_right hx hv, mono hu hv, edge.not_linked (edge.map hyp.mem_modular)]
  by_picture [hyp.ccw_right hx hu, hyp.ccw_right hx hz, mono hu hz, mono hz hu, short, ne_of_mem_of_not_mem hx hv]

/-- The axis passes through the median of three consecutive points of an orbit. -/
theorem _root_.MappingClasses.IsHyperbolic.median_sides {z : Cusp} (hyp : IsHyperbolic γ) (hy : y ∉ leftOf γ)
    (t : FareyTriangle u v z)
    (amid : (y = u ∨ Ccw u y v) ∧ (γ y = v ∨ Ccw v (γ y) z) ∧ (γ (γ y) = z ∨ Ccw z (γ (γ y)) u)) :
    u ∈ leftOf γ ∧ v ∉ leftOf γ := by
  obtain ⟨x, hx⟩ := hyp.exists_left
  have hy' := mt hyp.apply_mem_leftOf.1 hy
  have right {p} (between : Ccw y p (γ (γ y)) ∨ p = γ (γ y)) : p ∉ leftOf γ := fun left => by
    by_picture [hyp.ccw_right left hy, hyp.ccw_right left hy', between]
  have hv : v ∉ leftOf γ := right (by by_picture [t.ccw, amid])
  have hz : z ∉ leftOf γ := right (by by_picture [t.ccw, amid])
  refine ⟨by_contra fun hu => ?_, hv⟩
  by_picture [t.ccw, amid, hyp.ccw_right hx hy, hyp.ccw_right hx hy', ne_of_mem_of_not_mem hx hu,
    (edge_short hyp hx t.rotate.rotate.farey.symm hu hz hy).1, (edge_short hyp hx t.farey.symm hv hu hy').1]

open scoped Pointwise in
/-- Going once more around a curve adds its crossings with an edge, counted in one direction. -/
private theorem IsCurve.ncard_fromRight (h : T.IsCurve γ) (hy : y ∉ leftOf γ) (edge : Farey u v) :
    (T.fromRight u v y (γ (γ y))).ncard =
      (T.fromRight u v y (γ y)).ncard + {β | T.SameCurve γ β ∧ v ∈ leftOf β ∧ u ∉ leftOf β}.ncard := by
  have hyp := h.isHyperbolic
  obtain ⟨x, hx⟩ := hyp.exists_left
  have right {z} (hz : z ∉ leftOf γ) : γ z ∉ leftOf γ := mt hyp.apply_mem_leftOf.1 hz
  rw [← h.ncard_period hx (right hy)]
  set twice := T.fromRight u v y (γ (γ y))
  set once := T.fromRight u v y (γ y)
  set period := {δ | δ ∈ T.deck ∧ δ v ∈ leftOf γ ∧ δ u ∉ leftOf γ ∧ ¬ Ccw x (δ u) (γ y) ∧ Ccw x (δ u) (γ (γ y))}
  -- The edges that are gained either cross the axis, or are the translates of those that are lost.
  have key (δ : Perm Cusp) : (δ ∈ twice \ once ↔ γ⁻¹ * δ ∈ once \ twice ∨ δ ∈ period) ∧
      ¬ (γ⁻¹ * δ ∈ once \ twice ∧ δ ∈ period) := by
    have back (a b : Cusp) : γ⁻¹ * δ ∈ T.fromRight u v a b ↔ δ ∈ T.fromRight u v (γ a) (γ b) :=
      and_congr (Subgroup.mul_mem_cancel_left _ (inv_mem h.mem)) (and_congr (by rw [← hyp.preservesOrder.ccw_iff]; simp)
        (by rw [← hyp.preservesOrder.ccw_iff]; simp))
    simp only [twice, once, period, Set.mem_sdiff, back]
    by_cases hδ : δ ∈ T.deck
    swap
    · simp [fromRight, hδ]
    have chain := And.intro (hyp.ccw_right hx hy) (And.intro (hyp.ccw_right hx (right hy))
      (hyp.ccw_right hx (right (right hy))))
    have left {z} (hz : z ∈ leftOf γ) : Ccw (γ (γ (γ y))) z y := by
      have last := right (right (right hy))
      by_picture [chain, hyp.not_linked hx hz hy last, ne_of_mem_of_not_mem hz hy, ne_of_mem_of_not_mem hz last]
    have moved := edge.map (deck_le_modular hδ)
    by_cases hu : δ u ∈ leftOf γ <;> by_cases hv : δ v ∈ leftOf γ <;>
      simp only [fromRight, Set.mem_ofPred_eq, hδ, hu, hv, true_and, not_true, not_false_iff, false_and, and_false,
        or_false, and_true]
    · by_picture [chain, left hu]
    · by_picture [chain, left hu]
    · by_picture [chain, left hv]
    · by_picture [chain, edge_short hyp hx moved hu hv (right hy), edge_short hyp hx moved hu hv (right (right hy)),
        edge_short hyp hx moved.symm hv hu hy]
  have gained : twice \ once = γ • (once \ twice) ∪ period := Set.ext fun δ => by
    rw [(key δ).1, Set.mem_union, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
  have disjoint : Disjoint (γ • (once \ twice)) period := Set.disjoint_left.2 fun δ mem inside =>
    (key δ).2 ⟨Set.mem_smul_set_iff_inv_smul_mem.1 mem, inside⟩
  have finite := Set.finite_union.1 (gained ▸ (finite_fromRight ..).sdiff)
  have lost := Set.ncard_sdiff_add_ncard once twice (finite_fromRight ..) (finite_fromRight ..)
  rw [Set.union_comm, ← Set.ncard_sdiff_add_ncard twice once (finite_fromRight ..) (finite_fromRight ..), gained,
    Set.ncard_union_eq disjoint finite.1 finite.2, Set.ncard_smul_set] at lost
  omega

/-- Going once more around a curve adds its coordinates to those of an arc. -/
theorem IsCurve.systemCode_eq (h : T.IsCurve γ) (hy : y ∉ leftOf γ) :
    T.systemCode (T.saturate {γ}) = List.ofFn fun e => ⟨T.crossings y (γ (γ y)) e - T.crossings y (γ y) e⟩ := by
  refine congrArg List.ofFn (funext fun e => congrArg Binary.mk ?_)
  have lies := T.over_liftEdge e
  generalize (T.liftEdge e).1 = u, (T.liftEdge e).2 = v at lies
  have split : {β ∈ T.saturate {γ} | u ∈ leftOf β ∧ v ∉ leftOf β} =
      {β | T.SameCurve γ β ∧ u ∈ leftOf β ∧ v ∉ leftOf β} ∪
        (·⁻¹) '' {β | T.SameCurve γ β ∧ v ∈ leftOf β ∧ u ∉ leftOf β} := by
    ext β
    constructor
    · rintro ⟨⟨_, rfl, same | same⟩, sides⟩
      · exact .inl ⟨same, sides⟩
      · exact .inr ⟨β⁻¹, ⟨same.inv, by simpa [(same.isCurve h.inv).isHyperbolic.mem_leftOf_inv] using sides.symm⟩, rfl⟩
    · rintro (⟨same, sides⟩ | ⟨β, ⟨same, sides⟩, rfl⟩)
      · exact ⟨⟨γ, rfl, .inl same⟩, sides⟩
      · exact ⟨⟨γ, rfl, .inr same.inv⟩, by simpa [(same.isCurve h).isHyperbolic.mem_leftOf_inv] using sides.symm⟩
  have finite := h.isCurveSystem.finite_between u v
  rw [split] at finite ⊢
  rw [Set.ncard_union_eq _ (finite.subset Set.subset_union_left) (finite.subset Set.subset_union_right),
    Set.ncard_image_of_injective _ inv_injective, crossings_eq_add lies, crossings_eq_add lies,
    h.ncard_fromRight hy lies.farey, h.ncard_fromRight hy lies.farey.symm]
  · omega
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨same, -⟩ ⟨β, ⟨same', -⟩, rfl⟩
    exact h.not_sameCurve_inv (same.trans same'.inv.symm)

end Triangulation

end MappingClasses
