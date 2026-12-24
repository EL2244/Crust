import MappingClasses.Closed.Twists
import MappingClasses.Closed.Pieces.Action
import MappingClasses.Closed.Words.Powers

/-!
# A product of twists about disjoint curves determines those curves

On a closed surface, the product of one right-handed twist about each of several disjoint curves does not depend on how
the curves pass the vertex. So we may draw them disjointly on the punctured surface, with the puncture next to any one
of them. There they form the canonical reduction system of the product. It follows that a class conjugates one such
product to another exactly if it takes the curves of the first to those of the second.
-/

noncomputable section

namespace MappingClasses.Triangulation

open Equiv

/-- The product of one right-handed twist about each curve of a list. -/
def twistAll (T : Triangulation) (L : List (Perm Cusp)) : Perm Cusp := (L.map T.twist).prod

/-- All lifts of the curves of a list to the universal cover of the closed surface, in both directions. -/
def wallsOf (T : Triangulation) (L : List (Perm Cusp)) : Set T.Circle := {x | ∃ γ ∈ L, x ∈ (T.axis γ).walls}

/-- The members of `L` are curves, no two of which are homotopic on the closed surface, in either direction. -/
structure DistinctCurves (T : Triangulation) (L : List (Perm Cusp)) : Prop where
  isCurve : ∀ γ ∈ L, T.IsCurve γ
  pairwise : L.Pairwise fun γ β => T.axis β ∉ (T.axis γ).walls

/-- The two lifts represent the same class of the closed surface. -/
private structure SameClass (T : Triangulation) (f g : Perm Cusp) : Prop where
  left : IsLift T T f
  right : IsLift T T g
  eq : ∃ p ∈ T.pi, T.act f = p * T.act g

variable {T T' : Triangulation} [T.IsClosed] {L L' : List (Perm Cusp)} {R : Set (Perm Cusp)} {W : Set T.Circle}
  {β γ f f' g g' ψ : Perm Cusp} {a : Chord}

private theorem SameClass.symm (h : SameClass T f g) : SameClass T g f :=
  let ⟨p, hp, eq⟩ := h.eq
  ⟨h.right, h.left, p⁻¹, inv_mem hp, by simp [eq]⟩

private theorem SameClass.trans (h : SameClass T f g) (h' : SameClass T g g') : SameClass T f g' :=
  let ⟨p, hp, eq⟩ := h.eq
  let ⟨q, hq, eq'⟩ := h'.eq
  ⟨h.left, h'.right, p * q, mul_mem hp hq, by rw [eq, eq', mul_assoc]⟩

private theorem SameClass.mul (h : SameClass T f g) (h' : SameClass T f' g') : SameClass T (f * f') (g * g') :=
  let ⟨_, hp, eq⟩ := h.eq
  let ⟨_, hq, eq'⟩ := h'.eq
  ⟨h.left.mul h'.left, h.right.mul h'.right, _, mul_mem hp (conj_mem_pi (act_mem_mod h.right) hq),
    by simp [act_mul h.left h'.left, act_mul h.right h'.right, eq, eq', mul_assoc]⟩

private theorem SameClass.closedCrs_eq (h : SameClass T f g) : T.closedCrs f = T.closedCrs g :=
  IsClosedPower.closedCrs_eq ⟨h.left, 1, one_pos, h.eq⟩ h.right

/-! ## The product depends only on the curves of the closed surface -/

private theorem sameClass_twist (hγ : T.IsCurve γ) (hβ : T.IsCurve β) (eq : T.axis β = T.axis γ) :
    SameClass T (T.twist β) (T.twist γ) := by
  have pushed {a b : Chord} (ha : T.IsArc a) (hb : T.IsArc b) (same : (T.point a).SameCurve (T.point b)) :
      SameClass T (T.twist (T.beside b)) (T.twist (T.beside a)) := by
    obtain ⟨p, hp, eq⟩ := same
    obtain ⟨φ, hφ, -, rfl⟩ := mem_mod_iff.1 (pi_le_mod hp)
    obtain ⟨δ, hδ, first, last⟩ := (point_eq_point_iff (ha.map hφ) hb).1 (eq.trans (act_point hφ ha)).symm
    obtain rfl : (δ * φ) • a = b := Prod.ext first last
    rw [← act_deck_mul hδ hφ] at hp
    have hψ := hφ.deck_mul hδ
    have twist := ha.isCurve_beside.isLift_twist
    refine ⟨hb.isCurve_beside.isLift_twist, twist, _, mul_mem hp (conj_mem_pi (act_mem_mod twist) (inv_mem hp)), ?_⟩
    rw [← (act_eq_act_iff (hψ.conj twist) hb.isCurve_beside.isLift_twist).2
      (ha.beside_smul hψ ▸ (ha.isCurve_beside.conjugates_twist hψ).mem), act_mul (hψ.mul twist) hψ.inv,
      act_mul hψ twist, act_inv hψ]
    group
  obtain ⟨a, ha, twist, walls⟩ := hγ.exists_twist_beside
  obtain ⟨b, hb, twist', walls'⟩ := hβ.exists_twist_beside
  rw [eq, ← walls, Circle.walls_eq ha.sameCurve_axis_beside.mem_walls,
    Circle.walls_eq hb.sameCurve_axis_beside.mem_walls] at walls'
  rw [← twist, ← twist']
  obtain ⟨p, hp, eq | eq⟩ := walls' ▸ (T.point b).self_mem_walls
  · exact pushed ha hb ⟨p, hp, eq⟩
  -- The twists on the two sides of an arc differ by the push along it.
  exact (pushed ha.swap hb ⟨p, hp, ha.point_swap ▸ eq⟩).trans ⟨ha.swap.isCurve_beside.isLift_twist,
    ha.isCurve_beside.isLift_twist, _, (T.point a).push_mem_pi,
      eq_mul_of_mul_inv_eq (by simpa using (ha.zpow_push_eq 1).symm)⟩

/-- The curve system `R` of the punctured surface has exactly one curve for each curve of `W`. -/
private structure Draws (T : Triangulation) (R : Set (Perm Cusp)) (W : Set T.Circle) : Prop where
  system : T.IsCurveSystem R
  image : T.axis '' R = W
  unique : ∀ γ ∈ R, ∀ β ∈ R, T.axis β ∈ (T.axis γ).walls → β ∈ T.saturate {γ}

private theorem exists_draws (hW : T.IsWallSystem W) (ha : T.IsArc a) (mem : T.point a ∈ W) :
    ∃ R ⊆ T.curvesOver W a, Draws T R W := by
  have system := hW.isCurveSystem ha
  have along {γ β} (hγ : γ ∈ T.saturate {T.beside a}) (hβ : β ∈ T.saturate {T.beside a}) : β ∈ T.saturate {γ} := by
    refine (ha.isCurve_beside.isCurveSystem.isCurve γ hγ).isCurveSystem.saturate_subset
      (Set.singleton_subset_iff.2 ?_) hβ
    obtain ⟨_, rfl, same | same⟩ := hγ
    exacts [⟨γ, rfl, .inl same.symm⟩, inv_inv (T.beside a) ▸ inv_mem_saturate ⟨γ, rfl, .inl same.symm⟩]
  refine ⟨_, fun _ h => h.1, system.sdiff ha.swap.isCurve_beside.isCurveSystem,
    Set.ext fun w => ⟨fun ⟨_, h, eq⟩ => eq ▸ h.1.2.2, fun hw => ?_⟩, fun γ hγ β hβ walls => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := (hW.image_curvesOver ha mem).superset hw
    by_cases behind : γ ∈ T.saturate {T.beside a.swap}
    · obtain ⟨β, hβ, eq⟩ := ha.isCurve_beside.mem_walls_axis.1 <| Circle.walls_eq ha.sameCurve_axis_beside.mem_walls ▸
        (ha.curvesOver_walls.superset (mem_pushOffs_iff.2 (.inr behind))).2.2
      exact ⟨β, ⟨hW.pushOffs_subset ha mem (mem_pushOffs_iff.2 (.inl hβ)),
        fun h => by simpa [pushTwists, hβ] using ha.pushTwists_of_mem_swap h⟩, eq⟩
    · exact ⟨γ, ⟨hγ, behind⟩, rfl⟩
  · obtain ⟨α, hα, eq⟩ := hγ.1.1.mem_walls_axis.1 walls
    have lies := (system.sdiff ha.swap.isCurve_beside.isCurveSystem).saturate_subset (Set.singleton_subset_iff.2 hγ) hα
    refine hγ.1.1.isCurveSystem.saturate_subset (Set.singleton_subset_iff.2 hα) ?_
    obtain same | ⟨first, second⟩ := ha.sameCurve_of_axis_eq lies.1.1 hβ.1.1 lies.1.2.1 hβ.1.2.1 eq
    exacts [⟨α, rfl, .inl same⟩,
      along ((mem_pushOffs_iff.1 first).resolve_right lies.2) ((mem_pushOffs_iff.1 second).resolve_right hβ.2)]

omit [T.IsClosed] in
private theorem multitwist_eq_twist_mul (hR : T.IsCurveSystem R) (hγ : γ ∈ R) :
    multitwist R (fun _ => 1) = T.twist γ * multitwist (R \ T.saturate {γ}) fun _ => 1 := by
  classical
  have part {S} (hS : T.IsCurveSystem S) : T.IsTwisting R fun β => if β ∈ S then 1 else 0 :=
    ⟨hR, fun β _ => by simp only [hS.inv_mem_iff], fun β _ δ hδ => by simp only [hS.preserves hδ β]⟩
  have extend {S} (hS : T.IsCurveSystem S) (sub : S ⊆ R) :=
    (part hS).multitwist_congr (d' := fun _ => 1) hS sub (fun _ h => (ite_eq_left h).symm) fun _ _ h => ite_eq_right h
  have one := (hR.isCurve γ hγ).isCurveSystem
  rw [twist_eq, extend one (hR.saturate_subset (Set.singleton_subset_iff.2 hγ)), extend (hR.sdiff one) fun _ h => h.1,
    ← (part one).multitwist_add (part (hR.sdiff one))]
  exact ((hR.isTwisting_const 1).multitwist_congr hR le_rfl
    (fun β hβ => by by_cases h : β ∈ T.saturate {γ} <;> simp [h, hβ]) fun _ h no => (no h).elim).symm

private theorem Draws.sameClass (h : Draws T R (T.wallsOf L)) (hL : T.DistinctCurves L) :
    SameClass T (multitwist R fun _ => 1) (T.twistAll L) := by
  induction L generalizing R with
  | nil =>
    have one : multitwist R (fun _ => 1) = 1 := Equiv.ext fun x => by
      rw [(h.system.isTwisting_const 1).multitwist_apply,
        twistShift_eq_one fun β hβ => by simpa [wallsOf] using h.image.subset ⟨β, hβ, rfl⟩]
    exact one ▸ ⟨.one T, .one T, 1, one_mem _, rfl⟩
  | cons γ L ih =>
    obtain ⟨hγ, curves⟩ := List.forall_mem_cons.1 hL.isCurve
    obtain ⟨new, pairwise⟩ := List.pairwise_cons.1 hL.pairwise
    obtain ⟨β, hβ, eq⟩ := h.image.superset ⟨γ, .head _, Circle.self_mem_walls _⟩
    have curve := h.system.isCurve β hβ
    rw [multitwist_eq_twist_mul h.system hβ]
    refine (sameClass_twist hγ curve eq).mul (ih ⟨h.system.sdiff curve.isCurveSystem, Set.ext fun w => ⟨?_, ?_⟩,
      fun α hα δ hδ => h.unique α hα.1 δ hδ.1⟩ ⟨curves, pairwise⟩)
    · rintro ⟨α, ⟨hα, other⟩, rfl⟩
      obtain ⟨δ, _ | ⟨_, mem⟩, walls⟩ := h.image.subset ⟨α, hα, rfl⟩
      exacts [(other (h.unique β hβ α hα (eq ▸ walls))).elim, ⟨δ, mem, walls⟩]
    · rintro ⟨δ, mem, walls⟩
      obtain ⟨α, hα, rfl⟩ := h.image.superset ⟨δ, .tail _ mem, walls⟩
      refine ⟨α, ⟨hα, fun same => new δ mem ?_⟩, rfl⟩
      exact eq ▸ Circle.walls_eq (curve.mem_walls_axis.2 ⟨α, same, rfl⟩) ▸ Circle.mem_walls_symm walls

private theorem sameClass_twistAll (hL : T.DistinctCurves L) (hL' : T.DistinctCurves L')
    (hW : T.IsWallSystem (T.wallsOf L)) {w} (hw : w ∈ T.wallsOf L) (eq : T.wallsOf L = T.wallsOf L') :
    SameClass T (T.twistAll L) (T.twistAll L') :=
  let ⟨_, _, h⟩ := exists_draws hW w.isArc (by simpa using hw)
  (h.sameClass hL).symm.trans ((eq ▸ h).sameClass hL')

/-! ## The product determines the curves -/

/-- The canonical reduction system of a product of twists about disjoint curves consists of these curves. -/
theorem DistinctCurves.closedCrs_twistAll (hL : T.DistinctCurves L) (hW : T.IsWallSystem (T.wallsOf L)) {w}
    (hw : w ∈ T.wallsOf L) : T.closedCrs (T.twistAll L) = T.wallsOf L := by
  have drawn {w} (hw : w ∈ T.wallsOf L) : ∃ φ, IsLift T T φ ∧ T.act φ (T.point w.chord) = T.point w.chord ∧
      T.closedCrs φ = T.closedCrs (T.twistAll L) ∧ T.axis '' T.crs φ = T.wallsOf L := by
    obtain ⟨R, sub, h⟩ := exists_draws hW w.isArc (by simpa using hw)
    have twisting := h.system.isTwisting_const 1
    exact ⟨_, twisting.isLift, twisting.act_point w.isArc fun _ hβ => (sub hβ).2.1, (h.sameClass hL).closedCrs_eq,
      by rw [h.system.crs_multitwist, h.image]⟩
  have all : T.wallsOf L ⊆ T.closedCrs (T.twistAll L) := fun v hv => by
    -- Put the puncture next to another curve, if there is one.
    by_cases alone : T.wallsOf L ⊆ v.walls
    · obtain ⟨γ, hγ, rfl⟩ := v.exists_isCurve
      rw [(sameClass_twistAll (L' := [γ]) hL ⟨by simpa, by simp⟩ hW hv
        ((alone.antisymm (hW.walls_subset hv)).trans (by simp [wallsOf]))).closedCrs_eq]
      exact hγ.closedCrs_twist.superset (Circle.self_mem_walls _)
    obtain ⟨u, hu, other⟩ := Set.not_subset.1 alone
    obtain ⟨φ, hφ, fixed, eq, image⟩ := drawn hu
    obtain ⟨γ, hγ, rfl⟩ := image.superset hv
    exact eq ▸ (u.isArc.mem_curvesOver_of_mem_crs hφ fixed hγ fun beside =>
      other (Circle.mem_walls_symm (by simpa using (u.isArc.curvesOver_walls.superset beside).2.2))).2.2
  obtain ⟨φ, hφ, fixed, eq, image⟩ := drawn hw
  have here : T.point w.chord ∈ T.wallsOf L := by simpa using hw
  refine Set.Subset.antisymm ?_ all
  rw [← eq] at all ⊢
  rw [← (isWallSystem_closedCrs hφ).image_curvesOver w.isArc (all here), w.isArc.curvesOver_closedCrs hφ fixed
    (all here)]
  rintro _ ⟨γ, hγ | hγ, rfl⟩
  exacts [(hW.pushOffs_subset w.isArc here hγ).2.2, image.subset ⟨γ, hγ, rfl⟩]

private theorem circle_mem_walls_axis (hγ : T.IsCurve γ) (hψ : IsLift T T' ψ) (x : T.Circle) :
    hψ.circle x ∈ (T'.axis (ψ * γ * ψ⁻¹)).walls ↔ x ∈ (T.axis γ).walls := by
  have := hψ.isClosed
  have walls {T : Triangulation} (x y : T.Circle) : y ∈ x.walls ↔ x.SameCurve y ∨ x.rev.SameCurve y := by
    simp only [Circle.walls, Circle.SameCurve, Set.mem_ofPred_eq, and_or_left, exists_or]
  rw [Circle.walls_eq (hγ.sameCurve_circle_axis hψ).mem_walls, walls, walls, hψ.rev_circle, hψ.sameCurve_circle,
    hψ.sameCurve_circle]

omit [T.IsClosed] in
private theorem conjugates_twistAll (curves : ∀ γ ∈ L, T.IsCurve γ) (hψ : IsLift T T' ψ) :
    IsLift T T (T.twistAll L) ∧ ψ * T.twistAll L * ψ⁻¹ * (T'.twistAll (L.map (ψ * · * ψ⁻¹)))⁻¹ ∈ T'.deck := by
  induction L with
  | nil => exact ⟨.one T, by simp [twistAll]⟩
  | cons γ L ih =>
    obtain ⟨hγ, curves⟩ := List.forall_mem_cons.1 curves
    have first := hγ.conjugates_twist hψ
    exact ⟨hγ.isLift_twist.mul (ih curves).1, by
      simpa [twistAll, mul_assoc] using
        mul_mem first.mem ((first.isLift_right hγ.isLift_twist).conj_mem (ih curves).2)⟩

/-- A class conjugates one product of twists to another if and only if it takes curves to curves. -/
theorem DistinctCurves.closedConjugates_iff (hL : T.DistinctCurves L) (hL' : T'.DistinctCurves L')
    (hW : T.IsWallSystem (T.wallsOf L)) (hW' : T'.IsWallSystem (T'.wallsOf L')) {w w'} (hw : w ∈ T.wallsOf L)
    (hw' : w' ∈ T'.wallsOf L') (hψ : IsLift T T' ψ) : ClosedConjugates T T' ψ (T.twistAll L) (T'.twistAll L') ↔
      ∀ x, hψ.circle x ∈ T'.wallsOf L' ↔ x ∈ T.wallsOf L := by
  have := hψ.isClosed
  obtain ⟨hf, moved⟩ := conjugates_twistAll hL.isCurve hψ
  have hf' := (conjugates_twistAll hL'.isCurve (.one T')).1
  refine ⟨fun h => ?_, fun image => ⟨hψ, ?_⟩⟩
  · rw [← hL.closedCrs_twistAll hW hw, ← hL'.closedCrs_twistAll hW' hw']
    exact h.circle_mem_closedCrs hf hf'
  have walls {γ} (mem : γ ∈ L) := circle_mem_walls_axis (hL.isCurve γ mem) hψ
  have distinct : T'.DistinctCurves (L.map (ψ * · * ψ⁻¹)) :=
    ⟨List.forall_mem_map.2 fun γ mem => (hL.isCurve γ mem).conj hψ, List.pairwise_map.2 <|
      hL.pairwise.imp_of_mem fun hγ hβ new same =>
        new ((walls hγ _).1 (Circle.walls_eq same ▸ (walls hβ _).2 (Circle.self_mem_walls _)))⟩
  obtain ⟨lift, -, p, hp, eq⟩ := SameClass.symm <| sameClass_twistAll hL' distinct hW' hw' <| Set.ext fun x => by
    obtain ⟨x, rfl⟩ := hψ.circle.surjective x
    rw [image]
    simp only [wallsOf, Set.mem_ofPred_eq, List.mem_map]
    exact ⟨fun ⟨γ, mem, h⟩ => ⟨_, ⟨γ, mem, rfl⟩, (walls mem x).2 h⟩,
      fun ⟨_, ⟨γ, mem, eq⟩, h⟩ => ⟨γ, mem, (walls mem x).1 (eq ▸ h)⟩⟩
  rwa [act_mul (hψ.conj hf) hf'.inv, (act_eq_act_iff (hψ.conj hf) lift).2 moved, eq, act_inv hf', mul_inv_cancel_right]

end MappingClasses.Triangulation
