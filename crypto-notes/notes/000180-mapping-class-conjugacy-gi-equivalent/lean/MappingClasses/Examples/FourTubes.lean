import MappingClasses.Examples.Ends

/-!
# The closed surface of genus three is two spheres joined by four tubes

We take four edges of a triangulation that bound a quadrilateral, and touch at the vertex without crossing. They close
up to disjoint curves, and the only relation between these in homology is that their sum vanishes. The ends of a piece
also have the sum zero, so there are at most two pieces. Their Euler characteristics show that there are two, both
planar.
-/

noncomputable section

namespace MappingClasses.Examples

open Equiv Finset Triangulation

variable {T : Triangulation} [T.IsClosed] {a b : Chord}

/-! ## Edges as curves -/

/-- Two disjoint arcs that do not cross at the vertex close up to disjoint curves. -/
theorem not_transverse_of_apart (ha : T.IsArc a) (hb : T.IsArc b) (apart : T.Apart a b)
    (left : T.point b ∈ (T.point a).side) (left' : (T.point b).rev ∈ (T.point a).side) :
    ∀ y ∈ (T.point b).walls, ¬ (T.wall a).Transverse y := by
  have runs := ha.runsBeside
  have hyperbolic := ha.isCurve_beside.isHyperbolic
  have stays {c : Chord} (hc : c ∈ T.arcs {b}) (start : c.1 ∈ leftOf (T.beside a)) : c.2 ∈ leftOf (T.beside a) := by
    by_contra leaves
    obtain ⟨k, eq | linked⟩ := runs.of_separates ha.isCurve_beside.apply_ne start leaves
    · have mem : (a.1, (T.beside a ^ (-k)) c.2) ∈ T.arcs {b} :=
        SameArc.mem_arcs ⟨_, zpow_mem runs.mem (-k), by simp [eq], rfl⟩ hc
      rw [← hyperbolic.zpow_apply_mem_leftOf (-k)] at leaves
      generalize (T.beside a ^ (-k)) c.2 = z at mem leaves
      have back : T.SameArc a.swap (a.1, (T.beside a)⁻¹ a.1) := ⟨_, inv_mem runs.mem, by simp [← ha.beside_apply], rfl⟩
      have here := runs.mem_leftOf
      have ahead := hyperbolic.ccw_left here leaves
      have behind := hyperbolic.ccw_left (hyperbolic.inv_apply_mem_leftOf.2 here) leaves
      rw [show T.beside a ((T.beside a)⁻¹ a.1) = a.1 by simp] at behind
      have order := ccw_point (ha.swap.congr back) (hb.of_mem_arcs mem) runs.isArc (by by_picture [behind])
        (by by_picture [ahead]) runs.ccw_loop
      rw [← back.point_eq, ha.point_swap, ha.beside_apply] at order
      obtain eq | eq := (hb.mem_arcs_iff_point (hb.of_mem_arcs mem)).1 mem
      exacts [Ccw.asymm left (eq ▸ order.rotate.rotate), Ccw.asymm left' (eq ▸ order.rotate.rotate)]
    · exact (apart_of_mem_arcs (fun _ eq => eq ▸ apart) hc).symm _ (zpow_mem runs.mem k) (ha.beside_apply ▸ linked)
  have avoids : T.Avoids (T.beside a) b :=
    avoids_iff_forall_mem_arcs.2 fun c hc => ⟨stays hc, stays (swap_mem_arcs hc)⟩
  exact fun y hy => avoids.not_transverse hb runs.mem hyperbolic ha.push_wall_eq_beside (walls_wall (T := T) b ▸ hy)

/-- The `i`-th edge at the vertex, counted clockwise. -/
def nthEdge (T : Triangulation) (i : ℕ) : Fin T.size := ((T.next * T.rev) ^ i) ⟨0, T.size_pos⟩

/-- Counting crossings with weighted edges is a homomorphism on the fundamental group of the closed surface. -/
theorem exists_hom_pi {c : Fin T.size → Multiplicative ℤ} (hc : T.IsCocycle c) :
    ∃ χ : T.pi →* Multiplicative ℤ, ∀ γ : T.deck, χ (T.fill γ) = T.holonomy c γ.1 := by
  have kills : T.contractible ≤ hc.hom.ker.map T.deck.subtype := (Subgroup.closure_le _).2 fun γ ⟨mem, p, fixed⟩ => by
    have single : T.IsTransversal {p} := fun x =>
      ⟨p, ⟨mem_singleton_self p, puncture_eq_iff.2 (T.exists_deck_apply p x)⟩, fun _ h => mem_singleton.1 h.1⟩
    have zero : T.holonomy c (T.loop p) = 1 :=
      (sum_singleton (fun p => (T.holonomy c (T.loop p)).toAdd) p).symm.trans <|
        single.sum_loop_eq_zero (χ := fun γ => (T.holonomy c γ).toAdd) fun _ hγ _ => hc.holonomy_mul hγ
    obtain ⟨k, eq⟩ := exists_eq_zpow_loop mem fixed
    exact ⟨⟨γ, mem⟩, show T.holonomy c γ = 1 by rw [eq, hc.holonomy_zpow (T.loop_mem p), zero, one_zpow], rfl⟩
  have ker : T.fill.ker ≤ hc.hom.ker := fun γ one =>
    (Subgroup.mem_map_iff_mem T.deck.subtype_injective).1 (kills ((push_eq_one_iff γ.2).1 (congrArg Subtype.val one)))
  have onto : Function.Surjective T.fill := fun p => let ⟨γ, mem, eq⟩ := mem_pi_iff.1 p.2; ⟨⟨γ, mem⟩, Subtype.ext eq⟩
  exact ⟨T.fill.liftOfSurjective onto ⟨hc.hom, ker⟩, T.fill.liftOfRightInverse_comp_apply _ _ _⟩

/-- The edges as points of the circle: their order, their reverses, and their crossings with weighted edges. -/
theorem exists_edges {n : ℕ} (valence : MulAction.period (T.next * T.rev) (nthEdge T 0) = n) : ∃ v : ℕ → Cusp,
    (∀ i, T.IsArc (⊤, v i)) ∧ (∀ i j, T.Apart (⊤, v i) (⊤, v j)) ∧
    (∀ {i j k}, i < j → j < k → k < n → Ccw (T.point (⊤, v k)) (T.point (⊤, v j)) (T.point (⊤, v i))) ∧
    ∀ {i j}, nthEdge T j = T.rev (nthEdge T i) → (T.point (⊤, v i)).rev = T.point (⊤, v j) ∧
      ∃ γ : T.deck, (T.fill γ).1 = (T.point (⊤, v i)).push ∧ ∀ c : Fin T.size → Multiplicative ℤ, T.IsCocycle c →
        T.holonomy c γ.1 = T.readAround c (nthEdge T 0) (i + 1) * (T.readAround c (nthEdge T 0) j)⁻¹ := by
  obtain ⟨v, first, last, step⟩ := Over.base.exists_clockwise valence
  have edge (i : ℕ) := (step i).1.farey
  have arc (i : ℕ) : T.IsArc (⊤, v i) := isArc_of_farey (edge i)
  have order {i j : ℕ} (lt : i < j) : Ccw ⊤ (v j) (v i) := by
    induction lt with
    | refl => exact (step i).2.ccw.rotate
    | step _ ih => exact (step _).2.ccw.rotate.trans ih
  refine ⟨v, arc, fun i j => apart_of_farey (edge i) (edge j),
    fun {i j k} ij jk kn => ccw_point (arc k) (arc j) (arc i) (order jk) (order ij) ?_,
    fun {i j} reverse => ?_⟩
  · have around := (ccw_apply_iff_of_apply_eq (T.loop_mem ⊤) (T.loop_apply_self ⊤) _ _).2 (order kn)
    rw [last, ← first] at around
    obtain rfl | pos := i.eq_zero_or_pos
    exacts [around, (order pos).trans around]
  obtain ⟨γ, mem, top, tip⟩ := Over.exists_deck (reverse ▸ (step j).1 : T.Over ⊤ (v j) (T.rev (nthEdge T i)))
    (step i).1.rev
  refine ⟨(arc i).point_swap.symm.trans (SameArc.point_eq (a := (⊤, v j)) ⟨γ, mem, top, tip⟩).symm, ⟨γ, mem⟩,
    wall_top (T := T) _ ▸ ((arc i).push_wall mem top).symm, fun c hc => ?_⟩
  have read (i : ℕ) : T.develop c ⊤ (v i) = T.readAround c (nthEdge T 0) i := by
    induction i with
    | zero => exact first ▸ hc.develops.base
    | succ i ih => rw [hc.develops.next (step i).2, hc.develops.rev (step i).1, ih, readAround_succ]; rfl
  rw [eq_mul_inv_iff_mul_eq, ← read, ← read, ← hc.develop_apply mem (edge j), top, tip, hc.develops.next (step i).2]

/-! ## Four curves with one relation -/

/-- The four curves `w k` are disjoint, and no combination of them vanishes in homology unless its coefficients
agree. -/
structure AreFourTubes (w : Fin 4 → T.Circle) : Prop where
  system : T.IsWallSystem {x | ∃ k, x ∈ (w k).walls}
  homology : ∀ j, ∃ χ : T.pi →* Multiplicative ℤ,
    ∀ k, (χ ⟨_, (w k).push_mem_pi⟩).toAdd = (if k = j then 1 else 0) - if k = 0 then 1 else 0

/-- In genus `3` such curves cut the surface into two spheres with four ends, and each curve joins the two. -/
theorem AreFourTubes.exists_pieces {w : Fin 4 → T.Circle} (h : AreFourTubes w) (size : T.size = 30) {I E : Type}
    {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}
    (C : ClosedCut T {x | ∃ k, x ∈ (w k).walls} piece pieceOf cusp opp) :
    ∃ (σ : Fin 2 → I) (e : Fin 2 × Fin 4 ≃ E), Function.Injective σ ∧ (∀ s, (piece (σ s)).size = 12) ∧
      ∀ x, pieceOf (e x) = σ x.1 ∧ opp (e x) = e (x.1.rev, x.2) := by
  classical
  let side (x : Fin 2 × Fin 4) := if x.1 = 0 then w x.2 else (w x.2).rev
  have mem (x) : side x ∈ (w x.2).walls := by
    simp only [side]
    split
    exacts [Circle.self_mem_walls _, Circle.rev_mem_walls (Circle.self_mem_walls _)]
  choose e same unique using fun x => C.existsUnique (side x) ⟨_, mem x⟩
  choose χ values using h.homology
  let value (j : Fin 4) (x : Fin 2 × Fin 4) : ℤ :=
    (if x.1 = 0 then 1 else -1) * ((if x.2 = j then 1 else 0) - if x.2 = 0 then 1 else 0)
  have values (j x) : (χ j (C.atlas.side (e x))).toAdd = value j x := by
    have conj := isConj_iff_eq.1 <| (χ j).map_isConj <|
      (Circle.isConj_iff_sameCurve (s := C.atlas.side (e x)) (t := ⟨_, (side x).push_mem_pi⟩) (C.chart_loop ..) rfl).2
        (same x)
    have reversed : (⟨_, (w x.2).rev.push_mem_pi⟩ : T.pi) = ⟨_, (w x.2).push_mem_pi⟩⁻¹ :=
      Subtype.ext (Circle.push_rev _)
    simp only [conj, value, side, ← values]
    by_cases front : x.1 = 0 <;> simp [front, reversed]
  obtain ⟨e, rfl⟩ : ∃ e' : _ ≃ E, e = e' := ⟨.ofBijective e ⟨fun x y eq =>
    (by decide : ∀ x y, (∀ j, value j x = value j y) → x = y) x y fun j => by rw [← values, ← values, eq], fun x => by
      obtain ⟨k, p, hp, eq | eq⟩ := C.wall_mem (pieceOf x) (cusp x)
      exacts [⟨_, (unique (0, k) x (.symm ⟨p, hp, eq⟩)).symm⟩, ⟨_, (unique (1, k) x (.symm ⟨p, hp, eq⟩)).symm⟩]⟩, rfl⟩
  have opposite (x) : opp (e x) = e (x.1.rev, x.2) := unique _ _ <| (C.sameCurve_opp _).trans <| by
    have : side (x.1.rev, x.2) = (side x).rev := match x with | (0, _) => rfl | (1, _) => (Circle.rev_rev _).symm
    exact this ▸ (same x).rev
  have ends (i : I) := (C.hasEnds i).comp (e.subtypeEquiv (p := fun x => pieceOf (e x) = i) fun _ => .rfl)
  -- The ends of a piece add up to zero in homology.
  have balance (i : I) (j : Fin 4) :
      ((if pieceOf (e (0, j)) = i then 1 else 0) - if pieceOf (e (1, j)) = i then 1 else 0) =
      ((if pieceOf (e (0, 0)) = i then 1 else 0) - if pieceOf (e (1, 0)) = i then 1 else 0 : ℤ) := by
    have zero : ∑ x, (if pieceOf (e x) = i then 1 else 0) * value j x = 0 := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter, sum_subtype (p := fun x => pieceOf (e x) = i) _ (by simp)]
      refine .trans (sum_congr rfl fun x _ => ?_) ((ends i).sum_loop_eq_zero (χ := fun γ => (χ j (C.chart i γ)).toAdd)
        fun _ hγ _ hδ => by rw [C.chart_mul hγ hδ, map_mul]; rfl)
      obtain ⟨x, rfl⟩ := x
      exact (values j x).symm
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, value, mul_sub, mul_ite (_ = j),
      mul_ite ((_ : Fin 4) = 0), mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at zero
    omega
  have := C.finite
  have := Fintype.ofFinite I
  have large (i : I) : 6 * #{x | pieceOf (e x) = i} ≤ (piece i).size + 12 := by
    simpa only [(ends i).vertices_eq, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      (piece i).six_mul_vertices_le
  have total (s : Finset I) : ∑ i ∈ s, (piece i).size ≤ 24 :=
    (sum_le_sum_of_subset s.subset_univ).trans (by have := C.sum_size; omega)
  have two : pieceOf (e (1, 0)) ≠ pieceOf (e (0, 0)) := fun one => by
    have stays (x : E) : pieceOf (opp x) = pieceOf x := by
      obtain ⟨⟨s, k⟩, rfl⟩ := e.surjective x
      have : pieceOf (e (1, k)) = pieceOf (e (0, k)) :=
        by_contra fun ne => by simpa [one, ne] using balance (pieceOf (e (0, k))) k
      rw [opposite]
      match s with | 0 => exact this | 1 => exact this.symm
    have all (i : I) : i = pieceOf (e (0, 0)) := C.atlas.connected (fun i _ => i = pieceOf (e (0, 0)))
      (fun _ _ _ _ => id) (fun x _ _ _ => (stays x).trans) _ 1 i 1 rfl
    have := large (pieceOf (e (0, 0)))
    rw [filter_true_of_mem fun _ _ => all _, show #(univ : Finset (Fin 2 × Fin 4)) = 8 from rfl] at this
    have := sum_singleton (fun i => (piece i).size) _ ▸ total {pieceOf (e (0, 0))}
    omega
  have sorted : ∀ x, pieceOf (e x) = pieceOf (e (x.1, 0))
    | (0, k) => by have := balance (pieceOf (e (0, 0))) k; grind only
    | (1, k) => by have := balance (pieceOf (e (1, 0))) k; grind only
  have injective : Function.Injective fun s => pieceOf (e (s, 0)) := by
    simp only [Function.Injective, Fin.forall_fin_two, two, two.symm, false_imp_iff, imp_self, and_self]
  have each (s : Fin 2) : 12 ≤ (piece (pieceOf (e (s, 0)))).size := by
    have := large (pieceOf (e (s, 0)))
    rw [filter_congr (q := fun x => x.1 = s) fun x _ => sorted x ▸ injective.eq_iff,
      (by decide : ∀ s : Fin 2, #{x : Fin 2 × Fin 4 | x.1 = s} = 4)] at this
    omega
  have both := sum_pair (f := fun i => (piece i).size) two ▸ total {pieceOf (e (1, 0)), pieceOf (e (0, 0))}
  exact ⟨_, e, injective, Fin.forall_fin_two.2 (by have := each 0; have := each 1; omega), fun x =>
    ⟨sorted x, opposite x⟩⟩

/-! ## The surface -/

/-- A dodecagon whose sides are glued to a surface of genus `3`. -/
def dodecagon : Fan :=
  ⟨12, ([4, 7, 9, 5, 0, 3, 11, 1, 10, 2, 8, 6].getD · 0), by decide, by decide, by decide, by decide⟩

/-- The surface of genus `3`. -/
abbrev genusThree : Triangulation := dodecagon.T

theorem genusThree_type : genusThree.vertices = 1 ∧ genusThree.genus = 3 := by
  have one : genusThree.vertices = 1 := dodecagon.vertices_eq_one fun i hi =>
    ((by decide : ∀ i < 12, ∃ k < 12, dodecagon.glued^[k] 0 = i) i hi).imp fun _ => And.right
  exact ⟨one, by rw [genus, one]; rfl⟩

instance : genusThree.IsClosed := ⟨genusThree_type.1, by rw [genusThree_type.2]; decide⟩

/-- The first three sides of the dodecagon, and the diagonal that cuts them off, leave the vertex as these edges, in the
numbering of `nthEdge`. -/
private def leaves : Fin 4 → ℕ := ![0, 5, 12, 17]

/-- They return as these edges. -/
private def returns : Fin 4 → ℕ := ![4, 10, 16, 28]

/-- For `j ≠ 0`, a closed path through the tubes `0` and `j`. Its edges are numbered as in the triangulation. -/
private def path : Fin 4 → List ℕ := ![[], [8, 16], [8, 16, 22], [8]]

theorem exists_areFourTubes : ∃ w : Fin 4 → genusThree.Circle, AreFourTubes w := by
  obtain ⟨v, arc, apart, order, reverse⟩ := exists_edges (T := genusThree) (n := 30) <|
    (MulAction.period_le_of_fixed (by decide) (by decide +kernel)).antisymm
      (MulAction.le_period (genusThree.valence_pos _) fun k pos lt => by revert pos; revert k; decide +kernel)
  have ends (k : Fin 4) := reverse (i := leaves k) (j := returns k) (by revert k; decide +kernel)
  refine ⟨fun k => genusThree.point (⊤, v (leaves k)), ⟨fun x ⟨k, h⟩ => ⟨k, Circle.rev_mem_walls h⟩,
    fun x ⟨k, h⟩ p hp => ⟨k, Circle.apply_mem_walls hp h⟩, fun x ⟨k, hx⟩ y ⟨l, hy⟩ cross => ?_⟩, fun j => ?_⟩
  · obtain ⟨_, ⟨p, hp, rfl⟩, cross⟩ := cross.exists_of_mem_walls (Circle.mem_walls_symm hx)
    replace hy := Circle.apply_mem_walls hp hy
    obtain rfl | ne := eq_or_ne k l
    · exact Circle.not_transverse_of_mem_walls hy cross
    have outside (i) (hi : i ∈ [leaves l, returns l]) :
        genusThree.point (⊤, v i) ∈ (genusThree.point (⊤, v (leaves k))).side := by
      show Ccw ..
      rw [(ends k).1]
      obtain ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ := (by decide : ∀ k l, k ≠ l → ∀ i ∈ [leaves l, returns l],
        i < leaves k ∧ leaves k < returns k ∧ returns k < 30 ∨ leaves k < returns k ∧ returns k < i ∧
          i < 30) k l ne i hi
      exacts [(order h₁ h₂ h₃).rotate, (order h₁ h₂ h₃).rotate.rotate]
    exact not_transverse_of_apart (arc _) (arc _) (apart _ _)
      (outside _ (by simp)) ((ends l).1 ▸ outside _ (by simp)) _ hy ((wall_top (T := genusThree) _).symm ▸ cross)
  · let c (j : Fin 4) (e : Fin genusThree.size) : Multiplicative ℤ :=
      .ofAdd ((path j).count e.val - (path j).count (genusThree.rev e).val)
    have hc : genusThree.IsCocycle (c j) := fun e => by
      simp only [c, genusThree.rev_rev]
      exact (neg_sub (α := ℤ) ..).symm
    obtain ⟨χ, values⟩ := exists_hom_pi hc
    refine ⟨χ, fun k => ?_⟩
    obtain ⟨γ, push, crossings⟩ := (ends k).2
    simp only [← push]
    rw [values γ, crossings _ hc]
    clear * -
    revert j k
    decide +kernel

end MappingClasses.Examples
