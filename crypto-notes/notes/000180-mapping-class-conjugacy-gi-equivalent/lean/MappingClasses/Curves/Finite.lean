import MappingClasses.Curves.Systems

/-!
# A curve system has few curves

Among the lifts of a system that cut off a given corner of a triangle, one is *outermost*, that is, farthest from the
corner. Every oriented curve of the system is outermost at some corner on its left. So there are at most as many
oriented curves as corners, of which there are `T.size`. This replaces the usual count with the Euler characteristic. It
follows that a chord crosses finitely many lifts of a system, and that the curves of an invariant system have short
orbits.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T : Triangulation} {β γ f : Perm Cusp} {R : Set (Perm Cusp)}

/-- The right ends of the edges that an axis crosses are joined by the triangles in which it cuts off a corner on its
left. -/
private theorem IsHyperbolic.right_ends (h : IsHyperbolic γ) (w : List Bool) {E : Chord} (e : Farey E.1 E.2)
    (first : E.1 ∈ leftOf γ ∧ E.2 ∉ leftOf γ) (last : (walkEdge E w).1 ∈ leftOf γ ∧ (walkEdge E w).2 ∉ leftOf γ) :
    Relation.ReflTransGen (fun y z => ∃ x, FareyTriangle x y z ∧ x ∈ leftOf γ ∧ y ∉ leftOf γ ∧ z ∉ leftOf γ) E.2
      (walkEdge E w).2 := by
  induction w generalizing E with
  | nil => exact .refl
  | cons t w ih =>
    rw [walkEdge_cons] at last ⊢
    have beyond := beyond_walkEdge (farey_turnEdge e t) w
    have ne₁ := ne_of_mem_of_not_mem last.1 first.2
    have ne₂ := ne_of_mem_of_not_mem first.1 last.2
    have ne₃ := ne_of_mem_of_not_mem last.1 last.2
    cases t
    · refine ih (farey_turnEdge e false) ⟨by_contra fun right => ?_, first.2⟩ last
      have ne := ne_of_mem_of_not_mem last.1 right
      have unlinked := h.not_linked first.1 last.1 first.2 right
      generalize walkEdge (turnEdge E false) w = F at *
      dsimp only [turnEdge] at beyond ne unlinked
      by_picture [e.triangle.ccw, beyond, ne, ne₁, unlinked]
    · have right : apex E.1 E.2 ∉ leftOf γ := fun left => by
        have ne := ne_of_mem_of_not_mem left last.2
        have unlinked := h.not_linked first.1 left first.2 last.2
        generalize walkEdge (turnEdge E true) w = F at *
        dsimp only [turnEdge] at beyond
        by_picture [e.triangle.ccw, beyond, ne, ne₂, unlinked]
      exact .head ⟨_, e.triangle, first.1, first.2, right⟩ (ih (farey_turnEdge e true) ⟨first.1, right⟩ last)

namespace Triangulation.IsCurveSystem

variable (hR : T.IsCurveSystem R)
include hR

/-- Every lift is the outermost one that cuts off some corner of some triangle. Otherwise another lift would run on its
right for a whole period. -/
theorem exists_corner (hγ : γ ∈ R) : ∃ x y z, FareyTriangle x y z ∧ x ∈ leftOf γ ∧ y ∉ leftOf γ ∧ z ∉ leftOf γ ∧
    ∀ β ∈ R, x ∈ leftOf β → y ∉ leftOf β → z ∉ leftOf β → leftOf β ⊆ leftOf γ := by
  by_contra! never
  have axis := hR.isHyperbolic hγ
  -- Two cusps on the right of `γ` are hidden if one and the same lift separates both from `γ`.
  let Hidden (y z : Cusp) := ∃ β ∈ R, leftOf γ ⊂ leftOf β ∧ y ∉ leftOf β ∧ z ∉ leftOf β
  obtain ⟨x, y, rung⟩ := axis.exists_isLadderEdge
  obtain ⟨hx, hy⟩ := rung.sides
  have hx' := axis.apply_mem_leftOf.2 hx
  obtain ⟨w, period⟩ := exists_walkEdge (E := (x, y)) (F := (γ x, γ y)) rung.farey (rung.farey.map rung.mem)
    ⟨.inr rung.ahead.1, .inr rung.ahead.2⟩
  have path := axis.right_ends w (E := (x, y)) rung.farey ⟨hx, hy⟩ (period ▸ ⟨hx', mt axis.apply_mem_leftOf.1 hy⟩)
  have hidden : y = (walkEdge (x, y) w).2 ∨ Hidden y (walkEdge (x, y) w).2 := by
    generalize (walkEdge (x, y) w).2 = z at path
    induction path with
    | refl => exact .inl rfl
    | tail _ step ih =>
      obtain ⟨a, triangle, ha, hb, hc⟩ := step
      obtain ⟨β, hβ, ha', hb', hc', outer⟩ := never _ _ _ triangle ha hb hc
      have larger : leftOf γ ⊂ leftOf β := ⟨(hR.subset_total hγ hβ ha ha' hb hb').resolve_right outer, outer⟩
      obtain rfl | ⟨α, hα, larger', hy', hb''⟩ := ih
      · exact .inr ⟨β, hβ, larger, hb', hc'⟩
      exact .inr <| (hR.subset_total hα hβ (larger'.1 ha) ha' hb'' hb').elim
        (fun s => ⟨α, hα, larger', hy', mt (s ·) hc'⟩) fun s => ⟨β, hβ, larger, mt (s ·) hy', hc'⟩
  -- So some lift hides `y` and `γ y`. Then `γ` runs along that lift, and the two are equal after all.
  obtain ⟨β, hβ, larger, hy', hy''⟩ := (period ▸ hidden).resolve_left rung.ahead.1.ne₁₂
  have curve := hR.isCurve β hβ
  obtain ⟨k, eq⟩ := curve.exists_zpow_of_not_crosses (hR.isCurve γ hγ).mem (hR.not_crosses β hβ γ hγ) (larger.1 hx)
    (larger.1 hx') hy' hy''
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := (hR.isCurve γ hγ).eq_of_zpow_eq curve one_ne_zero ((zpow_one γ).trans eq)
  exacts [larger.2 larger.1, curve.isHyperbolic.mem_leftOf_inv.1 hx (larger.1 hx)]

/-- So the oriented curves of a system can be told apart by an edge each. -/
theorem exists_label :
    ∃ label : Perm Cusp → Fin T.size, ∀ γ ∈ R, ∀ β ∈ R, (label γ = label β ↔ T.SameCurve γ β) := by
  let Outermost (x y : Cusp) (γ : Perm Cusp) := γ ∈ R ∧ (x ∈ leftOf γ ∧ y ∉ leftOf γ ∧ apex x y ∉ leftOf γ) ∧
    ∀ β ∈ R, x ∈ leftOf β ∧ y ∉ leftOf β ∧ apex x y ∉ leftOf β → leftOf β ⊆ leftOf γ
  let Labels (γ : Perm Cusp) (e : Fin T.size) := ∃ β, T.SameCurve γ β ∧ Outermost (T.liftEdge e).1 (T.liftEdge e).2 β
  have : Nonempty (Fin T.size) := ⟨⟨0, T.size_pos⟩⟩
  have spec {γ} (hγ : γ ∈ R) : Labels γ (Classical.epsilon (Labels γ)) := Classical.epsilon_spec <| by
    obtain ⟨x, y, z, triangle, hx, hy, hz, outer⟩ := hR.exists_corner hγ
    obtain ⟨δ, hδ, eqx, eqy⟩ := (T.over_under triangle.farey).exists_deck (T.over_liftEdge _)
    have order := preservesOrder_of_mem hδ
    refine ⟨T.under x y, _, ⟨δ, hδ, rfl⟩, hR.conj_mem γ hγ δ hδ, ?_⟩
    rw [← eqx, ← eqy, (triangle.map (deck_le_modular hδ)).apex_eq, ← preserves_iff.1 (hR.preserves hδ),
      forall_mem_conjSet]
    simp only [apply_mem_leftOf_conj order, leftOf_conj_subset order, and_imp]
    exact ⟨⟨hx, hy, hz⟩, outer⟩
  refine ⟨fun γ => Classical.epsilon (Labels γ), fun γ hγ β hβ => ⟨fun eq => ?_, fun same => congrArg _ ?_⟩⟩
  · obtain ⟨γ', same, mem, cuts, outer⟩ := spec hγ
    obtain ⟨β', same', mem', cuts', outer'⟩ := (congrArg (Labels β) eq).mpr (spec hβ)
    exact same.trans (hR.eq_of_leftOf_eq mem mem' ((outer' _ mem cuts).antisymm (outer _ mem' cuts')) ▸ same'.symm)
  · exact funext fun e => propext (exists_congr fun α => and_congr_left' ⟨same.symm.trans, same.trans⟩)

/-- **A curve system has at most as many oriented curves as the triangulation has oriented edges.** -/
theorem length_le {L : List (Perm Cusp)} (mem : ∀ γ ∈ L, γ ∈ R) (distinct : L.Pairwise fun γ β => ¬ T.SameCurve γ β) :
    L.length ≤ T.size := by
  obtain ⟨label, spec⟩ := hR.exists_label
  have : (L.map label).Nodup :=
    List.pairwise_map.2 (distinct.imp_of_mem fun hγ hβ => mt (spec _ (mem _ hγ) _ (mem _ hβ)).1)
  simpa using this.length_le_card

/-- Among `size + 1` lifts of a system, two belong to the same oriented curve. -/
theorem exists_sameCurve (γ : ℕ → Perm Cusp) (mem : ∀ i ≤ T.size, γ i ∈ R) :
    ∃ i j, i < j ∧ j ≤ T.size ∧ T.SameCurve (γ i) (γ j) := by
  by_contra! distinct
  have := hR.length_le (L := (List.range (T.size + 1)).map γ) (by simpa [Nat.lt_succ_iff] using mem) <|
    List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun _ hj lt => distinct _ _ lt (by grind))
  simp at this

/-- A curve system is given by a short list, with one lift for each curve. -/
theorem exists_list : ∃ L : List Lift, L.length ≤ T.size ∧ R = T.curves L ∧
    L.Pairwise fun γ β => ¬ T.SameCurve γ.1 β.1 ∧ ¬ T.SameCurve γ.1⁻¹ β.1 := by
  by_contra! none
  let Good (L : List Lift) := (∀ γ ∈ L, γ.1 ∈ R) ∧ L.Pairwise fun γ β => ¬ T.SameCurve γ.1 β.1 ∧ ¬ T.SameCurve γ.1⁻¹ β.1
  have short {L} (good : Good L) : L.length ≤ T.size := L.length_map (·.1) ▸
    hR.length_le (List.forall_mem_map.2 good.1) (List.pairwise_map.2 (good.2.imp And.left))
  suffices ∀ n, ∃ L, L.length = n ∧ Good L from (this (T.size + 1)).elim fun L ⟨_, good⟩ => by have := short good; omega
  refine Nat.rec ⟨[], rfl, nofun, .nil⟩ fun n ⟨L, length, good⟩ => ?_
  obtain ⟨γ, hγ, new⟩ := Set.not_subset.1 fun all : R ⊆ T.curves L => none L (short good)
    (all.antisymm (curves_eq_saturate ▸ hR.saturate_subset fun _ ⟨β, mem, eq⟩ => eq ▸ good.1 β mem)) good.2
  refine ⟨L ++ [⟨γ, deck_le_lifts (hR.isCurve γ hγ).mem⟩], by simpa,
    List.forall_mem_append.2 ⟨good.1, List.forall_mem_singleton.2 hγ⟩, List.pairwise_append.2 ⟨good.2, by simp, ?_⟩⟩
  exact fun β mem => List.forall_mem_singleton.2 (not_or.1 fun same => new ⟨β, mem, same⟩)

/-- A chord crosses only finitely many lifts of a curve system. -/
theorem finite_separates (x y : Cusp) : {γ ∈ R | Separates γ x y}.Finite := by
  obtain ⟨L, -, rfl, -⟩ := hR.exists_list
  have one {γ} (h : T.IsCurve γ) := T.finite_separates h.mem h.isHyperbolic x y
  refine (L.finite_toSet.biUnion fun γ mem =>
    have h := hR.isCurve _ (mem_curves mem); (one h).union (one h.inv)).subset ?_
  exact fun β ⟨⟨γ, mem, same⟩, separates⟩ => Set.mem_biUnion mem (same.imp (⟨·, separates⟩) (⟨·, separates⟩))

theorem finite_between (x y : Cusp) : {γ ∈ R | x ∈ leftOf γ ∧ y ∉ leftOf γ}.Finite :=
  (hR.finite_separates x y).subset fun _ ⟨mem, hx, hy⟩ => ⟨mem, fun same => hy (same.1 hx)⟩

private theorem exists_period_of_mapsTo (hf : IsLift T T f) (h : ∀ γ ∈ R, f * γ * f⁻¹ ∈ R) (hγ : γ ∈ R) :
    (∀ n : ℕ, f ^ n * γ * (f ^ n)⁻¹ ∈ R) ∧ ∃ n, 0 < n ∧ n ≤ T.size ∧ T.SameCurve γ (f ^ n * γ * (f ^ n)⁻¹) := by
  have mem (n : ℕ) : f ^ n * γ * (f ^ n)⁻¹ ∈ R :=
    n.rec (by simpa) fun n ih => by simpa [pow_succ', mul_assoc] using h _ ih
  obtain ⟨i, j, lt, le, same⟩ := hR.exists_sameCurve _ fun n _ => mem n
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  exact ⟨mem, n, by omega, by omega, by simpa [pow_add, mul_assoc] using same.conj (hf.pow i).inv⟩

/-- A class that preserves the system brings each oriented curve back within `size` steps. -/
theorem exists_period (hf : IsLift T T f) (h : Preserves f R) (hγ : γ ∈ R) :
    ∃ n, 0 < n ∧ n ≤ T.size ∧ T.SameCurve γ (f ^ n * γ * (f ^ n)⁻¹) :=
  (hR.exists_period_of_mapsTo hf (fun γ => (h γ).2) hγ).2

/-- Reducing curves have finite orbits. -/
theorem hasFiniteOrbit (hf : IsLift T T f) (h : Preserves f R) (hγ : γ ∈ R) : T.HasFiniteOrbit f γ :=
  ⟨hR.isCurve γ hγ, (hR.exists_period hf h hγ).imp fun _ h => ⟨h.1, h.2.2⟩⟩

/-- A class that maps a system into itself maps it onto itself. -/
theorem preserves_of_mapsTo (hf : IsLift T T f) (h : ∀ γ ∈ R, f * γ * f⁻¹ ∈ R) : Preserves f R := fun γ => by
  refine ⟨fun image => ?_, h γ⟩
  obtain ⟨mem, _ | n, pos, -, same⟩ := hR.exists_period_of_mapsTo hf h image
  · omega
  exact hR.mem_of_sameCurve (mem n) (by simpa [pow_succ', mul_assoc] using same.symm.conj hf.inv)

end Triangulation.IsCurveSystem

/-- An increasing sequence of curve systems grows at most `size` times. -/
theorem Triangulation.le_size_of_ssubset {R : ℕ → Set (Perm Cusp)} {n : ℕ} (hR : ∀ i ≤ n, T.IsCurveSystem (R i))
    (grows : ∀ i < n, R i ⊂ R (i + 1)) : n ≤ T.size := by
  by_contra! long
  choose! γ mem new using fun i lt => Set.exists_of_ssubset (grows i lt)
  have mono {i j} (le : i ≤ j) (hj : j ≤ n) : R i ⊆ R j :=
    (strictMonoOn_Iic_of_lt_succ grows).monotoneOn (le.trans hj) hj le
  obtain ⟨i, j, lt, le, same⟩ := (hR n le_rfl).exists_sameCurve γ fun i le => mono (by omega) le_rfl (mem i (by omega))
  exact new j (by omega) ((hR j (by omega)).mem_of_sameCurve (mono lt (by omega) (mem i (by omega))) same)

end MappingClasses
