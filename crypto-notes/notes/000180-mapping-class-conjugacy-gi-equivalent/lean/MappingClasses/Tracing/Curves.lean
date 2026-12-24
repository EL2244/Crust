import MappingClasses.Compute.Lifts
import MappingClasses.Tracing.Axes
import MappingClasses.Tracing.Count
import MappingClasses.Tracing.Small

/-!
# Curves and their coordinates

One can pass in polynomial time from a list of disjoint curves to the normal coordinates of their system, and back. On
the way back it is enough to follow the last strand in each corner of each triangle, because no two curves are
parallel.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Strand

variable {A : Type} {e : A → Tree}

namespace Triangulation

open Classical in
/-- The normal coordinates of one curve. -/
def codeOfCurve (T : Triangulation) (γ : Lift) : SystemCode :=
  let β : Lift := if ⊤ ∈ leftOf γ.1 then γ⁻¹ else γ
  List.ofFn fun e => ⟨T.crossings ⊤ (β.1 (β.1 ⊤)) e - T.crossings ⊤ (β.1 ⊤) e⟩

variable {T : Triangulation} {R : Set (Perm Cusp)} {x y : Cusp}

theorem IsCurve.codeOfCurve_eq {γ : Lift} (h : T.IsCurve γ.1) : T.codeOfCurve γ = T.systemCode (T.saturate {γ.1}) := by
  unfold codeOfCurve
  split_ifs with left
  · rw [show T.saturate {γ.1} = T.saturate {γ.1⁻¹} by simp [saturate, or_comm]]
    exact (h.inv.systemCode_eq fun right => h.isHyperbolic.mem_leftOf_inv.1 right left).symm
  · exact (h.systemCode_eq left).symm

/-- Each position on an edge belongs to a curve, which is found by following it. -/
theorem IsCurveSystem.exists_follow_eq (h : T.IsCurveSystem R) (edge : Farey x y) {k : ℕ}
    (lt : k < T.edgeLoad (T.systemCode R) (T.under x y)) :
    ∃ γ ∈ R, T.follow (T.systemCode R) (x, y) k = (γ x, γ y) := by
  rw [← h.strandCode_eq, h.isSideFamily.edgeLoad_eq edge] at lt
  obtain ⟨s, hs, rfl⟩ := h.isSideFamily.exists_position_eq lt
  rw [across_ofAxis] at hs
  obtain ⟨γ, ⟨hγ, hx, hy⟩, rfl⟩ := hs
  exact ⟨γ, hγ, h.follow_eq hγ edge hx hy⟩

/-- Every curve is found from the last position in some corner. -/
theorem IsCurveSystem.exists_follow_corner (h : T.IsCurveSystem R) {γ : Perm Cusp} (hγ : γ ∈ R) : ∃ x y, Farey x y ∧
    T.cornerLoad (T.systemCode R) (T.under x y) ≠ 0 ∧
    T.follow (T.systemCode R) (x, y) (T.cornerLoad (T.systemCode R) (T.under x y) - 1) = (γ x, γ y) := by
  obtain ⟨x, y, z, t, hx, hy, hz, last⟩ := h.exists_corner hγ
  have family := h.isSideFamily
  have hs : ofAxis γ ∈ across (ofAxis '' R) x y := across_ofAxis ▸ ⟨γ, ⟨hγ, hx, hy⟩, rfl⟩
  have lt := (family.position_lt_corner_iff (z := z) hs).2 (ite_eq_right hz)
  have load := h.strandCode_eq ▸ family.cornerLoad_eq t
  refine ⟨x, y, t.farey, by omega, .trans (congrArg _ ?_) (h.follow_eq hγ t.farey hx hy)⟩
  obtain ⟨s, hs', eq⟩ := family.exists_position_eq (x := x) (y := y) (k := corner (ofAxis '' R) x y z - 1)
    (by have := family.ncard_across_eq x y z; omega)
  have turns := (family.position_lt_corner_iff (z := z) hs').1 (by omega)
  obtain ⟨β, ⟨hβ, hx', hy'⟩, rfl⟩ := across_ofAxis ▸ hs'
  obtain same | nearer := (ofAxis_le_iff.2 (last β hβ hx' hy' (by simpa [ofAxis] using turns))).eq_or_lt
  · rw [← same, eq, load]
  · have := family.position_lt_position hs' nearer
    omega

end Triangulation

open Triangulation in
/-- The coordinates of a curve system can be computed from a list of its curves, which may have repetitions. -/
theorem canFind_systemCode : CanFind (fun ((T, L) : Triangulation × List Lift) => T.IsCurveSystem (T.curves L))
    fun (T, L) (code : SystemCode) => code = T.systemCode (T.curves L) := by
  refine ⟨fun (T, L) => T.addCodes (L.map T.codeOfCurve), by polytime, fun (T, L) h => ?_⟩
  change T.IsCurveSystem _ at h
  have curve {γ} (hγ : γ ∈ L) := h.isCurve _ (mem_curves hγ)
  have system {γ} (hγ : γ ∈ L) := (curve hγ).isCurveSystem
  dsimp only
  rw [List.map_congr_left fun γ hγ => (curve hγ).codeOfCurve_eq.trans (system hγ).strandCode_eq.symm, ← h.strandCode_eq]
  refine (addCodes_eq _ L (fun γ hγ => (system hγ).isSideFamily) ?_ fun β hβ γ hγ eq x y edge s hs => ?_).trans
    (congrArg _ (Set.ext fun s => ?_))
  -- Two curves with a common strand are the same.
  · rintro β hβ γ hγ _ ⟨α, hα, rfl⟩ ⟨α', hα', eq⟩
    obtain rfl := ((system hγ).isCurve _ hα').eq_of_leftOf_eq ((system hβ).isCurve _ hα)
      ((ofAxis_le_iff.1 eq.le).antisymm (ofAxis_le_iff.1 eq.ge))
    refine Set.image_mono ((system hγ).saturate_subset (Set.singleton_subset_iff.2 ?_))
    obtain ⟨_, rfl, same | same⟩ := hα
    exacts [(system hγ).mem_of_sameCurve hα' same.symm,
      (system hγ).inv_mem_iff.1 ((system hγ).mem_of_sameCurve hα' same.symm)]
  -- So are two curves with the same coordinates, since their strands can be found from these.
  · have lt := (system hβ).isSideFamily.position_add_position_neg hs
    rw [← (system hβ).isSideFamily.edgeLoad_eq edge, eq, (system hγ).strandCode_eq] at lt
    obtain ⟨α, ⟨hα, hx, hy⟩, rfl⟩ := across_ofAxis ▸ hs
    obtain ⟨α', hα', same⟩ := (system hγ).exists_follow_eq edge
      (k := position (ofAxis '' T.saturate {β.1}) (ofAxis α) x y) (by omega)
    rw [← (system hγ).strandCode_eq, ← eq, (system hβ).strandCode_eq, (system hβ).follow_eq hα edge hx hy] at same
    exact ⟨α', hα', congrArg _ (deck_ext ((system hβ).isCurve _ hα).mem ((system hγ).isCurve _ hα').mem edge.ne
      (congrArg Prod.fst same) (congrArg Prod.snd same)).symm⟩
  · exact ⟨fun ⟨a, ha, c, ⟨_, rfl, same⟩, eq⟩ => ⟨c, ⟨a, ha, same⟩, eq⟩,
      fun ⟨c, ⟨a, ha, same⟩, eq⟩ => ⟨a, ha, c, ⟨_, rfl, same⟩, eq⟩⟩

namespace Triangulation

/-- **Tracing.** The curves of a system can be found from its coordinates. The list may have repetitions. -/
theorem exists_traceCurves : ∃ trace : Triangulation × SystemCode → List Lift, PolyTime trace ∧
    ∀ (T : Triangulation) R, T.IsCurveSystem R → T.curves (trace (T, T.systemCode R)) = R := by
  refine ⟨fun (T, code) => (T.edges.filter fun E => T.cornerLoad code (T.under E.1 E.2) ≠ 0).map fun E =>
    toLift (carry E (T.follow code E (T.cornerLoad code (T.under E.1 E.2) - 1))), by polytime, fun T R h => ?_⟩
  have found {γ} (hγ : γ ∈ R) (i : Fin T.size) :
      (toLift (carry (T.edge i) (γ (T.edge i).1, γ (T.edge i).2))).1 = γ := by
    have mem := (h.isCurve γ hγ).mem
    rw [carry_eq (deck_le_modular mem) (T.over_edge i).farey.ne rfl rfl, coe_toLift (deck_le_lifts mem)]
  refine Set.Subset.antisymm (curves_eq_saturate.trans_subset (h.saturate_subset ?_)) fun γ hγ => ?_
  · simp only [edges, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    rintro _ ⟨_, ⟨_, ⟨⟨i, lt, rfl⟩, ne⟩, rfl⟩, rfl⟩
    obtain ⟨γ, hγ, eq⟩ := h.exists_follow_eq (T.over_edge ⟨i, lt⟩).farey
      ((Nat.sub_one_lt ne).trans_le ((min_le_left ..).trans (min_le_left ..)))
    rwa [eq, found hγ ⟨i, lt⟩]
  obtain ⟨x, y, edge, ne, eq⟩ := h.exists_follow_corner hγ
  have lies := T.over_edge (T.under x y)
  obtain ⟨δ, hδ, hx, hy⟩ := (T.over_under edge).exists_deck lies
  refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_range.2 (T.under x y).2),
    by simpa [lies.under_eq] using ne⟩), .inl (SameCurve.symm ⟨δ, hδ, ?_⟩)⟩
  rw [← found (h.conj_mem γ hγ δ hδ) (T.under x y), lies.under_eq,
    show T.edge (T.under x y) = (δ x, δ y) from Prod.ext hx.symm hy.symm, follow_apply hδ edge, eq]
  simp

variable (T : Triangulation) {R : Set (Perm Cusp)} {L : List Lift}

/-- The curves of the system with the given coordinates. -/
@[irreducible] def traceCurves (code : SystemCode) : List Lift := exists_traceCurves.choose (T, code)

/-- Another list for the same curve system. It is computed from the coordinates alone, so its code is short however `L`
was obtained. -/
def tidyCurves (L : List Lift) : List Lift := T.traceCurves (canFind_systemCode.run (T, L))

variable {T}

@[ptime] theorem ptime_traceCurves {T : A → Triangulation} {code : A → SystemCode} (hT : PTime e T)
    (hc : PTime e code) : PTime e fun i => (T i).traceCurves (code i) := by
  unfold traceCurves
  exact exists_traceCurves.choose_spec.1.call (by polytime)

@[ptime] theorem ptime_tidyCurves {T : A → Triangulation} {L : A → List Lift} (hT : PTime e T) (hL : PTime e L) :
    PTime e fun i => (T i).tidyCurves (L i) := by
  unfold tidyCurves
  polytime

/-- Tracing the coordinates of a curve system gives that system. -/
theorem IsCurveSystem.curves_traceCurves (h : T.IsCurveSystem R) : T.curves (T.traceCurves (T.systemCode R)) = R := by
  unfold traceCurves
  exact exists_traceCurves.choose_spec.2 T R h

theorem IsCurveSystem.tidyCurves_eq (h : T.IsCurveSystem (T.curves L)) :
    T.tidyCurves L = T.traceCurves (T.systemCode (T.curves L)) :=
  congrArg T.traceCurves (canFind_systemCode.spec (T, L) h)

/-- Tidying does not change the system. -/
theorem IsCurveSystem.curves_tidyCurves (h : T.IsCurveSystem (T.curves L)) :
    T.curves (T.tidyCurves L) = T.curves L := by
  rw [h.tidyCurves_eq, h.curves_traceCurves]

/-- A tidied curve system has a code of length polynomial in the size of the surface and the logarithm of its weight. -/
theorem smallIf_tidyCurves_of_size_le {m H : A → ℕ} (hm : PBound e m) (hH : PBound e H) :
    SmallIf e fun i (L' : List Lift) => ∃ (T : Triangulation) (L : List Lift), T.size ≤ m i ∧
      T.IsCurveSystem (T.curves L) ∧ (∀ n ∈ T.systemCode (T.curves L), n.val < 2 ^ H i) ∧ L' = T.tidyCurves L :=
  (smallIf_image ((smallIf_size_le hm).prod ((SmallIf.lt_two_pow hH).list hm)) (f := fun p => p.1.traceCurves p.2)
    (by polytime)).mono fun _ _ ⟨T, L, size, h, lt, eq⟩ =>
      ⟨(T, T.systemCode (T.curves L)), ⟨size, by simpa [systemCode] using size, lt⟩, eq.trans h.tidyCurves_eq⟩

/-- The same bound, written out. -/
theorem exists_codeLength_tidyCurves_le : ∃ c, ∀ (T : Triangulation) (L : List Lift) (H : ℕ),
    T.IsCurveSystem (T.curves L) → (∀ n ∈ T.systemCode (T.curves L), n.val < 2 ^ H) →
      codeLength (T.tidyCurves L) ≤ (T.size + H + 2) ^ c :=
  (exists_exponent_of_smallIf (smallIf_tidyCurves_of_size_le pbound_unary pbound_unary)).imp fun _ le T L _ h lt =>
    le _ _ ⟨T, L, Nat.le_add_right .., h, fun n hn =>
      (lt n hn).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)), rfl⟩

end Triangulation

end MappingClasses
