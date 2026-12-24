import MappingClasses.Circle.Rotation
import MappingClasses.Pieces.ReturnMaps

/-!
# Curves along which it was not necessary to cut

Call a curve of an invariant system *untwisted* if one lift of a power of the class is the identity on the regions on
both its sides. Fact 6.3 rests on two observations.

* If all pieces are periodic or pseudo-Anosov, then a curve that is crossed by a curve of finite orbit is untwisted.
  Indeed, the crossing curve leaves a fixed arc in each adjacent piece, which a pseudo-Anosov map cannot have.
* Erasing untwisted curves merges pieces into a periodic piece, because being the identity spreads from region to
  region.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- `φ` moves no end of the region `V`. -/
def FixesEnds (φ : Perm Cusp) (V : Set (Perm Cusp)) : Prop := ∀ x, SameEnd V (φ x) x

variable {T Y Y' : Triangulation} {R R' V : Set (Perm Cusp)} {c c' : Cusp → Cusp} {f φ ψ γ γ' β δ : Perm Cusp}
  {y y' : Cusp}

theorem FixesEnds.conj (h : FixesEnds φ V) (hψ : PreservesOrder ψ) : FixesEnds (ψ * φ * ψ⁻¹) (conjSet ψ V) :=
  ψ.surjective.forall.2 fun x => by simpa using (sameEnd_conjSet hψ).2 (h x)

namespace Triangulation

/-- The pieces on both sides of the curve are periodic, and there is no twisting between them. -/
def IsUntwisted (T : Triangulation) (R : Set (Perm Cusp)) (f γ : Perm Cusp) : Prop :=
  ∃ φ, T.LiftsPower f φ ∧ FixesEnds φ (regionRight R γ) ∧ FixesEnds φ (regionRight R γ⁻¹)

theorem IsPiece.fixesEnds_iff (h : T.IsPiece R Y c) (hγ : γ ∈ R) (side : c ⁻¹' {y} = leftOf γ) :
    FixesEnds φ (regionRight R γ) ↔ Induces c c φ 1 := by
  rw [← (h.regionOf_eq_regionRight_iff hγ).2 ⟨y, side⟩]
  exact forall_congr' fun _ => h.eq_iff_sameEnd.symm

theorem IsUntwisted.inv (h : T.IsUntwisted R f γ) : T.IsUntwisted R f γ⁻¹ := h.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩

theorem IsUntwisted.of_sameCurve (h : T.IsUntwisted R f γ) (hf : IsLift T T f) (hR : T.IsCurveSystem R)
    (same : T.SameCurve γ γ') : T.IsUntwisted R f γ' := by
  obtain ⟨⟨φ, power, right, left⟩, δ, hδ, rfl⟩ := And.intro h same
  have move {γ} (h : FixesEnds φ (regionRight R γ)) : FixesEnds (δ * φ * δ⁻¹) (regionRight R (δ * γ * δ⁻¹)) := by
    have := h.conj (preservesOrder_of_mem hδ)
    rwa [conjSet_regionRight (preservesOrder_of_mem hδ), preserves_iff.1 (hR.preserves hδ)] at this
  refine ⟨δ * φ * δ⁻¹, ?_, move right, by simpa [mul_assoc] using move left⟩
  simpa [mul_assoc] using power.deck_mul (mul_mem hδ ((power.isLift hf).conj_mem (inv_mem hδ)))

/-! ## A curve that is crossed is untwisted -/

/-- Two curves cross finitely often, so some power of the class fixes each crossing. -/
theorem IsCurveSystem.exists_fixing_crossing (hR : T.IsCurveSystem R) (hf : IsLift T T f) (invariant : Preserves f R)
    (hγ : γ ∈ R) (hδ : T.HasFiniteOrbit f δ) (cross : Crosses γ δ) :
    ∃ φ, T.LiftsPower f φ ∧ Commute φ γ ∧ Commute φ δ := by
  obtain ⟨φ, power, fixed⟩ := hδ.exists_liftsPower
  have comm : Commute φ δ := mul_inv_eq_iff_eq_mul.1 fixed
  -- Slide each image of `γ` along `δ` until it crosses one fixed period. Two of the results are equal.
  have near (k : ℕ) : ∃ j : ℤ, (δ ^ j * φ ^ k) * γ * (δ ^ j * φ ^ k)⁻¹ ∈ {γ ∈ R | Separates γ ⊤ (δ ⊤)} := by
    have mem := ((power.preserves hR invariant).pow k γ).2 hγ
    have moved := (crosses_conj ((power.isLift hf).pow k).preservesOrder).2 cross
    rw [mul_inv_eq_iff_eq_mul.2 (comm.pow_left k).eq] at moved
    obtain ⟨j, separates⟩ := moved.exists_separates (hR.isHyperbolic mem) hδ.1.mem ⊤
    refine ⟨-j, by simpa [mul_assoc] using hR.conj_mem _ mem _ (zpow_mem hδ.1.mem (-j)), ?_⟩
    rw [← separates_conj (preservesOrder_of_mem (zpow_mem hδ.1.mem j))]
    simpa [mul_assoc] using separates
  choose j near using near
  obtain ⟨k, l, lt, eq⟩ := (hR.finite_separates _ _).exists_lt_map_eq_of_forall_mem near
  have along (k) : Commute (δ ^ j k * φ ^ k) δ := ((Commute.refl δ).zpow_left _).mul_left (comm.pow_left k)
  refine ⟨(δ ^ j k * φ ^ k)⁻¹ * (δ ^ j l * φ ^ l), ?_, ?_, (along k).inv_left.mul_left (along l)⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    simpa [pow_add, mul_assoc] using (power.pow (k := n) hf (by omega)).deck_mul (((power.isLift hf).pow k).inv_conj_mem
      (mul_mem (T.deck.inv_mem (zpow_mem hδ.1.mem (j k))) (zpow_mem hδ.1.mem (j (k + n)))))
  · show _ = _
    simpa [mul_assoc] using congrArg ((δ ^ j k * φ ^ k)⁻¹ * · * (δ ^ j l * φ ^ l)) eq.symm

/-- A lift that fixes a crossing is the identity on the adjacent region. -/
theorem IsReduction.fixesEnds (h : T.IsReduction f R) (hf : IsLift T T f) (hγ : γ ∈ R) (hδ : T.IsCurve δ)
    (cross : Crosses γ δ) (power : T.LiftsPower f φ) (commγ : Commute φ γ) (commδ : Commute φ δ) :
    FixesEnds φ (regionRight R γ) := by
  have hR := h.system
  have hφ := power.isLift hf
  have curve := hR.isCurve γ hγ
  -- The axis of `δ` goes on to cross a translate `γ'` of `γ`, which is fixed as well.
  obtain ⟨γ', mem', comm', cross', beyond⟩ : ∃ γ' ∈ R, Commute φ γ' ∧ Crosses γ' δ ∧ leftOf γ' ⊂ leftOf γ⁻¹ := by
    have translate {τ} (mem : τ ∈ T.deck) (comm : Commute φ τ) (along : τ * δ * τ⁻¹ = δ)
        (beyond : leftOf (τ * γ⁻¹ * τ⁻¹) ⊂ leftOf γ⁻¹) :
        ∃ γ' ∈ R, Commute φ γ' ∧ Crosses γ' δ ∧ leftOf γ' ⊂ leftOf γ⁻¹ :=
      ⟨_, hR.conj_mem _ (hR.inv_mem γ hγ) τ mem, (comm.mul_right commγ.inv_right).mul_right comm.inv_right,
        along ▸ (crosses_conj (preservesOrder_of_mem mem)).2 (crosses_inv_left.2 cross), beyond⟩
    obtain beyond | ⟨le, strict⟩ := (curve.inv.crosses_iff_ssubset hδ.mem).1 (crosses_inv_left.2 cross)
    · exact translate hδ.mem commδ (by simp) beyond
    · rw [← leftOf_conj_subset (preservesOrder_of_mem (inv_mem hδ.mem))] at le strict
      exact translate (inv_mem hδ.mem) commδ.inv_right (by simp)
        ⟨by simpa [mul_assoc] using le, by simpa [mul_assoc] using strict⟩
  obtain ⟨Y, c, y, piece, side⟩ := hR.exists_piece_side hγ
  obtain ⟨-, y', small⟩ : γ' ∈ regionOf R c := (piece.regionOf_eq_regionRight_iff hγ).2 ⟨y, side⟩ ▸ ⟨mem', .inr beyond⟩
  obtain ⟨g, i, fixed⟩ := piece.exists_induces_of_side hφ (power.preserves hR h.preserves) side
    (mul_inv_eq_iff_eq_mul.2 commγ.eq)
  obtain ⟨x, hx⟩ := (hR.isHyperbolic mem').exists_left
  obtain rfl : c x = y' := small hx
  have ne : y ≠ c x := fun eq => curve.isHyperbolic.mem_leftOf_inv.1 (beyond.1 hx) (side.subset eq.symm)
  have fixed' : g (c x) = c x := (i x).symm.trans <| small <| by
    rwa [← mul_inv_eq_iff_eq_mul.2 comm'.eq, apply_mem_leftOf_conj hφ.preservesOrder]
  -- So the return map `g` fixes a simple arc. It must be periodic, and hence trivial.
  have hg := piece.isLift piece hφ i
  obtain ⟨n, pos, mem⟩ := (h.types Y c g piece (isReturnMap_iff.2 ⟨φ, power, i⟩)).resolve_right fun stretches =>
    stretches.not_sameArc hg (piece.isArc_of_crosses hδ ne side.symm.subset small cross cross') one_pos
      ⟨1, one_mem _, by simp [fixed, fixed']⟩
  have trivial : g ^ n = 1 :=
    eq_one_of_mem_deck mem ne (Function.iterate_fixed fixed n) (Function.iterate_fixed fixed' n)
  rwa [piece.fixesEnds_iff hγ side, ← hg.preservesOrder.eq_one_of_apply_eq pos trivial fixed]

/-- **In a reduction, every curve that is not canonical is untwisted.** -/
theorem IsReduction.isUntwisted (h : T.IsReduction f R) (hf : IsLift T T f) (hγ : γ ∈ R) (no : γ ∉ T.crs f) :
    T.IsUntwisted R f γ := by
  obtain ⟨δ, hδ, cross⟩ : ∃ δ, T.HasFiniteOrbit f δ ∧ Crosses γ δ := by
    simpa [crs, h.system.hasFiniteOrbit hf h.preserves hγ] using no
  obtain ⟨φ, power, commγ, commδ⟩ := h.system.exists_fixing_crossing hf h.preserves hγ hδ cross
  exact ⟨φ, power, h.fixesEnds hf hγ hδ.1 cross power commγ commδ,
    h.fixesEnds hf (h.system.inv_mem γ hγ) hδ.1 (crosses_inv_left.2 cross) power commγ.inv_right commδ⟩

/-! ## Erasing untwisted curves -/

/-- Any lift of a power that is the identity on one side of an untwisted curve is the identity on the other. -/
theorem IsUntwisted.spreads (flat : T.IsUntwisted R f γ) (hf : IsLift T T f) (invariant : Preserves f R) (hγ : γ ∈ R)
    (h : T.IsPiece R Y c) (h' : T.IsPiece R Y' c') (side : c ⁻¹' {y} = leftOf γ) (side' : c' ⁻¹' {y'} = leftOf γ⁻¹)
    (power : T.LiftsPower f φ) (i : Induces c c φ 1) : Induces c' c' φ 1 := by
  obtain ⟨ψ, power', j, j'⟩ := flat
  rw [h.fixesEnds_iff hγ side] at j
  rw [h'.fixesEnds_iff (h.system.inv_mem γ hγ) side'] at j'
  have hφ := power.isLift hf
  obtain ⟨g, i', fixed⟩ := h'.exists_induces_of_keeps hφ (power.preserves h.system invariant) side' fun x => by
    simp [(h.system.isHyperbolic hγ).mem_leftOf_inv, ← side, i x]
  obtain ⟨a, b, pos, mem⟩ := power.exists_common power' hf
  have same : φ ^ a = ψ ^ b := mul_inv_eq_one.1 (h.eq_one_of_induces mem (by simpa using (i.pow a).mul (j.pow b).inv))
  have finite : g ^ a = 1 := (i'.pow a).unique h'.surjective (by simpa [same] using j'.pow b)
  exact (h'.isLift h' hφ i').preservesOrder.eq_one_of_apply_eq pos finite fixed ▸ i'

/-- Let the invariant system `R'` arise from `R` by adding untwisted curves. Then a piece of `R` that contains one of
the new curves is periodic. -/
theorem IsPiece.isReturnMap_one (h : T.IsPiece R Y c) (hf : IsLift T T f) (hR' : T.IsCurveSystem R')
    (invariant : Preserves f R') (le : R ⊆ R') (flat : ∀ γ ∈ R', γ ∉ R → T.IsUntwisted R' f γ) (hγ : γ ∈ R')
    (i : Induces c c γ β) (hβ : Y.IsCurve β) : T.IsReturnMap f c 1 := by
  have deck := (hR'.isCurve γ hγ).mem
  obtain ⟨φ, power, start, -⟩ := flat γ hγ ((h.isCurve_iff deck i).1 hβ).2
  obtain ⟨Y₀, c₀, y₀, h₀, side⟩ := hR'.exists_piece_side hγ
  rw [h₀.fixesEnds_iff hγ side] at start
  have inside₀ := h.regionOf_subset_of_induces h₀ le deck i (h₀.induces_loop_of_side hγ side) hβ.apply_ne
  refine isReturnMap_iff.2 ⟨φ, power, fun x => by_contra fun (moved : c (φ x) ≠ c x) => ?_⟩
  -- Separate `x` from its image by a chord `a b`, and walk to the small region at the centre of `a`, `x` and `b`.
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (h.exists_third moved.symm) (h.exists_third moved)
  have o : Ccw (c a) (c x) (c b) := by by_picture [ha, hb]
  obtain ⟨Y₁, c₁, h₁, -, o₁⟩ := hR'.exists_piece (h.ccw o)
  have inside₁ : regionOf R c ⊆ regionOf R' c₁ := by
    rw [h.regionOf_eq_regionAmid o, h₁.regionOf_eq_regionAmid o₁]
    exact fun _ mem => ⟨le mem.1, mem.2⟩
  have still : Induces c₁ c₁ φ 1 := by
    refine h₀.induction (P := fun c => Induces c c φ 1) h₁ (fun _ _ j => by simpa using j.conj start)
      fun α mem₀ mem₁ _ _ _ _ _ _ p p' s s' => (flat α mem₀.1 fun old => ?_).spreads hf invariant mem₀.1 p p' s s' power
    exact (h₀.isRegion.inv_mem_iff α mem₀.1).1 (inside₀ ((h.isRegion.inv_mem_iff α old).2 (mem₁ <| inside₁ ·))) mem₀
  have between : Ccw a (φ x) b := h₁.ccw (still x ▸ o₁)
  by_picture [between, h.ccw ha, h.ccw hb]

end Triangulation

end MappingClasses
