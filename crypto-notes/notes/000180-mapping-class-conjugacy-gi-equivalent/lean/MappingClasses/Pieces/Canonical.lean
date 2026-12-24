import MappingClasses.Pieces.Untwisted

/-!
# The canonical reduction system

We prove parts (b) and (c) of Fact 6.3, which the paper quotes. Part (a) serves us as the definition of a pseudo-Anosov
class, so no laminations are needed. Take as many disjoint curves of finite orbit as possible. A power of the class
preserves them, and by maximality each piece is periodic or pseudo-Anosov. By `Untwisted`, the curves that are not
canonical can then be erased, and the pieces are still of these two types.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' Y : Triangulation} {R : Set (Perm Cusp)} {c : Cusp → Cusp} {f f' g ψ β γ : Perm Cusp}

/-- A conjugator takes the canonical system to the canonical system. -/
theorem Conjugates.carries_crs (h : Conjugates T T' ψ f f') (hf : IsLift T T f) : Carries ψ (T.crs f) (T'.crs f') := by
  have key {T T' ψ f f' γ} (h : Conjugates T T' ψ f f') (hf : IsLift T T f) (hγ : γ ∈ T.crs f) :
      ψ * γ * ψ⁻¹ ∈ T'.crs f' :=
    ⟨hγ.1.conj hf h, fun δ hδ cross => hγ.2 _ (hδ.conj (h.isLift_right hf) h.symm)
      ((crosses_conj h.isLift.preservesOrder).1 (by simpa [mul_assoc] using cross))⟩
  exact fun γ => ⟨fun hγ => by simpa [mul_assoc] using key h.symm (h.isLift_right hf) hγ, key h hf⟩

namespace Triangulation

theorem preserves_crs (hf : IsLift T T f) : Preserves f (T.crs f) := Conjugates.carries_crs ⟨hf, by simp⟩ hf

/-- The canonical reduction system is a curve system. -/
theorem isCurveSystem_crs (hf : IsLift T T f) : T.IsCurveSystem (T.crs f) where
  isCurve _ h := h.1.1
  inv_mem _ h := ⟨h.1.inv, fun δ hδ => mt crosses_inv_left.1 (h.2 δ hδ)⟩
  conj_mem γ h _ hδ := (((Conjugates.refl T f).deck_mul hf hδ).carries_crs hf γ).2 h
  not_crosses _ h δ hδ := h.2 δ hδ.1

theorem LiftsPower.crs_eq (h : T.LiftsPower f g) (hf : IsLift T T f) : T.crs g = T.crs f := by
  simp only [crs, h.hasFiniteOrbit_iff hf]

/-- A class and its powers have the same canonical system. -/
theorem crs_pow (hf : IsLift T T f) {n : ℕ} (pos : 0 < n) : T.crs (f ^ n) = T.crs f :=
  LiftsPower.crs_eq ⟨n, pos, by simp⟩ hf

namespace IsCurveSystem

theorem union_curve (hR : T.IsCurveSystem R) (hγ : T.IsCurve γ) (apart : ∀ δ ∈ R, ¬ Crosses γ δ) :
    T.IsCurveSystem (R ∪ T.saturate {γ}) := by
  have key {γ β α} (apart : ∀ δ ∈ R, ¬ Crosses γ δ) (hα : α ∈ R) (same : T.SameCurve γ β) : ¬ Crosses α β := by
    obtain ⟨δ, hδ, rfl⟩ := same.symm
    exact fun cross => apart _ (hR.conj_mem α hα δ hδ) ((crosses_conj (preservesOrder_of_mem hδ)).2 cross.symm)
  refine hR.union hγ.isCurveSystem ?_
  rintro α hα β ⟨_, rfl, same | same⟩
  exacts [key apart hα same, key (fun δ hδ => mt crosses_inv_left.1 (apart δ hδ)) hα same]

/-- Some power of the class preserves a system of curves with finite orbits. -/
theorem exists_pow_preserves (hR : T.IsCurveSystem R) (hf : IsLift T T f) (finite : ∀ γ ∈ R, T.HasFiniteOrbit f γ) :
    ∃ n : ℕ, 0 < n ∧ Preserves (f ^ n) R := by
  obtain ⟨L, -, rfl, -⟩ := hR.exists_list
  choose! period pos returns using fun γ (hγ : γ ∈ L) => (finite _ (mem_curves hγ)).2
  let n := (L.map period).prod
  have fixed (γ) (hγ : γ ∈ L) : T.SameCurve γ.1 (f ^ n * γ.1 * (f ^ n)⁻¹) := by
    obtain ⟨k, eq⟩ : period γ ∣ n := List.dvd_prod (List.mem_map_of_mem hγ)
    exact eq ▸ (returns γ hγ).pow_mul hf k
  refine ⟨n, List.prod_pos (List.forall_mem_map.2 pos),
    hR.preserves_of_mapsTo (hf.pow n) fun γ ⟨β, hβ, same⟩ => ⟨β, hβ, same.imp ?_ ?_⟩⟩
  · exact fun same => (fixed β hβ).trans (same.conj (hf.pow n))
  · exact fun same => (fixed β hβ).inv.trans (by simpa [mul_assoc] using same.conj (hf.pow n))

/-- Disjoint curves with finite orbits can be completed to a reduction of some power of the class. -/
theorem exists_isReduction (hR : T.IsCurveSystem R) (hf : IsLift T T f) (finite : ∀ γ ∈ R, T.HasFiniteOrbit f γ)
    (hγ : T.HasFiniteOrbit f γ) (apart : ∀ δ ∈ R, ¬ Crosses γ δ) :
    ∃ R', R ⊆ R' ∧ γ ∈ R' ∧ ∃ n : ℕ, 0 < n ∧ T.IsReduction (f ^ n) R' := by
  let Good (S : Set (Perm Cusp)) := T.IsCurveSystem S ∧ ∀ γ ∈ S, T.HasFiniteOrbit f γ
  have add {S γ} (good : Good S) (hγ : T.HasFiniteOrbit f γ) (apart : ∀ δ ∈ S, ¬ Crosses γ δ) :
      ∃ S', Good S' ∧ S ⊆ S' ∧ γ ∈ S' := by
    refine ⟨_, ⟨good.1.union_curve hγ.1 apart, ?_⟩, fun _ => .inl, .inr (subset_saturate rfl)⟩
    rintro β (old | ⟨_, rfl, same | same⟩)
    exacts [good.2 β old, hγ.of_sameCurve hf same, hγ.inv.of_sameCurve hf same]
  obtain ⟨S₀, good₀, le₀, mem₀⟩ := add ⟨hR, finite⟩ hγ apart
  -- Chains of curve systems are short, so there is a maximal system of curves with finite orbits.
  obtain ⟨S, ⟨good, le⟩, maximal⟩ : ∃ S, (Good S ∧ S₀ ⊆ S) ∧ ∀ S', Good S' → ¬ S ⊂ S' := by
    by_contra! grows
    choose! next good larger using grows
    have all (i : ℕ) : Good (next^[i] S₀) ∧ S₀ ⊆ next^[i] S₀ := by
      induction i with
      | zero => exact ⟨good₀, fun _ => id⟩
      | succ i ih => exact Function.iterate_succ_apply' next i S₀ ▸ ⟨good _ ih, fun _ mem => (larger _ ih).1 (ih.2 mem)⟩
    exact Nat.not_succ_le_self _ (le_size_of_ssubset (R := (next^[·] S₀)) (n := T.size + 1) (fun i _ => (all i).1.1)
      fun i _ => by simpa only [Function.iterate_succ_apply'] using larger _ (all i))
  -- A curve with a finite orbit in one of its pieces could be added to it.
  obtain ⟨n, pos, invariant⟩ := good.1.exists_pow_preserves hf good.2
  refine ⟨S, fun _ mem => le (le₀ mem), le mem₀, n, pos, good.1, invariant, fun Y c g h hg => ?_⟩
  refine (Classical.em _).imp_right fun infinite => ⟨infinite, fun β hβ => ?_⟩
  obtain ⟨α, hα, i⟩ := (h.mem_deck β).1 hβ.1.mem
  obtain ⟨S', good', le', mem'⟩ := add good ((hasFiniteOrbit_pow hf pos).1
    ((h.hasFiniteOrbit_iff (hf.pow n) hg hα i hβ.1).1 hβ)) fun _ => h.not_crosses hα i
  exact maximal S' good' ⟨le', fun ge => ((h.isCurve_iff hα i).1 hβ.1).2 (ge mem')⟩

end IsCurveSystem

/-- A curve in a periodic piece is crossed there by another, and both have finite orbits. -/
theorem IsPiece.exists_crosses_of_isPeriodic (h : T.IsPiece R Y c) (hf : IsLift T T f) (hg : T.IsReturnMap f c g)
    (periodic : Y.IsPeriodic g) (hγ : γ ∈ T.deck) (i : Induces c c γ β) (hβ : Y.IsCurve β) :
    ∃ δ, T.HasFiniteOrbit f δ ∧ Crosses γ δ ∧ ∀ α ∈ R, ¬ Crosses δ α := by
  obtain ⟨β', hβ', cross⟩ := hβ.exists_crosses
  obtain ⟨δ, hδ, j⟩ := (h.mem_deck β').1 hβ'.mem
  exact ⟨δ, (h.hasFiniteOrbit_iff hf hg hδ j hβ').1 (periodic.hasFiniteOrbit hβ'),
    (h.crosses_iff hγ hδ i j hβ.apply_ne hβ'.apply_ne).2 cross, fun _ => h.not_crosses hδ j⟩

/-- A curve of finite orbit that lies inside a piece of a reduction lies in a periodic piece, so it is crossed by
another such curve. -/
theorem IsReduction.exists_crosses (h : T.IsReduction f R) (hf : IsLift T T f) (hγ : T.HasFiniteOrbit f γ) (new : γ ∉ R)
    (apart : ∀ α ∈ R, ¬ Crosses γ α) : ∃ δ, T.HasFiniteOrbit f δ ∧ Crosses γ δ ∧ ∀ α ∈ R, ¬ Crosses δ α := by
  obtain ⟨Y, c, β, piece, hβ, i⟩ := h.system.exists_piece_curve hγ.1 new apart
  obtain ⟨g, hg⟩ := piece.exists_isReturnMap hf h.preserves
  exact piece.exists_crosses_of_isPeriodic hf hg ((h.types Y c g piece hg).resolve_right fun stretches =>
    stretches.2 β ((piece.hasFiniteOrbit_iff hf hg hγ.1.mem i hβ).2 hγ)) hγ.1.mem i hβ

/-- **An invariant curve system has only periodic and pseudo-Anosov pieces if and only if it contains the canonical
reduction system.** -/
theorem isReduction_iff (hf : IsLift T T f) (hR : T.IsCurveSystem R) (invariant : Preserves f R) :
    T.IsReduction f R ↔ T.crs f ⊆ R := by
  have finite (γ) (hγ : γ ∈ R) := hR.hasFiniteOrbit hf invariant hγ
  refine ⟨fun h γ hγ => by_contra fun new => ?_, fun le => ⟨hR, invariant, fun Y c g h hg => ?_⟩⟩
  · obtain ⟨δ, hδ, cross, -⟩ := h.exists_crosses hf hγ.1 new fun α hα => hγ.2 α (finite α hα)
    exact hγ.2 δ hδ cross
  -- Let a piece contain a curve with a finite orbit. Complete `R` and this curve to a reduction. The new curves are not
  -- canonical, hence untwisted, so the piece is periodic.
  refine (Classical.em _).imp_right fun infinite => ⟨infinite, fun β hβ => infinite ?_⟩
  obtain ⟨γ, hγ, i⟩ := (h.mem_deck β).1 hβ.1.mem
  obtain ⟨R', le', mem, n, pos, reduction⟩ :=
    hR.exists_isReduction hf finite ((h.hasFiniteOrbit_iff hf hg hγ i hβ.1).1 hβ) fun _ => h.not_crosses hγ i
  obtain ⟨k, hk, trivial⟩ := h.isReturnMap_one (hf.pow n) reduction.system reduction.preserves le'
    (fun α hα new => reduction.isUntwisted (hf.pow n) hα fun mem => new (le (crs_pow hf pos ▸ mem))) mem i hβ.1
  exact (h.isPeriodic_iff hf hg).2 ⟨n * k, Nat.mul_pos pos hk, pow_mul f n k ▸ trivial⟩

/-- **Fact 6.3(b).** The canonical system is an invariant curve system, and each of its pieces is periodic or
pseudo-Anosov. -/
theorem isReduction_crs (hf : IsLift T T f) : T.IsReduction f (T.crs f) :=
  (isReduction_iff hf (isCurveSystem_crs hf) (preserves_crs hf)).2 fun _ => id

/-- **Fact 6.3(b),** second part. The system is empty exactly if the class is periodic or pseudo-Anosov. -/
theorem crs_eq_empty_iff (hf : IsLift T T f) : T.crs f = ∅ ↔ T.IsPeriodic f ∨ T.IsPseudoAnosov f := by
  refine ⟨fun empty => ?_, fun type => Set.ext fun γ => iff_of_false (fun hγ => ?_) id⟩
  · exact (isReduction_crs hf).types T id f (empty ▸ isPiece_id) ⟨1, one_pos, 1, one_mem _, fun _ => by simp⟩
  · obtain ⟨δ, hδ, cross⟩ := hγ.1.1.exists_crosses
    exact type.elim (fun periodic => hγ.2 δ (periodic.hasFiniteOrbit hδ) cross) (·.2 γ hγ.1)

/-- **Fact 6.3(c),** in its contrapositive form. An untwisted curve is not canonical, since erasing it leaves it inside
a periodic piece. -/
theorem IsUntwisted.notMem_crs (flat : T.IsUntwisted R f γ) (hf : IsLift T T f) (hR : T.IsCurveSystem R)
    (invariant : Preserves f R) (hγ : γ ∈ R) : γ ∉ T.crs f := fun canonical => by
  have curve := hR.isCurve γ hγ
  obtain ⟨Y, c, β, h, hβ, i⟩ := (hR.sdiff curve.isCurveSystem).exists_piece_curve curve (·.2 (subset_saturate rfl))
    fun δ hδ => hR.not_crosses γ hγ δ hδ.1
  have trivial : T.IsReturnMap f c 1 := by
    refine h.isReturnMap_one hf hR invariant (fun _ => And.left) (fun α hα new => ?_) hγ i hβ
    obtain ⟨_, rfl, same | same⟩ : α ∈ T.saturate {γ} := by_contra fun other => new ⟨hα, other⟩
    exacts [flat.of_sameCurve hf hR same, flat.inv.of_sameCurve hf hR same]
  obtain ⟨δ, hδ, cross, -⟩ := h.exists_crosses_of_isPeriodic hf trivial ⟨1, one_pos, by simp⟩ curve.mem i hβ
  exact canonical.2 δ hδ cross

end Triangulation

end MappingClasses
