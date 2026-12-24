import MappingClasses.Growth.Algorithm
import MappingClasses.Leaf.Landmarks

/-!
# Reducing curves, and conjugators of pseudo-Anosov classes

We let every landmark of a class grow. These are the arcs of `Leaf/Landmarks`. If the class is reducible and of infinite
order, then some landmark runs into a reducing curve. If it is pseudo-Anosov, then every simple arc grows into a
canonical frame. A conjugator takes some landmark to a landmark, up to a power of the class, and so it is the quotient
of two such frames.

These are Lemma 16.2 and Theorem 8.10(c) of note 000179 on braids, except that the test for finite order is left to
`Periodic`.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Growth Triangulation

/-- The first images of a curve. -/
def Growth.images (T : Triangulation) (f γ : Lift) : List Lift :=
  (List.range T.size).map fun n => T.power f n * γ * (T.power f n)⁻¹

/-- A curve that crosses none of its first images soon returns, so these images are an invariant curve system. -/
theorem Growth.Reduces.isCurveSystem {T : Triangulation} {f γ : Lift} (h : Reduces T f.1 γ.1) (hf : IsLift T T f.1) :
    T.IsCurveSystem (T.curves (images T f γ)) ∧ Preserves f.1 (T.curves (images T f γ)) := by
  obtain ⟨q, pos, le, returns⟩ := h.isCurve.hasFiniteOrbit hf h.not_crosses
  have early (n : ℕ) : ∃ i < T.size, T.SameCurve (f.1 ^ i * γ.1 * (f.1 ^ i)⁻¹) (f.1 ^ n * γ.1 * (f.1 ^ n)⁻¹) := by
    refine ⟨n % q, (Nat.mod_lt n pos).trans_le le, ?_⟩
    rw [show f.1 ^ n = f.1 ^ (n % q) * f.1 ^ (q * (n / q)) by rw [← pow_add, Nat.mod_add_div]]
    simpa only [mul_assoc, mul_inv_rev] using (returns.pow_mul hf (n / q)).conj (hf.pow (n % q))
  have orbit : T.curves (images T f γ) = T.curveOrbit f.1 γ.1 := by
    simp only [images, hf.power_eq]
    refine Set.ext fun β => ⟨fun ⟨_, mem, same⟩ => ?_, ?_⟩
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 mem
      exact ⟨_, ⟨n, rfl⟩, same⟩
    · rintro ⟨_, ⟨n, rfl⟩, same⟩
      obtain ⟨i, lt, back⟩ := early n
      exact ⟨_, List.mem_map_of_mem (List.mem_range.2 lt), same.imp back.trans back.inv.trans⟩
  refine orbit ▸ h.isCurve.isCurveSystem_curveOrbit hf fun n β same => ?_
  obtain ⟨i, lt, back⟩ := early n
  exact h.not_crosses i lt.le β (back.trans same)

/-- For a class of infinite order, **one can find a non-empty invariant curve system, unless the class is
pseudo-Anosov.** -/
theorem canFind_reducing : CanFind (fun ((T, f) : Triangulation × Lift) => IsLift T T f.1 ∧ ¬ T.IsPeriodic f.1)
    fun (T, f) (L : List Lift) =>
      T.IsCurveSystem (T.curves L) ∧ Preserves f.1 (T.curves L) ∧ (L = [] → T.IsPseudoAnosov f.1) := by
  classical
  refine ⟨fun (T, f) =>
    match (landmarks T f).findSome? fun a =>
      if T.IsArc a then (canFind_canonicalFrame.run (T, f, a)).elim (fun _ => none) some else none with
    | some γ => images T f γ
    | none => [], by polytime, ?_⟩
  rintro ⟨T, f⟩ ⟨hf, infinite⟩
  have outcome {a o} (ha : T.IsArc a) (eq : canFind_canonicalFrame.run (T, f, a) = o) :
      o.elim (IsCanonicalFrame T f.1 a ·.1) (Reduces T f.1 ·.1) := eq ▸ canFind_canonicalFrame.spec (T, f, a) ⟨hf, ha⟩
  dsimp only
  split
  next γ found =>
    obtain ⟨a, -, found⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨ha, found⟩ := Option.ite_none_right_eq_some.1 found
    rcases eq : canFind_canonicalFrame.run (T, f, a) with φ | β <;> rw [eq] at found <;> cases found
    have ⟨system, preserves⟩ := Reduces.isCurveSystem (outcome ha eq) hf
    exact ⟨system, preserves, by simp [images, T.size_pos.ne']⟩
  next none =>
    rw [curves_nil]
    refine ⟨isCurveSystem_empty, fun _ => Iff.rfl, fun _ => ⟨infinite, ?_⟩⟩
    -- Some landmark has a finite orbit or misses all curves that have one, and it has grown into a triangulation.
    obtain ⟨a, mem, ha, landmark⟩ := exists_landmark_not_separates hf
    rcases eq : canFind_canonicalFrame.run (T, f, a) with φ | β
    · have frame : IsCanonicalFrame T f.1 a φ.1 := outcome ha eq
      exact frame.not_hasFiniteOrbit hf ha
        (landmark.resolve_left fun ⟨n, pos, same⟩ => infinite (frame.isPeriodic hf ha pos same))
    · simpa [ha, eq] using List.findSome?_eq_none_iff.1 none a mem

/-- The canonical frame of an arc, for a pseudo-Anosov class. -/
def Growth.canonicalFrame (T : Triangulation) (f : Lift) (a : Chord) : Lift :=
  (canFind_canonicalFrame.run (T, f, a)).elim id id

/-- For a pseudo-Anosov class nothing stops the growth. -/
theorem Growth.isCanonicalFrame {T : Triangulation} {f : Lift} {a : Chord} (hf : IsLift T T f.1)
    (anosov : T.IsPseudoAnosov f.1) (ha : T.IsArc a) : IsCanonicalFrame T f.1 a (canonicalFrame T f a).1 := by
  have outcome := canFind_canonicalFrame.spec (T, f, a) ⟨hf, ha⟩
  unfold canonicalFrame
  generalize canFind_canonicalFrame.run (T, f, a) = o at outcome ⊢
  obtain φ | γ := o
  · exact outcome
  obtain ⟨q, pos, -, returns⟩ := outcome.isCurve.hasFiniteOrbit hf outcome.not_crosses
  exact absurd ⟨outcome.isCurve, q, pos, returns⟩ (anosov.2 γ.1)

/-- **The conjugators from a pseudo-Anosov class `f` to a class `f'` can be listed,** up to powers of `f`. -/
theorem canFind_conjugators : CanFind
    (fun ((T, f, T', f') : Triangulation × Lift × Triangulation × Lift) =>
      IsLift T T f.1 ∧ IsLift T' T' f'.1 ∧ T.IsPseudoAnosov f.1)
    fun (T, f, T', f') (L : List Lift) => (∀ φ ∈ L, Conjugates T T' φ.1 f.1 f'.1) ∧
      ∀ ψ, Conjugates T T' ψ f.1 f'.1 → ∃ φ ∈ L, ∃ t : ℤ, ψ * (φ.1 * f.1 ^ t)⁻¹ ∈ T'.deck := by
  classical
  refine ⟨fun (T, f, T', f') =>
    ((landmarks T f).flatMap fun a => (landmarks T' f').map fun a' =>
      canonicalFrame T' f' a' * (canonicalFrame T f a)⁻¹).filter fun φ => Conjugates T T' φ.1 f.1 f'.1, by polytime, ?_⟩
  rintro ⟨T, f, T', f'⟩ ⟨hf, hf', anosov⟩
  refine ⟨fun φ mem => of_decide_eq_true (List.mem_filter.1 mem).2, fun ψ hψ => ?_⟩
  obtain ⟨a, mem, a', mem', ha, t, same⟩ :=
    exists_landmarks_match hf hf' (fun _ ha _ pos => anosov.not_sameArc hf ha pos) hψ
  obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 same
  have conjugates := (hψ.mul_zpow hf t).deck_mul hf hδ
  have quotient : (canonicalFrame T' f' ((δ * (ψ * f.1 ^ t)) • a) * (canonicalFrame T f a)⁻¹).1 = δ * (ψ * f.1 ^ t) :=
    mul_inv_eq_of_eq_mul <| (isCanonicalFrame hf anosov ha).eq_mul hf conjugates ha
      (isCanonicalFrame hf' (anosov.conj hf hψ) (ha.map conjugates.isLift))
  refine ⟨canonicalFrame T' f' ((δ * (ψ * f.1 ^ t)) • a) * (canonicalFrame T f a)⁻¹,
    List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨a, mem, List.mem_map_of_mem mem'⟩, ?_⟩, -t, ?_⟩ <;> rw [quotient]
  · exact decide_eq_true conjugates
  · simpa [mul_assoc] using hδ

end MappingClasses
