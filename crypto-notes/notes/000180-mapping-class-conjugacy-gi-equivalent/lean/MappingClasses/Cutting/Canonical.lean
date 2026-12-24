import MappingClasses.Cutting.Repeat
import MappingClasses.Cutting.Screws

/-!
# Computing the canonical reduction system

Repeated cutting gives an invariant system that contains the canonical one. It remains to discard the curves that were
not needed. To test a curve, we pass to a power of the class that fixes it, which has the same canonical system, and ask
whether the pieces of the other curves can be cut further.

Note 000179 on braids asks instead whether the piece that contains the curve is periodic (Section 16.3).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

namespace Cutting

variable (T : Triangulation) (L : List Lift) (f γ β : Lift)

/-- The two curves are the same, in one direction or the other. -/
def parallel : Bool := canFind_sameCurve.run (T, γ, β) || canFind_sameCurve.run (T, γ⁻¹, β)

/-- Without the curve `γ`, the system `L` no longer contains the canonical one. -/
def needed : Bool :=
  (firstReducible T (L.filter fun β => !parallel T γ β) (T.power f (curvePeriod T f γ))).isSome

open Classical in
/-- Keeps the first occurrence of each curve. -/
def distinctCurves : List Lift := sorted (L.filter fun γ => L.find? (fun β => parallel T γ β) = some γ).toFinset

variable {T L f γ β}

theorem parallel_iff (curve : T.IsCurve γ.1) : parallel T γ β ↔ β.1 ∈ T.curves [γ] := by
  simpa [parallel, curves] using or_congr (canFind_sameCurve.spec (T, γ, β) curve)
    (canFind_sameCurve.spec (T, γ⁻¹, β) curve.inv)

theorem mem_curves_iff {α : Perm Cusp} : α ∈ T.curves L ↔ ∃ γ ∈ L, α ∈ T.curves [γ] := by simp [curves]

theorem curves_single_eq {α : Perm Cusp} (hγ : α ∈ T.curves [γ]) (hβ : α ∈ T.curves [β]) :
    T.curves [γ] = T.curves [β] := by
  have eq {γ : Lift} (hγ : α ∈ T.curves [γ]) : T.curves [γ] = {δ | T.SameCurve α δ ∨ T.SameCurve α⁻¹ δ} := by
    have iff {a b δ} (same : T.SameCurve a b) : T.SameCurve a δ ↔ T.SameCurve b δ := ⟨same.symm.trans, same.trans⟩
    ext δ
    simp only [curves, List.mem_singleton, exists_eq_left, Set.mem_ofPred_eq] at hγ ⊢
    obtain same | same := hγ
    · rw [iff same, iff same.inv]
    · rw [iff same, ← iff same.inv, inv_inv, or_comm]
  rw [eq hγ, eq hβ]

variable (h : T.IsCurveSystem (T.curves L))
include h

theorem parallel_iff_eq (mem : γ ∈ L) : parallel T γ β ↔ T.curves [γ] = T.curves [β] :=
  have own := T.mem_curves (List.mem_singleton_self β)
  (parallel_iff (h.isCurve _ (mem_curves mem))).trans ⟨(curves_single_eq · own), (· ▸ own)⟩

/-- The shorter list has the same curves, without repetition. -/
theorem distinctCurves_spec : T.curves (distinctCurves T L) = T.curves L ∧
    (distinctCurves T L).Pairwise fun γ β => ¬ T.SameCurve γ.1 β.1 ∧ ¬ T.SameCurve γ.1⁻¹ β.1 := by
  have mem {γ} : γ ∈ distinctCurves T L ↔ γ ∈ L ∧ L.find? (parallel T γ) = some γ := by simp [distinctCurves]
  have same {γ β} (hγ : γ ∈ L) (hβ : β ∈ L) (both : parallel T γ β) : parallel T γ = parallel T β := funext fun _ => by
    rw [Bool.eq_iff_iff, parallel_iff_eq h hγ, parallel_iff_eq h hβ, (parallel_iff_eq h hγ).1 both]
  refine ⟨Set.ext fun α => ⟨fun ⟨γ, hγ, lift⟩ => ⟨γ, (mem.1 hγ).1, lift⟩, fun hα => ?_⟩,
    (nodup_sorted _).imp_of_mem fun {γ β} hγ hβ ne => not_or.1 fun lift => ?_⟩
  · obtain ⟨γ, hγ, hα⟩ := mem_curves_iff.1 hα
    obtain ⟨β, first⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨γ, hγ, (parallel_iff_eq h hγ).2 rfl⟩)
    have hβ := List.mem_of_find?_eq_some first
    exact mem_curves_iff.2 ⟨β, mem.2 ⟨hβ, same hγ hβ (List.find?_some first) ▸ first⟩,
      (parallel_iff_eq h hγ).1 (List.find?_some first) ▸ hα⟩
  · obtain ⟨⟨hγ, first⟩, hβ, first'⟩ := And.intro (mem.1 hγ) (mem.1 hβ)
    rw [same hγ hβ ((parallel_iff (h.isCurve _ (mem_curves hγ))).2 ⟨γ, List.mem_singleton_self γ, lift⟩),
      first'] at first
    exact ne (Option.some.inj first).symm

/-- The test recognizes the canonical curves. -/
theorem needed_iff (hf : IsLift T T f.1) (invariant : Preserves f.1 (T.curves L)) (contains : T.crs f.1 ⊆ T.curves L)
    (mem : γ ∈ L) : needed T L f γ ↔ γ.1 ∈ T.crs f.1 := by
  have curve := h.isCurve _ (mem_curves mem)
  have least := isLeast_curvePeriod h hf invariant (mem_curves mem)
  simp only [needed, hf.power_eq]
  generalize curvePeriod T f γ = q at least
  have others : T.curves (L.filter fun β => !parallel T γ β) = T.curves L \ T.curves [γ] := by
    ext α
    rw [Set.mem_sdiff, mem_curves_iff, mem_curves_iff (L := L)]
    simp only [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, parallel_iff_eq h mem]
    exact ⟨fun ⟨β, ⟨hβ, ne⟩, hα⟩ => ⟨⟨β, hβ, hα⟩, fun hα' => ne (curves_single_eq hα' hα)⟩,
      fun ⟨⟨β, hβ, hα⟩, ne⟩ => ⟨β, ⟨hβ, fun eq => ne (eq ▸ hα)⟩, hα⟩⟩
  have power : (f ^ q).1 = f.1 ^ q := by simp
  rw [Option.isSome_iff_ne_none, Ne, not_iff_comm,
    firstReducible_eq_none (others ▸ h.sdiff (isCurveSystem_single curve))
    (power ▸ hf.pow q), others, power, crs_pow hf least.1.1]
  · exact ⟨fun no α hα => ⟨contains hα, fun ⟨_, eq, lift⟩ => no <| List.mem_singleton.1 eq ▸ lift.elim
        (fun same => (isCurveSystem_crs hf).mem_of_sameCurve hα same.symm)
        fun same => (isCurveSystem_crs hf).inv_mem_iff.1 ((isCurveSystem_crs hf).mem_of_sameCurve hα same.symm)⟩,
      fun sub yes => (sub yes).2 (mem_curves (List.mem_singleton_self γ))⟩
  · rw [others, power]
    exact fun α => and_congr (invariant.pow q α) (preserves_single (hf.pow q) curve least.1.2 α).not

end Cutting

open Cutting in
/-- **One can list the curves of the canonical reduction system,** each of them once. -/
theorem canFind_crs : CanFind (fun ((T, f) : Triangulation × Lift) => IsLift T T f.1) fun (T, f) (L : List Lift) =>
    T.curves L = T.crs f.1 ∧ L.Pairwise fun γ β => ¬ T.SameCurve γ.1 β.1 ∧ ¬ T.SameCurve γ.1⁻¹ β.1 := by
  refine canFind_reduction.bind
    ⟨fun ((T, f), L) => distinctCurves T (L.filter fun γ => needed T L f γ), by polytime, ?_⟩
  rintro ⟨⟨T, f⟩, L⟩ ⟨hf, h, invariant, contains⟩
  have canonical := isCurveSystem_crs hf
  have eq : T.curves (L.filter fun γ => needed T L f γ) = T.crs f.1 := by
    have iff {γ α} (lift : T.SameCurve γ α ∨ T.SameCurve γ⁻¹ α) : γ ∈ T.crs f.1 ↔ α ∈ T.crs f.1 :=
      have iff {γ} (same : T.SameCurve γ α) : γ ∈ T.crs f.1 ↔ α ∈ T.crs f.1 :=
        ⟨(canonical.mem_of_sameCurve · same), (canonical.mem_of_sameCurve · same.symm)⟩
      lift.elim iff fun same => canonical.inv_mem_iff.symm.trans (iff same)
    refine Set.ext fun α => ⟨fun ⟨γ, mem, lift⟩ => ?_, fun hα => ?_⟩
    · obtain ⟨mem, yes⟩ := List.mem_filter.1 mem
      exact (iff lift).1 ((needed_iff h hf invariant contains mem).1 yes)
    · obtain ⟨γ, mem, lift⟩ := contains hα
      exact ⟨γ, List.mem_filter.2 ⟨mem, (needed_iff h hf invariant contains mem).2 ((iff lift).2 hα)⟩, lift⟩
  exact (distinctCurves_spec (eq ▸ canonical)).imp_left (·.trans eq)

end MappingClasses
