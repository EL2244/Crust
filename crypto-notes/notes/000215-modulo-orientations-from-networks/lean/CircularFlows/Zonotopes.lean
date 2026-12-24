import CircularFlows.Statements
import CircularFlows.Electrical

/-! # The argument without the graph (Section 7) -/

namespace CircularFlows
open Finset
open scoped Pointwise

variable {ι κ : Type}

/-- A sum of segments, in the form in which Theorem 7.1 writes it. -/
theorem mem_sum_segment_iff [Fintype ι] {w : ι → ℝ} (nonneg : 0 ≤ w) {v : ι → κ → ℝ} {x : κ → ℝ} :
    x ∈ ∑ i, segment ℝ 0 (w i • v i) ↔ ∃ g : ι → ℝ, (∀ i, g i ∈ Set.Icc 0 (w i)) ∧ ∑ i, g i • v i = x := by
  have multiples (i) : segment ℝ 0 (w i • v i) = (· • v i) '' Set.Icc 0 (w i) := by
    simpa [segment_eq_Icc (show 0 ≤ w i from nonneg i)]
      using (image_segment ℝ (LinearMap.toSpanSingleton ℝ _ (v i)).toAffineMap 0 (w i)).symm
  simp only [multiples, Set.mem_fintype_sum]
  refine ⟨fun ⟨y, hy, sum⟩ => ?_, fun ⟨g, hg, sum⟩ => ⟨_, fun i => ⟨g i, hg i, rfl⟩, sum⟩⟩
  choose g hg eq using hy
  exact ⟨g, hg, (sum_congr rfl fun i _ => eq i).trans sum⟩

/-- The zonotope is a translate of the set of sums with `|g i| ≤ w i / 2`. -/
theorem zonotopes_cover_with_generated_lattice : ZonotopesCoverWithGeneratedLattice := by
  refine fun N d b w hw => Set.eq_univ_of_forall fun y => ?_
  have nonneg : 0 ≤ w :=
    convexHull_min (by rintro _ ⟨T, -, rfl⟩; exact Set.indicator_nonneg fun _ _ => zero_le_one) (convex_Ici 0) hw
  obtain ⟨g, small, n, mem, congruent⟩ := attainsAll_of_mem_basePolytope hw (y - ∑ i, (w i / 2) • toReal (b i))
  refine ⟨_, (mem_sum_segment_iff nonneg).2 ⟨fun i => g i + w i / 2, fun i => ?_, rfl⟩, _, ⟨-n, neg_mem mem, rfl⟩, ?_⟩
  · obtain ⟨lower, upper⟩ := abs_le.1 (small i)
    constructor <;> linarith
  · simp only [add_smul, sum_add_distrib, congruent]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, toReal, Pi.neg_apply, Int.cast_neg]
    ring

/-- **Theorem 7.1.** -/
theorem zonotopes_cover : ZonotopesCover := fun N d b w hw =>
  Set.eq_univ_of_subset (Set.add_subset_add_left (Set.image_subset_range ..)) (zonotopes_cover_with_generated_lattice N d b w hw)

/-- The average of some bases is a point of the base polytope. -/
theorem average_mem_basePolytope [DecidableEq ι] {b : ι → κ → ℤ} {m : ℕ} (pos : 0 < m)
    {T : Fin m → Finset ι} (hT : ∀ t, IsBasis b (T t)) : (fun i => (#{t | i ∈ T t} / m : ℝ)) ∈ basePolytope b := by
  have : ∑ t, (m : ℝ)⁻¹ • (fun i => if i ∈ T t then (1 : ℝ) else 0) ∈ basePolytope b :=
    (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) (by simp [pos.ne'])
      fun t _ => subset_convexHull ℝ _ ⟨T t, hT t, funext fun i => by simp [Set.indicator_apply]⟩
  convert this using 1
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_boole, div_eq_inv_mul]

/-- **Corollary 7.2.** The `N` cyclic shifts of a set of `d` indices are bases, and their average has every entry `d / N`. -/
theorem covering_radius : CoveringRadius := by
  intro N d b one le independent
  have : NeZero N := ⟨by omega⟩
  obtain ⟨T, -, card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := d) (by simpa)
  have card_shift (t : Fin N) : #{i | i + t ∈ T} = d :=
    card ▸ card_bijective (· + t) (Equiv.addRight t).bijective (by simp)
  have basis (t : Fin N) : IsBasis b {i | i + t ∈ T} :=
    isBasis_iff_card.2 ⟨independent _ (card_shift t), by rw [card_shift, Fintype.card_fin]⟩
  have mem : (fun _ => (d / N : ℝ)) ∈ basePolytope b := by
    convert average_mem_basePolytope (by omega) basis using 4 with i
    simpa [add_comm] using (card_shift i).symm
  simpa only [smul_sum, ← convexHull_pair, ← convexHull_smul, Set.smul_set_insert, Set.smul_set_singleton, smul_zero]
    using zonotopes_cover N d b _ mem

end CircularFlows
