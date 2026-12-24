import Vrf.Math.Torus.Proof.Tail
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! A nonsingular integer matrix keeps the uniform law of the torus; counting residues by volume. -/
noncomputable section
namespace Vrf.Torus
open MeasureTheory Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An integer matrix acting on the torus. -/
def act (T : ℝ) (M : Matrix ι ι ℤ) : (ι → AddCircle T) →+ (ι → AddCircle T) where
  toFun t u := ∑ v, M u v • t v
  map_zero' := by funext u; simp
  map_add' s t := by funext u; simp [sum_add_distrib]

omit [DecidableEq ι] in
theorem act_coe (T : ℝ) (M : Matrix ι ι ℤ) (t : ι → ℝ) (u : ι) :
    act T M (fun v => (t v : AddCircle T)) u = ((∑ v, (M u v : ℝ) * t v : ℝ) : AddCircle T) := by
  change ∑ v, M u v • (QuotientAddGroup.mk' _ (t v)) = QuotientAddGroup.mk' _ _
  rw [map_sum]
  exact sum_congr rfl fun v _ => by rw [← map_zsmul, zsmul_eq_mul]

theorem act_surj (T : ℝ) {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) : Function.Surjective (act T M) := by
  intro y
  choose z hz using fun u => QuotientAddGroup.mk_surjective (y u)
  let R : Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix M
  have hR : IsUnit R.det := by
    rw [← RingHom.map_det]; simpa using hM
  refine ⟨fun v => ((R⁻¹ *ᵥ z) v : ℝ), funext fun u => ?_⟩
  rw [act_coe, ← hz u]
  have : (R *ᵥ (R⁻¹ *ᵥ z)) u = z u := by rw [mulVec_mulVec, mul_nonsing_inv _ hR, one_mulVec]
  rw [← this]; rfl

theorem pack (q : ℕ) [NeZero q] {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (F : Set (ι → ℝ)) (hF : MeasurableSet F)
    (A : Finset (ι → ZMod q)) (s : Finset ι) (c r : ι → ℝ) (hr : ∀ u ∈ s, 0 ≤ r u)
    (h : ∀ a ∈ A, ∀ f ∈ F, (∀ v, f v ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) → ∀ u ∈ s,
      ∃ n : ℤ, |∑ v, (M u v : ℝ) * ((a v).val + f v) - c u - n * q| ≤ r u) :
    (A.card : ℝ) * (cube ι).real F ≤ (q : ℝ) ^ Fintype.card ι * ∏ u ∈ s, 2 * r u / q := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have : Fact ((0 : ℝ) < q) := ⟨hq⟩
  let G := ι → AddCircle (q : ℝ)
  let T : Set G := Set.univ.pi fun u => if u ∈ s then Metric.closedBall ((c u : ℝ) : AddCircle (q : ℝ)) (r u) else Set.univ
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun u => by split_ifs <;> measurability
  have h1 : MeasurePreserving (act q M) (volume : Measure G) volume :=
    AddMonoidHom.measurePreserving (continuous_pi fun u => continuous_finsetSum _ fun v _ => by fun_prop)
      (act_surj _ hM) rfl
  let B : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ioc (-1 / 2) (-1 / 2 + q)
  have h2 : MeasurePreserving (fun (t : ι → ℝ) v => (t v : AddCircle (q : ℝ))) (volume.restrict B) (volume : Measure G) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun _ => AddCircle.measurePreserving_mk (q : ℝ) (-1 / 2)
  have h3 := (h1.comp h2).measure_preimage hT.nullMeasurableSet
  rw [Measure.restrict_apply ((h1.comp h2).measurable hT)] at h3
  let C : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ioc (-1 / 2) (1 / 2)
  have hC : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  let P : (ι → ZMod q) → Set (ι → ℝ) := fun a => (fun t => t + fun v => -((a v).val : ℝ)) ⁻¹' (F ∩ C)
  have hP : ∀ a, MeasurableSet (P a) := fun a => measurable_add_const _ (hF.inter hC)
  have hv : ∀ a, volume (P a) = cube ι F := fun a => by
    rw [measure_preimage_add_right, cube, ← Measure.restrict_pi_pi, ← volume_pi, Measure.restrict_apply hF]
  have hd : Set.PairwiseDisjoint (A : Set _) P := fun a _ a' _ ne => by
    refine Set.disjoint_left.2 fun t ha ha' => ne (funext fun v => ZMod.val_injective q ?_)
    have e1 := ha.2 v trivial
    have e2 := ha'.2 v trivial
    simp only [Pi.add_apply, Set.mem_Ioc] at e1 e2
    have l1 : ((a v).val : ℝ) < (a' v).val + 1 := by linarith [e1.1, e1.2, e2.1, e2.2]
    have l2 : ((a' v).val : ℝ) < (a v).val + 1 := by linarith [e1.1, e1.2, e2.1, e2.2]
    norm_cast at l1 l2; omega
  have hsub : (⋃ a ∈ A, P a) ⊆ (act q M ∘ fun (t : ι → ℝ) v => (t v : AddCircle (q : ℝ))) ⁻¹' T ∩ B := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨a, ha, ht⟩ := ht
    refine ⟨fun u _ => ?_, fun v _ => ?_⟩
    · beta_reduce
      split_ifs with hu
      · obtain ⟨n, hn⟩ := h a ha _ ht.1 (fun v => ht.2 v trivial) u hu
        simp only [Pi.add_apply, add_add_neg_cancel'_right] at hn
        rw [Function.comp_apply, act_coe, Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub]
        have e : (((∑ v, (M u v : ℝ) * t v - c u : ℝ)) : AddCircle (q : ℝ)) =
            ((∑ v, (M u v : ℝ) * t v - c u - n * q : ℝ) : AddCircle (q : ℝ)) := by
          rw [AddCircle.coe_sub (x := _ - c u), ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period]; simp
        rw [e]
        exact (QuotientAddGroup.norm_mk_le_norm).trans hn
      · trivial
    · have e1 := ht.2 v trivial
      simp only [Pi.add_apply, Set.mem_Ioc] at e1 ⊢
      have l1 : ((a v).val : ℝ) + 1 ≤ q := by exact_mod_cast ZMod.val_lt (a v)
      have l0 : (0 : ℝ) ≤ (a v).val := Nat.cast_nonneg _
      constructor <;> linarith [e1.1, e1.2]
  have h4 := measure_mono (μ := volume) hsub
  rw [h3, measure_biUnion_finset hd fun a _ => hP a] at h4
  simp only [hv, sum_const, nsmul_eq_mul] at h4
  have h5 := ENNReal.toReal_mono (measure_ne_top _ _) h4
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, volume_pi_pi, ENNReal.toReal_prod] at h5
  refine h5.trans ?_
  rw [← prod_ite_mem_eq s, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun u _ => ?_
  split_ifs with hu
  · have := hr u hu
    rw [AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity), mul_div_cancel₀ _ hq.ne']
    exact min_le_right _ _
  · simp
end Vrf.Torus
