import ConcreteGap.Cut.Rule.Coarse
import ConcreteGap.Cut.Field.Markov

/-!
# A pinned center

If the center is pinned to the positive side, its edges are positive unless a neighbor is pinned to the negative side, and
that hardly ever happens. So the sums are needed only for a center that is not pinned.
-/

noncomputable section
namespace ConcreteGap.Messages
open MeasureTheory Real MarkovField
open ENNReal (ofReal)
open scoped ENNReal

theorem linear_form_tail {ι : Type} [Fintype ι] {a : ι → ℝ} {v : ℝ} (variance : a ⬝ᵥ a = v) (pos : 0 < v) (t : ℝ) :
    (stdGaussian ι).real {ξ | t < a ⬝ᵥ ξ} = 1 - normalCDF (t / √v) := by
  have law := congrArg (fun μ : Measure ℝ => μ (Set.Ioi t)) (stdGaussian_map_dotProduct a)
  simp only [variance, gaussianReal_toNNReal] at law
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, Measure.map_apply (by fun_prop) measurableSet_Ioi] at law
  rw [← stdNormal_real_Ioi]
  refine congrArg ENNReal.toReal (law.trans (congrArg _ (Set.ext fun z => ?_)))
  simp [div_lt_iff₀' (sqrt_pos.2 pos)]

theorem positiveChance_mem (n : ℤ) : 0 ≤ positiveChance n ∧ positiveChance n ≤ 1 := by
  unfold positiveChance
  split_ifs <;> norm_num

namespace Lattice

/-- A lower bound for the probability that the center is pinned to the positive side, and two given neighbors are not
pinned to the negative side. -/
def pinnedCenter (L : Lattice) : ℝ :=
  1 - normalCDF (L.N * L.h / √(1 + L.σ ^ 2)) - exp (-((L.N * L.h) ^ 2 / (1 + L.σ ^ 2 - L.ρ 1)))

variable {L : Lattice} {R : ℕ}

/-- A neighbor that is pinned to the other side differs from the center by `2 N h`, far out in the tail of a Gaussian. -/
theorem Fine.pinnedCenter_le (fine : L.Fine) (R : ℕ) : L.pinnedCenter ≤ (stdGaussian _).real
    {ξ | L.N * L.h < L.sample R ξ none ∧ -(L.N * L.h) < L.sample R ξ (some (1, [])) ∧
      -(L.N * L.h) < L.sample R ξ (some (2, []))} := by
  obtain ⟨row, linear, covariance⟩ := exists_rows fine.toValid R
  have θ : 0 ≤ L.N * L.h := mul_nonneg (Nat.cast_nonneg _) fine.h_pos.le
  have gap : 0 < 1 + L.σ ^ 2 - L.ρ 1 := by
    have := fine.vEdge_pos
    unfold vEdge at this
    nlinarith [sq_nonneg L.σ]
  have own : row none ⬝ᵥ row none = 1 + L.σ ^ 2 := by
    simp [covariance, ρ_zero, mem_treeBall, treeDepth, treeDist, MarkovField.covariance]
  have jump (i : Fin 3) : (stdGaussian _).real {ξ | 2 * (L.N * L.h) < (row none - row (some (i, []))) ⬝ᵥ ξ} ≤
      exp (-((L.N * L.h) ^ 2 / (1 + L.σ ^ 2 - L.ρ 1))) / 2 := by
    rw [linear_form_tail (v := 2 * (1 + L.σ ^ 2 - L.ρ 1)) _ (by positivity)]
    · refine (one_sub_normalCDF_le (by positivity)).trans_eq ?_
      rw [div_pow, sq_sqrt (by positivity)]
      congr 2
      field_simp
    · simp [covariance, ρ_zero, mem_treeBall, treeDepth, treeDist, MarkovField.covariance]
      ring
  have center := linear_form_tail own (by positivity) (L.N * L.h)
  have cover (A B C D : Set (Fin 5 ⊕ Fin 3 × Noise R → ℝ)) (h : A ⊆ B ∪ C ∪ D) :
      (stdGaussian _).real A - (stdGaussian _).real B - (stdGaussian _).real C ≤ (stdGaussian _).real D := by
    linarith [measureReal_mono (μ := stdGaussian _) h, measureReal_union_le (μ := stdGaussian _) (B ∪ C) D,
      measureReal_union_le (μ := stdGaussian _) B C]
  refine le_trans ?_ (cover {ξ | L.N * L.h < row none ⬝ᵥ ξ} {ξ | 2 * (L.N * L.h) < (row none - row (some (1, []))) ⬝ᵥ ξ}
    {ξ | 2 * (L.N * L.h) < (row none - row (some (2, []))) ⬝ᵥ ξ} _ fun ξ => ?_)
  · rw [pinnedCenter]
    linarith [jump 1, jump 2]
  · simp only [linear, sub_dotProduct, Set.mem_union, Set.mem_ofPred_eq]
    intro large
    by_contra! ⟨⟨first, second⟩, none⟩
    linarith [none large (by linarith)]

/-- **From the sums to a rule.** Suppose that `Φ` is at most the probability that two given edges are positive, and
vanishes for a pinned center. Then its sum and the contribution of a pinned center can be added. -/
theorem Fine.hasRule (fine : L.Fine) (rule : MonotoneRule R) {Us : List Round} (deep : Us.length ≤ R + 1)
    {Φ : ℤ → ℤ → ℤ → ℤ → ℝ≥0∞} {p c : ℝ} (vanishes : ∀ τ n₀ n₁ n₂, (L.N : ℤ) ≤ τ → Φ τ n₀ n₁ n₂ = 0)
    (free : ∀ Y, Φ (typeOf L.h (Y none)) (run L.h L.N Us (farBranch Y 0)) (run L.h L.N Us (farBranch Y 1))
      (run L.h L.N Us (farBranch Y 2)) ≤ ofReal (rule.edgePositive Y 1 * rule.edgePositive Y 2))
    (pinned : ∀ Y i, (L.N : ℤ) ≤ typeOf L.h (Y none) → -(L.N : ℤ) ≤ typeOf L.h (Y (some (i, []))) →
      rule.edgePositive Y i = 1)
    (sums : ofReal p ≤ L.center Us Φ) (enough : 1 / 2 - c / 3 ≤ p + L.pinnedCenter) : L.HasRule R c := by
  refine ⟨rule, enough.trans ?_⟩
  have far (i : Fin 3) : Measurable fun ξ => farBranch (L.sample R ξ) i :=
    Measurable.of_eval fun _ => (measurable_sample R).eval
  have edge (i : Fin 3) : Measurable fun ξ => rule.edgePositive (L.sample R ξ) i := by
    have vote : Measurable rule.vote := by simpa using rule.measurable.floor
    exact measurable_of_two_integers (fun a b => positiveChance (a + b)) (vote.fun_comp (far i))
      (vote.fun_comp (measurable_node (measurable_sample R).eval (far _) (far _)))
  have finite : ∫⁻ ξ, ofReal (rule.edgePositive (L.sample R ξ) 1 * rule.edgePositive (L.sample R ξ) 2) ∂stdGaussian _ ≤ 1 :=
    (lintegral_mono fun ξ => ENNReal.ofReal_le_one.2
      (mul_le_one₀ (positiveChance_mem _).2 (positiveChance_mem _).1 (positiveChance_mem _).2)).trans (by simp)
  rw [integral_eq_lintegral_of_nonneg_ae (hfm := ((edge 1).fun_mul (edge 2)).aestronglyMeasurable)
      (by exact .of_forall fun ξ => mul_nonneg (positiveChance_mem _).1 (positiveChance_mem _).1),
    ← ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top finite)]
  refine ENNReal.ofReal_add_le.trans ((add_le_add (sums.trans (fine.center_le deep Φ))
    (ENNReal.ofReal_le_of_le_toReal (fine.pinnedCenter_le R))).trans ?_)
  have value (t : ℝ) (v : TreeVertex) : Measurable fun ξ => t < L.sample R ξ v :=
    measurable_const.lt (measurable_sample R).eval
  rw [← one_mul (stdGaussian _ _), ← lintegral_indicator_const ((value _ _).and ((value _ _).and (value _ _))).setOf]
  refine (le_lintegral_add _ _).trans (lintegral_mono fun ξ => ?_)
  simp only [Set.indicator_apply]
  split
  · next event =>
    have center : (L.N : ℤ) ≤ typeOf L.h (L.sample R ξ none) := (le_typeOf fine.h_pos).2 (by simpa using event.1)
    rw [vanishes _ _ _ _ center, pinned _ 1 center ((le_typeOf fine.h_pos).2 (by simpa using event.2.1)),
      pinned _ 2 center ((le_typeOf fine.h_pos).2 (by simpa using event.2.2))]
    simp
  · simpa only [add_zero] using free _

end Lattice
end ConcreteGap.Messages
