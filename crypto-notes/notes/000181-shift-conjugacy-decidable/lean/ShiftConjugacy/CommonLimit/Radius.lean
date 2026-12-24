import ShiftConjugacy.NegativeCoefficients.Hubs.RichHubs
import ShiftConjugacy.NegativeCoefficients.SafeSteps
/-!
# The choice of the radius

A rich hub has a radius r at which the paths among the satellites converge, while the first returns f to the hub have
norm greater than 1. This is the paper's "r slightly greater than 1/λ".

In place of the Perron–Frobenius theorem, 1/λ is defined as the last radius at which |f| ≤ 1. The paths among the
satellites converge there, because they are parts of first returns. So W has a polynomial matrix that is nearly its
inverse, and this is an open condition on the radius.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Hub ι}

namespace ChoiceOfRadius
variable {x y z f : Series} {ε : ℝ}

/-! ## The norm as a function of the radius -/

/-- A partial sum of the norm at the radius ρ. -/
def partialNorm (x : Series) (K : ℕ) (ρ : ℝ) : ℝ := ∑ k ∈ range K, ‖coeff k x‖ * ρ ^ k

theorem continuous_partialNorm (x : Series) (K : ℕ) : Continuous (partialNorm x K) := by unfold partialNorm; fun_prop

theorem partialNorm_zero (h : constantCoeff x = 0) (K : ℕ) : partialNorm x K 0 = 0 :=
  sum_eq_zero fun k _ => by cases k <;> simp [h]

/-- The norm of a polynomial changes little when the radius does. -/
theorem partialNorm_open {ρ a b : ℝ} (hx : x ∈ polys) (h : ∀ K, partialNorm x K ρ ≤ a) (hab : a < b) :
    ∀ᶠ s in 𝓝 ρ, 0 ≤ s → ∀ K, partialNorm x K s ≤ b := by
  obtain ⟨d, degree⟩ := eventually_atTop.1 (mem_polys.1 hx)
  filter_upwards [((continuous_partialNorm x d).tendsto ρ).eventually_lt_const ((h d).trans_lt hab)]
    with s near nonneg K
  refine le_trans ?_ near.le
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left K d)) fun _ _ _ => by positivity).trans ?_
  simp [sum_range_add, fun k => degree (d + k) (Nat.le_add_right _ _), partialNorm]

/-- There is a last radius at which |f| ≤ 1. It is less than 1, because some coefficient of f is at least 2. -/
theorem exists_critical_radius (nonneg : 0 ≤ f) (const : constantCoeff f = 0) (grows : Grows f) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ IsGreatest {ρ | ρ ≤ 1 ∧ ∀ K, partialNorm f K ρ ≤ 1} ρ := by
  let s : Set ℝ := {ρ | ρ ≤ 1 ∧ ∀ K, partialNorm f K ρ ≤ 1}
  have zero : 0 ∈ s := ⟨zero_le_one, fun K => by rw [partialNorm_zero const]; exact zero_le_one⟩
  have closed : IsClosed s := isClosed_Iic.and <| by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun K => isClosed_le (continuous_partialNorm f K) continuous_const
  have last := closed.isGreatest_csSup ⟨0, zero⟩ ⟨1, fun _ h => h.1⟩
  refine ⟨sSup s, last.2 zero, last.1.1.lt_of_ne fun one => ?_, last⟩
  obtain ⟨k, two⟩ := (grows.eventually_gt_atTop 1).exists
  have total := last.1.2 (k + 1)
  simp only [one, partialNorm, one_pow, mul_one] at total
  have term := (single_le_sum (f := (‖coeff · f‖)) (fun _ _ => norm_nonneg _) (self_mem_range_succ k)).trans total
  rw [norm_coeff nonneg] at term
  exact two.not_ge (mod_cast term)

/-! ## Convergence of the paths among the satellites -/

variable [Radius]

theorem mem_of_mul_le (hz : z ∈ 𝒪) (hx : 0 ≤ x) (ne : x ≠ 0) (hy : 0 ≤ y) (le : x * y ≤ z) : y ∈ 𝒪 :=
  let ⟨_, bound⟩ := hz
  let ⟨k, term⟩ := exists_X_pow_le hx ne
  (bound.of_le (mul_nonneg (X_pow_nonneg k) hy) ((mul_le_mul_of_nonneg_right term hy).trans le)).unshift.mem

/-- Every path among the satellites is part of a first return to the hub. -/
theorem satellites_converge (h : RichHub D) (returns : D.firstReturns ∈ 𝒪) : MatrixIn 𝒪 D.W⁻¹ := fun i j => by
  obtain ⟨a, exit⟩ := Function.ne_iff.1 h.a_ne
  obtain ⟨b, entrance⟩ := Function.ne_iff.1 h.b_ne
  have toHub := mem_of_mul_le returns (h.a_nonneg a) exit (h.col_nonneg a) (h.le_firstReturns a)
  have across := mem_of_mul_le toHub (h.b_nonneg b) entrance (h.W.inv_nonneg a b)
    (by rw [mul_comm]; exact le_dot (h.W.inv_nonneg a) h.b_nonneg b)
  obtain ⟨s, detour⟩ := h.W.dominate (fun i j => (h.grows i j).ne_zero) a b i j
  exact mem_of_mul_le across (X_pow_nonneg s) (X_pow_pos s).ne' (h.W.inv_nonneg i j) detour

/-- If the inverse converges, a truncation of it is nearly an inverse. -/
theorem exists_near_inverse {W : SeriesMatrix ι} (hW : Plain W) (paths : MatrixIn 𝒪 W⁻¹) (hε : 0 < ε) :
    ∃ T : SeriesMatrix ι, MatrixIn polys T ∧ ∀ i j, NormLE ((1 - T * W) i j) ε := by
  have limit (i j) : Converges atTop (fun K => (W⁻¹.map (truncate K) * W) i j) ((W⁻¹ * W) i j) :=
    converges_sum fun k _ => (converges_truncate (paths i k)).mul (converges_const (hW.polys.to𝒪 k j))
  rw [hW.acyclic.inv_mul] at limit
  obtain ⟨K, near⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => (limit i j).near ε hε).exists
  exact ⟨W⁻¹.map (truncate K), fun _ _ => truncate_mem_polys _ _,
    fun i j => (near i j).neg.cast (neg_sub _ _).symm le_rfl⟩

/-- Conversely, if a polynomial matrix T is nearly an inverse, the inverse converges: iterate U ↦ T + (I - TW) U. -/
theorem converges_of_near_inverse {W T : SeriesMatrix ι} (hW : Acyclic W) (hT : MatrixIn polys T)
    (near : ∀ i j, NormLE ((1 - T * W) i j) ε) (lt_one : ε < 1) (contracts : Fintype.card ι * ε ≤ 1 / 2) :
    MatrixIn 𝒪 W⁻¹ := by
  obtain ⟨B, nonneg, bound⟩ := ((eventually_ge_atTop 0).and hT.to𝒪.eventually_normLE).exists
  have approx (n) : ∃ U : SeriesMatrix ι, ∀ i j, X ^ n ∣ (W⁻¹ - U) i j ∧ NormLE (U i j) (2 * B) := by
    induction n with
    | zero => exact ⟨0, fun i j => ⟨by simp, normLE_zero (by linarith)⟩⟩
    | succ n ih =>
      obtain ⟨U, hU⟩ := ih
      have error : W⁻¹ - (T + (1 - T * W) * U) = (1 - T * W) * (W⁻¹ - U) := by
        rw [mul_sub, sub_mul _ _ W⁻¹, mul_assoc, hW.mul_inv, one_mul, mul_one, sub_sub]
      refine ⟨T + (1 - T * W) * U, fun i j => ⟨?_, ?_⟩⟩
      · rw [error, pow_succ']
        exact dvd_sum fun k _ => mul_dvd_mul (X_dvd_iff.2 ((near i k).const lt_one)) (hU k j).1
      · refine ((bound i j).add (normLE_sum fun k _ => (near i k).mul (hU k j).2)).mono ?_
        rw [sum_const, card_univ, nsmul_eq_mul]; nlinarith
  exact fun i j => (normLE_of_approx fun n => (approx n).elim fun U hU => ⟨U i j, hU i j⟩).mem

end ChoiceOfRadius

open ChoiceOfRadius in
/-- **Take r just beyond the radius at which the first returns have norm 1.** -/
theorem exists_radius (h : RichHub D) : ∃ _ : Radius, MatrixIn 𝒪 D.W⁻¹ ∧ ¬ NormLE D.firstReturns 1 := by
  obtain ⟨ρ, nonneg, lt_one, ⟨-, returns⟩, last⟩ :=
    exists_critical_radius h.firstReturns_nonneg h.firstReturns_const h.firstReturns
  obtain ⟨ε, pos, small⟩ : ∃ ε : ℝ, 0 < ε ∧ (Fintype.card ι + 1) * ε = 1 / 2 :=
    ⟨1 / 2 / (Fintype.card ι + 1), by positivity, by field_simp⟩
  have : 0 ≤ Fintype.card ι * ε := by positivity
  obtain ⟨T, hT, near⟩ : ∃ T : SeriesMatrix ι, MatrixIn polys T ∧
      ∀ i j K, partialNorm ((1 - T * D.W) i j) K ρ ≤ ε / 2 := by
    obtain rfl | positive := nonneg.eq_or_lt
    · exact ⟨1, .one, fun i j K => by rw [one_mul, partialNorm_zero (h.W.const i j)]; linarith⟩
    · let _ : Radius := ⟨ρ, positive, lt_one⟩
      exact exists_near_inverse h.W (satellites_converge h ⟨1, returns⟩) (half_pos pos)
  -- At a slightly larger radius, T is still nearly an inverse.
  obtain ⟨s, larger, below, near⟩ := Eventually.exists_gt <| (eventually_lt_nhds lt_one).and <|
    eventually_all.2 fun i => eventually_all.2 fun j =>
      partialNorm_open (MatrixIn.one.sub (hT.mul h.W.polys) i j) (near i j) (half_lt_self pos)
  have positive := nonneg.trans_lt larger
  let radius : Radius := ⟨s, positive, below⟩
  refine ⟨radius, ?_, fun returns => larger.not_ge (last ⟨below.le, returns⟩)⟩
  exact converges_of_near_inverse (ε := ε) h.W.acyclic hT (fun i j => near i j positive.le) (by linarith) (by linarith)

end
end ShiftConjugacy
