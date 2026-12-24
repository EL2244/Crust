import Forrelation.Pairs.GeneratingFunction
import Forrelation.Pairs.OneState

/-!
# The dimensions that belong to the pairs have a small total (Sections 4, 5, 9 and 10)

This is the central estimate of both parts of the paper. For a triangular matrix, each pair of variables has three dimensions
`σᵢⱼ`, `τᵢⱼ` and `κᵢⱼ`. Their sums over all pairs are bounded on average, independently of the number of variables:

1. `Minors`: `κ - σ - τ` is the loss `Zᵢ Zⱼ w` of the rank `w`.
2. `Overlaps` and `OneState`: `∑ σ ≤ S₀ - (u - X)² w` and `∑ τ ≤ S₀ - (u - Y)² w`, where `S₀` is an explicit count.
3. `GeneratingFunction`: on the generating function `⟨w⟩`, the operators `u - X`, `u - Y` and `Z` are derivatives.
4. Here: `⟨w⟩` is bounded, so its second derivatives are small on average.

The paper argues once for Part I and again for Part II, where it uses a family of matrices with one for each state. We need
only the submatrices of one matrix for each bound on the degree.
-/

noncomputable section
namespace Forrelation
open Finset

variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- A way of summing over states and degrees. The bounds on the degree are `u = r + D` for `r < N`. The parameters range over a
box, on which all states have nonnegative weight and `q ≤ qMax`. -/
structure Averaging (ι : Type) extends Profile ι where
  (D N : ℕ)
  box : Box
  qMax : ℝ
  weight_pos : ∀ i, 1 ≤ weight i
  factor_nonneg : ∀ t ∈ box, ∀ i s, 0 ≤ toProfile.factor t i s
  q_le : ∀ t ∈ box, Params.q t ≤ qMax

namespace Averaging
variable (A : Averaging ι) {h h' : ℕ → Quantity ι} {t : Params}

/-- The generating function `⟨h⟩` of a quantity that depends on `r`. It is the paper's times `q ^ D`. -/
def series (h : ℕ → Quantity ι) (t : Params) : ℝ := ∑ r ∈ range A.N, A.gen (r + A.D) (h r) t

/-- `Eₜ ⟨h⟩`. -/
def mean (h : ℕ → Quantity ι) : ℝ := A.box.mean (A.series h)

/-- `Eₜ ⟨∑ᵢ ∑ⱼ hᵢⱼ⟩`, where the pairs are ordered. -/
def total (h : ℕ → ι → ι → Quantity ι) : ℝ := A.mean fun r S => ∑ i, ∑ j, h r i j S

/-- The sum of `kⁿ qᵏ` over the depths `k`, for the largest `q`. -/
def moment (depths : Finset ℕ) (n : ℕ) : ℝ := ∑ k ∈ depths, (k : ℝ) ^ n * A.qMax ^ k

@[fun_prop] theorem continuous_series (h : ℕ → Quantity ι) : Continuous (A.series h) :=
  continuous_finsetSum _ fun _ _ => A.continuous_gen _ _

theorem series_mono (mem : t ∈ A.box) (le : ∀ r < A.N, ∀ S, h r S ≤ h' r S) : A.series h t ≤ A.series h' t :=
  sum_le_sum fun r hr => A.gen_mono (A.factor_nonneg t mem) (le r (mem_range.1 hr))

theorem mean_mono (le : ∀ r < A.N, ∀ S, h r S ≤ h' r S) : A.mean h ≤ A.mean h' :=
  A.box.mean_mono (A.continuous_series h) (A.continuous_series h') fun _ mem => A.series_mono mem le

theorem mean_add : A.mean (fun r S => h r S + h' r S) = A.mean h + A.mean h' := by
  simp only [mean, ← A.box.mean_add (A.continuous_series h) (A.continuous_series h')]
  exact congrArg _ (funext fun t => by simp only [series, Profile.gen_add, sum_add_distrib])

theorem mean_sub : A.mean (fun r S => h r S - h' r S) = A.mean h - A.mean h' :=
  eq_sub_of_add_eq (by simp only [← mean_add, sub_add_cancel])

variable [Fintype κ]

/-- The explicit count. Each monomial is at each depth for at most one `r`, and the chances of the monomials add up to 1. -/
theorem series_depthSum_le (mem : t ∈ A.box) (depths : Finset ℕ) (n : ℕ) :
    A.series (fun r => depthSum κ A.weight (r + A.D) depths n) t ≤ Fintype.card κ * A.moment depths n := by
  have term (T : ι → Bool) (k : ℕ) :
      ∑ r ∈ range A.N, (if degree A.weight T + k = r + A.D then (k : ℝ) ^ n else 0) * A.gen (r + A.D) (countOne T) t ≤
        A.chance T * (k ^ n * A.qMax ^ k) := by
    have := A.chance_nonneg (A.factor_nonneg t mem) T
    have := t.q_pos
    refine le_trans (b := A.chance T * (k ^ n * t.q ^ k)) ?_ (by gcongr; exact A.q_le t mem)
    by_cases hit : ∃ r ∈ range A.N, degree A.weight T + k = r + A.D
    · obtain ⟨r, hr, e⟩ := hit
      rw [sum_eq_single_of_mem r hr fun r' _ ne => by rw [ite_eq_right (by omega), zero_mul], ite_eq_left e, ← e, A.gen_countOne]
      exact le_of_eq (by ring)
    · rw [sum_eq_zero fun r hr => by rw [ite_eq_right fun e => hit ⟨r, hr, e⟩, zero_mul]]
      positivity
  calc _ ≤ ∑ c : Monomial ι κ, A.chance c.1 * A.moment depths n := by
        unfold series depthSum
        simp only [Profile.gen_sum, Profile.gen_const_mul, sum_comm (s := range A.N), moment, mul_sum]
        exact sum_le_sum fun c _ => sum_le_sum fun k _ => term c.1 k
    _ = _ := by simp [Fintype.sum_prod_type, ← sum_mul, ← mul_sum, A.sum_chance]

variable {depths : Finset ℕ} {B : ℕ → MonomialMatrix ι κ K} (banded : ∀ r < A.N, Banded A.weight (r + A.D) depths (B r))
include banded

/-- If the operator `L` is a partial derivative, then `⟨L² w⟩` is small on average, because `⟨w⟩` is bounded. -/
theorem abs_mean_square_le (k : Fin 3) (L : ℕ → Quantity ι → Quantity ι) (empty : ∀ u h, h ∅ = 0 → L u h ∅ = 0)
    (derivative : ∀ u h, h ∅ = 0 → HasPartial k (A.gen u h) (A.gen u (L u h))) :
    |A.mean fun r => L (r + A.D) (L (r + A.D) (rankOn (B r)))| ≤
      2 * (Fintype.card κ * A.moment depths 0) / A.box.radius k ^ 2 := by
  have termwise (h : ℕ → Quantity ι) (zero : ∀ r, h r ∅ = 0) :
      HasPartial k (A.series h) (A.series fun r => L (r + A.D) (h r)) :=
    fun t s => HasDerivAt.fun_sum fun r _ => derivative _ _ (zero r) t s
  refine A.box.abs_mean_second_partial_le (termwise _ fun r => rankOn_empty (B r))
    (termwise _ fun r => empty _ _ (rankOn_empty (B r))) (A.continuous_series _) fun t mem => ⟨?_, ?_⟩
  · exact sum_nonneg fun r _ => A.gen_nonneg (A.factor_nonneg t mem) (rankOn_nonneg _)
  · exact (A.series_mono mem fun r hr => (banded r hr).rankOn_le).trans (A.series_depthSum_le mem depths 0)

omit banded in
theorem mean_depthSum_le (n : ℕ) :
    A.mean (fun r => depthSum κ A.weight (r + A.D) depths n) ≤ Fintype.card κ * A.moment depths n :=
  (A.box.mean_mono (A.continuous_series _) continuous_const fun _ mem => A.series_depthSum_le mem depths n).trans_eq
    (A.box.mean_const _)

variable [DecidableEq κ]

/-- **Proposition 10.5** for `κ`. -/
theorem total_kappa_le : A.total (fun r => kappa (B r)) ≤
    A.total (fun r => sigma (B r)) + A.total (fun r => tau (B r)) +
      2 * (Fintype.card κ * A.moment depths 0) / A.box.radius 2 ^ 2 := by
  have small := A.abs_mean_square_le banded 2 (fun _ h S => ∑ i, opZ i h S) (fun _ h zero => by simp [opZ_apply, zero])
    fun u _ => A.hasPartial_z u
  refine le_trans ?_ (add_le_add le_rfl (le_of_abs_le small))
  simp only [total, ← mean_add]
  refine A.mean_mono fun r hr S => ?_
  have linear (i : ι) : opZ i (fun S => ∑ j, opZ j (rankOn (B r)) S) S = ∑ j, opZ i (opZ j (rankOn (B r))) S := by
    simp only [opZ_apply i, sum_sub_distrib]
  simp only [linear, (banded r hr).triangular.loss_eq, sum_sub_distrib]
  linarith

variable [Infinite K]

/-- **Proposition 10.5** for `σ`. -/
theorem total_sigma_le : A.total (fun r => sigma (B r)) ≤
    Fintype.card κ * A.moment depths 2 + 2 * (Fintype.card κ * A.moment depths 0) / A.box.radius 0 ^ 2 := by
  have small := A.abs_mean_square_le banded 0 (slack A.weight · opX) (fun _ h zero => by simp [slack_apply, opX_apply, zero])
    fun u _ => A.hasPartial_x u
  refine (A.mean_mono fun r hr S => (banded r hr).sum_sigma_le S A.weight_pos).trans ?_
  rw [mean_sub, sub_eq_add_neg]
  exact add_le_add (A.mean_depthSum_le 2) ((neg_le_abs _).trans small)

/-- **Proposition 10.5** for `τ`. -/
theorem total_tau_le : A.total (fun r => tau (B r)) ≤
    Fintype.card κ * A.moment depths 2 + 2 * (Fintype.card κ * A.moment depths 0) / A.box.radius 1 ^ 2 := by
  have small := A.abs_mean_square_le banded 1 (slack A.weight · opY) (fun _ h zero => by simp [slack_apply, opY_apply, zero])
    fun u _ => A.hasPartial_y u
  refine (A.mean_mono fun r hr S => (banded r hr).sum_tau_le S A.weight_pos).trans ?_
  rw [mean_sub, sub_eq_add_neg]
  exact add_le_add (A.mean_depthSum_le 2) ((neg_le_abs _).trans small)

end Averaging
end Forrelation
