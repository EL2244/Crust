import Shared.Probability.Fourier.Cube
import Shared.Probability.Basic
import Shared.Complexity.Math.F2

/-!
# Noisy one-time pads

A *pad* here is a random bit together with public data. We measure how well someone with the key can *read* the bit from the
data, and how much the data *leak* about it to anyone. When independent pads are added, the noise adds up and the leaks
multiply.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Finset
open Classical

variable {E ι : Type} [Fintype ι]

/-- The sum of independent pads, with all their public data. -/
def sumOfPads (μ : ι → Law (E × F2)) : Law ((ι → E) × F2) := (Law.pi μ).map fun c => (fun i => (c i).1, ∑ i, (c i).2)

/-! ## Noise -/

/-- The probability that `read` gets the pad wrong. -/
def noise (read : E → F2) (μ : Law (E × F2)) : ℝ := μ.pr fun c => c.2 + read c.1 = 1

theorem noise_sumOfPads_le (read : ι → E → F2) (μ : ι → Law (E × F2)) :
    noise (fun e => ∑ i, read i (e i)) (sumOfPads μ) ≤ ∑ i, noise (read i) (μ i) := by
  refine le_trans ((Law.pi μ).pr_mono (E' := fun c => ∃ i, (c i).2 + read i (c i).1 = 1) fun c wrong => ?_)
    ((Law.pr_exists_le _ _).trans (sum_le_sum fun i _ => (Law.pr_pi_apply μ i fun c => c.2 + read i c.1 = 1).le))
  by_contra none
  exact zero_ne_one ((sum_eq_zero fun i _ => F2.ne_one_iff.1 fun h => none ⟨i, h⟩).symm.trans (sum_add_distrib.trans wrong))

/-- The piling-up lemma. -/
theorem noise_sumOfPads (read : ι → E → F2) (μ : ι → Law (E × F2)) :
    1 - 2 * noise (fun e => ∑ i, read i (e i)) (sumOfPads μ) = ∏ i, (1 - 2 * noise (read i) (μ i)) := by
  simp only [noise, ← Law.ex_bitSign]
  rw [← Law.ex_pi_prod]
  exact (Law.pi μ).ex_congr fun c => by rw [← bitSign_sum, sum_add_distrib]; rfl

/-! ## Leaks -/

variable [Fintype E]

/-- The largest correlation of the pad with a function of the public data. -/
def leak (μ : Law (E × F2)) : ℝ := ∑ e, |μ.ex fun c => if c.1 = e then bitSign c.2 else 0|

theorem leak_nonneg (μ : Law (E × F2)) : 0 ≤ leak μ := sum_nonneg fun _ _ => abs_nonneg _

theorem ex_le_leak (μ : Law (E × F2)) {guess : E → ℝ} (bounded : ∀ e, |guess e| ≤ 1) :
    (μ.ex fun c => guess c.1 * bitSign c.2) ≤ leak μ := by
  rw [μ.ex_comp_mul (c := Prod.fst) fun _ => mem_univ _]
  exact sum_le_sum fun e _ => (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (bounded e))

theorem leak_le {μ : Law (E × F2)} {ε : ℝ}
    (h : ∀ guess : E → ℝ, (∀ e, |guess e| ≤ 1) → (μ.ex fun c => guess c.1 * bitSign c.2) ≤ ε) : leak μ ≤ ε := by
  let best (e : E) : ℝ := SignType.sign (μ.ex fun c => if c.1 = e then bitSign c.2 else 0)
  have bounded (s : SignType) : |(s : ℝ)| ≤ 1 := by cases s <;> simp
  refine le_trans ?_ (h best fun _ => bounded _)
  rw [μ.ex_comp_mul (c := Prod.fst) fun _ => mem_univ _]
  exact sum_le_sum fun e _ => (sign_mul_self _).ge

theorem leak_le_one (μ : Law (E × F2)) : leak μ ≤ 1 := leak_le fun _ bounded =>
  μ.ex_le_const fun c => (le_abs_self _).trans (by rw [abs_mul, abs_bitSign, mul_one]; exact bounded _)

theorem leak_sumOfPads [DecidableEq ι] (μ : ι → Law (E × F2)) : leak (sumOfPads μ) = ∏ i, leak (μ i) := by
  simp only [leak]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun e _ => ?_
  rw [← abs_prod, ← Law.ex_pi_prod, sumOfPads, Law.ex_map]
  refine congrArg abs ((Law.pi μ).ex_congr fun c => ?_)
  split_ifs with same
  · exact (bitSign_sum _ _).trans (prod_congr rfl fun i _ => (ite_eq_left (congrFun same i)).symm)
  · obtain ⟨i, ne⟩ := Function.ne_iff.1 same
    exact (prod_eq_zero (mem_univ i) (ite_eq_right ne)).symm

/-- A pad that leaks little hides a bit that is added to it. -/
theorem close_add_pad (μ : Law (E × F2)) (m : F2) : Close (leak μ) (μ.map fun c => (c.1, c.2 + m)) μ := by
  rcases F2.eq_zero_or_one m with rfl | rfl
  · exact Close.of_eq (by simp only [add_zero]; exact μ.map_id) (leak_nonneg μ)
  refine close_of_pr_le fun P => ?_
  have := ex_le_leak μ (guess := fun e => (if P (e, 1) then 1 else 0) - if P (e, 0) then 1 else 0) fun e => by
    split_ifs <;> simp
  rw [Law.pr_map, Law.pr_eq, Law.pr_eq, ← sub_le_iff_le_add', ← Law.ex_sub]
  refine le_trans (μ.ex_mono fun ⟨e, b⟩ => ?_) this
  rcases F2.eq_zero_or_one b with rfl | rfl
  · simp only [zero_add, bitSign_zero, mul_one, le_refl]
  · simp only [show (1 + 1 : F2) = 0 from rfl, bitSign_one]
    linarith

end RefutingSat.Dense
