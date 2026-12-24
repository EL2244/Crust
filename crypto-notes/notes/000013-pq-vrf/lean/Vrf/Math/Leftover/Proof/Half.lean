import Vrf.Math.Leftover.Proof.Noise
import Vrf.Math.Leftover.Proof.Proxies
/-! # Near 0, a uniform subset halves the variance proxy of independent noises -/
noncomputable section
namespace Vrf.Leftover.Proof
open Classical Common Subgaussian Real Finset
open scoped ENNReal

theorem half_le (x : ℝ) : (exp x + 1) / 2 ≤ exp (x / 2 + x ^ 2 / 8) := by
  have e : (exp x + 1) / 2 = exp (x / 2) * cosh (x / 2) := by
    rw [cosh_eq, mul_div_assoc', mul_add, ← exp_add, ← exp_add]; simp
  rw [e, exp_add]
  exact mul_le_mul_of_nonneg_left ((cosh_le_exp_half_sq _).trans_eq (by ring_nf)) (exp_pos _).le
theorem thinTo_pi {p : PMF ℤ} {v : ℝ} (h : Proxy1 p (↑) v) (M : ℕ) (L : ℝ) :
    ThinTo (Subgaussian.pi fun _ : Fin M => p) (M * (v / 2 + v ^ 2 * L ^ 2 / 16)) L := fun l hl => by
  simp only [mean_bind, mean_map, cast_subsetSum, ofReal_exp_sum]
  have inner (u : Fin M → Bool) :=
    mean_pi_prod (fun _ : Fin M => p) fun n b => .ofReal (exp ((if u n then l else 0) * (b : ℝ)))
  rw [mean_comm, mean_congr _ fun u _ => inner u, show unif (Fin M → Bool) = Subgaussian.pi fun _ => unif Bool from by
    rw [pi_eq_each]; exact unif_pi, mean_pi_prod (fun _ : Fin M => unif Bool) fun _ c => mean p fun b => .ofReal (exp ((if c then l else 0) * (b : ℝ)))]
  have one : (mean (unif Bool) fun c => mean p fun b => .ofReal (exp ((if c then l else 0) * (b : ℝ)))) ≤
      .ofReal (exp ((v / 2 + v ^ 2 * L ^ 2 / 16) * l ^ 2 / 2)) := by
    refine (mean_mono _ fun c _ => h _).trans ?_
    rw [mean_unif, Fintype.sum_bool, ← ENNReal.ofReal_add (by positivity) (by positivity), Fintype.card_bool,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans (by simp) ((half_le (v * l ^ 2 / 2)).trans (exp_le_exp.2 ?_)))
    nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hl).1 (abs_le.1 hl).2) (sq_nonneg (v * l))]
  refine (prod_le_prod' fun _ _ => one).trans_eq ?_
  rw [← ofReal_exp_sum]; congr 2; simp; ring
end Vrf.Leftover.Proof
