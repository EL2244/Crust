import Vrf.Math.Leftover.Statement
/-! # Variance proxies of ternary values and of noise summed over a uniform subset -/
noncomputable section
namespace Vrf.Leftover.Proof
open Classical Common Subgaussian Digest Real Finset
open scoped ENNReal Nat

theorem six_pow_le (n : ℕ) : 6 ^ (n + 1) * (n + 1)! ≤ 3 * (2 * (n + 1))! := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by ring, Nat.factorial_succ (2 * (n + 1) + 1), Nat.factorial_succ (2 * (n + 1)),
      Nat.factorial_succ (n + 1), pow_succ]
    generalize (2 * (n + 1))! = F at *; generalize (n + 1)! = f at *; generalize 6 ^ (n + 1) = s at *
    calc s * 6 * ((n + 1 + 1) * f) = 6 * (n + 2) * (s * f) := by ring
      _ ≤ ((2 * (n + 1) + 1 + 1) * (2 * (n + 1) + 1)) * (3 * F) := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring
theorem thin_le (x : ℝ) : 2 / 3 + cosh x / 3 ≤ exp (x ^ 2 / 6) := by
  have hc := (x.hasSum_cosh.div_const 3)
  have he : HasSum (fun n : ℕ => (x ^ 2 / 6) ^ n / n !) (exp (x ^ 2 / 6)) := by
    rw [exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  rw [← hasSum_nat_add_iff' 1] at hc he
  have := hasSum_le (fun n => ?_) hc he
  · simp at this; linarith
  have h : ((6 ^ (n + 1) * (n + 1)! : ℕ) : ℝ) ≤ (3 * (2 * (n + 1))! : ℕ) := by exact_mod_cast six_pow_le n
  rw [div_pow, ← pow_mul, div_div, div_div]
  refine div_le_div_of_nonneg_left (by rw [pow_mul]; positivity) (by positivity) ?_
  push_cast at h; linarith
theorem ternary_le (x : ℝ) : 1 / 3 + 2 * cosh x / 3 ≤ exp (x ^ 2 / 3) := by
  have h := thin_le x
  have c := one_le_cosh x
  rw [show x ^ 2 / 3 = x ^ 2 / 6 + x ^ 2 / 6 by ring, exp_add]
  nlinarith
theorem mean_ternary (l : ℝ) : mean ternary (fun b => .ofReal (exp (l * b))) = .ofReal (1 / 3 + 2 * cosh l / 3) := by
  rw [ternary, interval, PMF.monad_map_eq_map, mean_map, mean_unif, Fin.sum_univ_three,
    ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (exp_pos _).le, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by norm_num), cosh_eq]
  congr 1; norm_num; ring
theorem proxy_ternary : Proxy1 ternary (↑) (2 / 3) := fun l => by
  rw [mean_ternary]; exact ENNReal.ofReal_le_ofReal ((ternary_le l).trans_eq (by ring_nf))

theorem cast_subsetSum {M : ℕ} (e : Fin M → ℤ) (u : Fin M → Bool) (l : ℝ) :
    l * (subsetSum e u : ℤ) = ∑ n, (if u n then l else 0) * (e n : ℝ) := by
  simp only [subsetSum, Int.cast_sum, mul_sum]; exact sum_congr rfl fun n _ => by split_ifs <;> simp
theorem thin_ternary (M : ℕ) : Thin (Subgaussian.pi fun _ : Fin M => ternary) (M / 3) := fun l => by
  simp only [mean_bind, mean_map, cast_subsetSum, ofReal_exp_sum]
  have inner (u : Fin M → Bool) :=
    mean_pi_prod (fun _ : Fin M => ternary) fun n b => .ofReal (exp ((if u n then l else 0) * (b : ℝ)))
  rw [mean_comm, mean_congr _ fun u _ => inner u, show unif (Fin M → Bool) = Subgaussian.pi fun _ => unif Bool from by
    rw [pi_eq_each]; exact unif_pi, mean_pi_prod (fun _ : Fin M => unif Bool) fun _ c => mean ternary fun b => .ofReal (exp ((if c then l else 0) * (b : ℝ)))]
  have one : (mean (unif Bool) fun c => mean ternary fun b => .ofReal (exp ((if c then l else 0) * (b : ℝ)))) ≤
      .ofReal (exp (l ^ 2 / 6)) := by
    have c := one_le_cosh l
    simp only [mean_ternary]
    rw [mean_unif, Fintype.sum_bool, ← ENNReal.ofReal_add (by positivity) (by positivity), Fintype.card_bool,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_trans (by simp; linarith) (thin_le l))
  refine (prod_le_prod' fun _ _ => one).trans_eq ?_
  rw [← ofReal_exp_sum]; congr 2; simp; ring
theorem thin_of_proxy {M : ℕ} (ψ : PMF (Fin M → ℤ)) (v : ℝ) (hv : 0 ≤ v) (h : Proxy ψ (fun e i => e i) v) : Thin ψ (M * v) := fun l => by
  simp only [mean_bind, mean_map, cast_subsetSum]
  rw [mean_comm]
  refine mean_le _ fun u _ => (h _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  have : ∑ n, (if u n then l else 0) ^ 2 ≤ M * l ^ 2 :=
    (sum_le_sum (g := fun _ => l ^ 2) fun n _ => by split_ifs <;> simp [sq_nonneg]).trans_eq (by simp)
  nlinarith [mul_le_mul_of_nonneg_left this hv]
theorem proxies : Proxies := ⟨proxy_ternary, fun M => ⟨thin_ternary M, thin_of_proxy⟩⟩
end Vrf.Leftover.Proof
