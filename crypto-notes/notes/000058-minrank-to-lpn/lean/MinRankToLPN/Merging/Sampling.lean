import Shared.Probability.Concentration.Chernoff

/-!
# One choice of the coins that suits many events

Both kinds of colouring are found by the probabilistic method, with a Chernoff bound and a union bound. Each bit of the position
gets an independent sample. If there are `2 ^ L` events, one outcome makes each of them happen about as often as expected, up to `L`.
-/

noncomputable section
namespace MinRankToLPN.Merging
open Finset Real

variable {E I Ω : Type} [Fintype E] [Fintype I] (μ : I → Law Ω) (A : E → I → Ω → Prop) [∀ e i, DecidablePred (A e i)] {L : ℕ}

theorem exists_sample (few : Fintype.card E ≤ 2 ^ L) (t : ℝ) : ∃ x : I → Ω, (∀ i, x i ∈ (μ i).support) ∧
    ∀ e, t * #{i | A e i (x i)} ≤ L + (exp t - 1) * ∑ i, (μ i).pr (A e i) := by
  let excess (e : E) (x : I → Ω) : ℝ := t * #{i | A e i (x i)} - (∑ i, (μ i).pr (A e i)) * (exp t - 1)
  have one (e) : ((Law.pi μ).ex fun x => exp (excess e x)) ≤ 1 := by
    simp only [excess, exp_sub]
    rw [Law.ex_div_const, div_le_one (exp_pos _)]
    exact Law.subPoisson_count μ univ (A e) t
  obtain ⟨x, mem, le⟩ := (Law.pi μ).exists_mem_le_ex fun x => ∑ e, exp (excess e x)
  refine ⟨x, Law.mem_support_pi.1 mem, fun e => ?_⟩
  have all : exp (excess e x) ≤ exp L := calc
    _ ≤ ∑ e, exp (excess e x) := single_le_sum (f := fun e => exp (excess e x)) (fun _ _ => exp_nonneg _) (mem_univ e)
    _ ≤ ∑ _e : E, 1 := le.trans <| (Law.ex_sum _ _ _).trans_le (sum_le_sum fun e _ => one e)
    _ ≤ 2 ^ L := by simpa using (Nat.cast_le (α := ℝ)).2 few
    _ ≤ exp L := (pow_le_pow_left₀ zero_le_two exp_one_gt_two.le L).trans_eq (exp_one_pow L)
  simp only [exp_le_exp, excess] at all
  linarith

theorem exists_sample_few (few : Fintype.card E ≤ 2 ^ L) : ∃ x : I → Ω, (∀ i, x i ∈ (μ i).support) ∧
    ∀ e, (#{i | A e i (x i)} : ℝ) ≤ L + 2 * ∑ i, (μ i).pr (A e i) := by
  refine (exists_sample μ A few 1).imp fun x h => ⟨h.1, fun e => ?_⟩
  have := mul_le_mul_of_nonneg_right exp_one_lt_three.le (sum_nonneg (s := univ) fun i _ => (μ i).pr_nonneg (A e i))
  linarith [h.2 e]

theorem exists_sample_many (few : Fintype.card E ≤ 2 ^ L) : ∃ x : I → Ω,
    ∀ e, ∑ i, (μ i).pr (A e i) ≤ 2 * (L + #{i | A e i (x i)}) := by
  refine (exists_sample μ A few (-1)).imp fun x h e => ?_
  have := mul_le_mul_of_nonneg_right exp_neg_one_lt_half.le (sum_nonneg (s := univ) fun i _ => (μ i).pr_nonneg (A e i))
  linarith [h.2 e]

end MinRankToLPN.Merging
