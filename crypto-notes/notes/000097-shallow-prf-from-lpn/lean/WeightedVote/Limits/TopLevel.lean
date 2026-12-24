import Shared.Cryptography.Pseudorandom.Basic
import WeightedVote.Limits.WeightedMajority
import WeightedVote.Statements

/-!
# The power of the top level

The top level weighs more than all the others together. So it decides the vote if it is unanimous, and each of its `T`
voters has as much sway, up to a constant factor, as in a plain majority of `T` votes. This is from Section 3.4.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Finset WeightedMajority

variable {N R T : ℕ}

private theorem sum_weights (R : ℕ) : ∑ r : Fin R, (2 : ℤ) ^ (r.val + 1) = 2 ^ (R + 1) - 2 := by
  simp only [pow_succ, ← sum_mul, Fin.sum_univ_eq_sum_range]
  linarith [geom_sum_mul (2 : ℤ) R]

/-! ## A unanimous top level -/

/-- If the top level votes `+1` unanimously, then that side wins. -/
theorem winner_of_unanimous_top (pos : 0 < T) {v : Fin (R + 1) → Str T} (unanimous : ∀ t, v (Fin.last R) t = 0) :
    winner v = 1 := by
  have top : tally (v (Fin.last R)) = T := by simp [tally, unanimous]
  have others : ∑ r : Fin R, 2 ^ (r.val + 1) * -(T : ℤ) ≤ ∑ r : Fin R, 2 ^ (r.val + 1) * tally (v r.castSucc) :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_tally_le _)) (by positivity)
  rw [← sum_mul, sum_weights] at others
  have pos : (0 : ℤ) < T := by exact_mod_cast pos
  refine ite_eq_left ?_
  simp only [total, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, top]
  linarith

/-- The value at the input `0` is `1`, whatever the key is. -/
theorem vote_at_zero_input (pos : 0 < T) (σ : Fin (R + 1) → Fin T → Str N) : vote N (R + 1) T σ 0 = 1 :=
  winner_of_unanimous_top pos fun _ => zero_dotProduct _

/-- So one chosen input tells the vote from a uniform function. -/
theorem vote_not_full : VoteNotFull := fun R T secure => by
  obtain ⟨N, secure, large⟩ := ((secure 1).and (Filter.eventually_ge_atTop 4)).exists
  have fixed : (law (vote N (R N) (T N))).map (· 0) = .pure (winner (0 : Fin (R N) → Str (T N))) := by
    simp [vote, Pi.zero_def]
  have close := (OracleIndist.indist (S' := 0) secure (HasOracleCirc.query.comp_proj (IsProj.const 0))
    (by simp; omega)).accept IsProj.id.hasCirc (winner (0 : Fin (R N) → Str (T N)))
  rw [fixed, show (unif (Str N → F2)).map (· 0) = unif F2 from law_apply 0, ← Law.mass, ← Law.mass, mass_unif] at close
  have := close.trans (one_div_natCast_le (S := 4) (by omega) (by simpa using large))
  norm_num [Law.mass, Law.pr_eq] at this

/-- A polynomial of degree `T` vanishes wherever the vote is `0`. This is why the levels have to be large. -/
theorem top_level_polynomial_vanishes (pos : 0 < T) {σ : Fin (R + 1) → Fin T → Str N} {x : Str N}
    (loses : vote N (R + 1) T σ x = 0) : ∏ t, (1 + x ⬝ᵥ σ (Fin.last R) t) = 0 := by
  obtain ⟨t, against⟩ : ∃ t, x ⬝ᵥ σ (Fin.last R) t ≠ 0 :=
    not_forall.1 fun unanimous => one_ne_zero ((winner_of_unanimous_top pos unanimous).symm.trans loses)
  exact prod_eq_zero (mem_univ t) (by rw [F2.eq_one_of_ne_zero against]; rfl)

/-! ## The result leans toward each voter of the top level -/

/-- The result goes the way of the voter `t` of the top level. -/
def FollowsTopVoter (t : Fin T) (v : Fin (R + 1) → Str T) : Prop := winner v = 1 ↔ sign (v (Fin.last R) t) = 1

/-- The weight of each voter. -/
private def weight (R T : ℕ) (i : Fin (R + 1) × Fin T) : ℝ := 2 ^ (i.1.val + 1)

private theorem le_sway_top (t : Fin T) : 1 / (4 * √T) ≤ sway (weight R T) (Fin.last R, t) := by
  have pos : (0 : ℝ) < T := Nat.cast_pos.2 t.pos
  have nonneg (i) : 0 ≤ weight R T i := by unfold weight; positivity
  have khintchine := le_sway (j := (Fin.last R, t)) nonneg fun i => pow_le_pow_right₀ one_le_two i.1.2
  have sum : ∑ i, weight R T i ≤ 2 * 2 ^ (R + 1) * (√T * √T) := by
    have weights : ∑ r : Fin (R + 1), (2 : ℝ) ^ (r.val + 1) = 2 ^ (R + 1 + 1) - 2 := by exact_mod_cast sum_weights _
    simp only [weight, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, weights, Real.mul_self_sqrt pos.le, pow_succ _ (R + 1)]
    linarith
  have squares : 2 ^ (R + 1) * √T / 2 ≤ √((∑ i, weight R T i ^ 2) / 3) := by
    have top : T * (2 ^ (R + 1)) ^ 2 ≤ ∑ i, weight R T i ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact le_trans (by simp [weight]) (single_le_sum (fun r _ => by positivity) (mem_univ (Fin.last R)))
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, mul_pow, Real.sq_sqrt pos.le]
    linarith [show (0 : ℝ) ≤ T * (2 ^ (R + 1)) ^ 2 by positivity]
  have bound := squares.trans khintchine
  have sways := pos_of_mul_pos_right (bound.trans_lt' (by positivity)) (sum_nonneg fun i _ => nonneg i)
  have := bound.trans (mul_le_mul_of_nonneg_right sum sways.le)
  rw [div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (a := 2 ^ (R + 1) * √T / 2) (by linarith) (by positivity)

private theorem sway_top_le (t : Fin T) : sway (weight R T) (Fin.last R, t) ≤ 1 / √T := by
  have bound := sway_le (w := weight R T) (j := (Fin.last R, t)) ({Fin.last R} ×ˢ univ) fun i hi => by
    rw [weight, weight, mem_singleton.1 (mem_product.1 hi).1]
  simp only [card_product, card_singleton, card_univ, Fintype.card_fin, one_mul] at bound
  rwa [← Real.sqrt_div_self', le_div_iff₀' (Nat.cast_pos.2 t.pos)]

/-- If all votes are coins, the result follows a voter of the top level with probability `1/2 + Θ(1/√T)`. -/
theorem pr_followsTopVoter (R : ℕ) (t : Fin T) :
    (unif (Fin (R + 1) → Str T)).pr (FollowsTopVoter t) - 1 / 2 ∈ Set.Icc (1 / 8 / √T) (1 / √T) := by
  have same : (unif (Fin (R + 1) → Str T)).pr (FollowsTopVoter t) = 1 / 2 + sway (weight R T) (Fin.last R, t) / 2 := by
    rw [← pr_agree, ← pr_unif_equiv (Equiv.curry (Fin (R + 1)) (Fin T) F2)]
    refine Law.pr_congr _ fun v => iff_congr ?_ Iff.rfl
    have sums : margin (weight R T) v = total (Equiv.curry _ _ _ v) := by
      simp [margin, weight, total, tally, Fintype.sum_prod_type, mul_sum]
    simp [winner, sums]
  have lower := le_sway_top (R := R) t
  have upper := sway_top_le (R := R) t
  have nonneg : 0 ≤ 1 / √(T : ℝ) := by positivity
  rw [same, show 1 / 8 / √(T : ℝ) = 1 / (4 * √T) / 2 by ring]
  constructor <;> linarith

theorem top_level_leans : TopLevelLeans :=
  ⟨1 / 8, by norm_num, fun _ R _ t _ nonzero => by
    have coins := pr_followsTopVoter R t
    rwa [← pr_unif_comp (law_votes nonzero)] at coins⟩

end WeightedVote
