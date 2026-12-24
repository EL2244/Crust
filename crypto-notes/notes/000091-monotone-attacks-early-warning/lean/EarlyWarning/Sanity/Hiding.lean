import EarlyWarning.Hybrid
import EarlyWarning.Sanity.Decoders
import EarlyWarning.Security.Recovery

/-! # What the tests do not have to detect, and what they miss (Section 2.3) -/

noncomputable section
namespace EarlyWarning
open Limit Matrix

theorem prange_is_within_baseline : PrangeIsWithinBaseline := fun coins => by
  have within := ((merge_trees_are_within_baseline _ coins prange 40.5).1
    ((prange_isMergeTreeDecoder coins).mono (by decide) (by numerical))).2
  refine ⟨within, fun strong => ?_⟩
  have : (0.97 : ℝ) ≤ 1 / 2 ^ 20 :=
    le_trans ((warns_at_178 _ coins).2 prange strong) ((warns_at_178 _ coins).1.2 prange within)
  norm_num at this

open Classical in
/-- Solve every instance, but answer only if the coins are the password. -/
def withPassword : Decoder (Fin 100 → Bool) := fun x => if x.2.2 = fun _ => true then finding (fun _ => True) x else none

theorem pr_password : (unif (Fin 100 → Bool)).pr (· = fun _ => true) = 1 / 2 ^ 100 := by
  rw [pr_unif_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem luck_in_the_coins_hides : LuckInTheCoinsHides := by
  classical
  refine ⟨withPassword, ?_, (Tests.mainPlan_works.test _).quiet _ fun v hv => ?_⟩
  · have := Problem.isMonotone_of_good (P := decoding (unif (Fin 100 → Bool))) (A := withPassword) (s := 0) (a := 101) (d := 1)
      (fun ρ => UniquelyDecodable ρ.1 ∧ ρ.2 = fun _ => true) (fun _ => {x | x.length ≤ t})
      (fun _ x hx y hy => le_trans (hy.elim (·.length_eq.le) (·.length_le)) hx)
      (fun _ => Law.pr_eq_one_iff.2 fun x hx => (mem_support_randomList.1 hx).le)
      (fun ρ hρ x hx => (ite_eq_left hρ.2).trans
        (finding_eq_some.2 ⟨hρ.1.leftInvOn_invFunOn ((hammingNorm_errorVector_le x).trans hx), trivial⟩))
      (by rw [neg_zero, Real.rpow_zero]) ?_
    · rwa [zero_add] at this
    refine le_trans ?_ (randomCode.pr_prod_and (unif (Fin 100 → Bool)) UniquelyDecodable (· = fun _ => true)).ge
    rw [pr_password]
    exact le_trans (by numerical) (mul_le_mul_of_nonneg_right pr_uniquelyDecodable (by positivity))
  · rw [success_decoding]
    refine Law.ex_le_const _ fun H => le_trans (Law.ex_mono _ (ψ := fun c => if c = fun _ => true then 1 else 0) fun c => ?_) ?_
    · split_ifs with h
      · exact Law.pr_le_one _ _
      · exact (Law.pr_eq_zero _ fun e found => by simp [withPassword, h] at found).le
    · rw [← Law.pr_eq, pr_password]
      calc (1 / 2 ^ 100 : ℝ) ≤ 2 ^ (40.5 - (122 : ℕ) : ℝ) := by numerical
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_left (Nat.cast_le.2 hv) _)

/-- The decoder answers only if the error vector has more than 122 nonzero entries. -/
theorem harmful_removal_hides : HarmfulRemovalHides := fun Coins coins => by
  classical
  refine ⟨finding fun e => ¬hammingNorm e ≤ 122, ?_, (Tests.mainPlan_works.test _).quiet _ fun v hv => ?_⟩
  · have light : ((χ t).pr fun e => hammingNorm e ≤ 122) ≤ 1 / 2 ^ 100 :=
      calc _ ≤ ((χ t).ex fun e => (1 / 4) ^ hammingNorm e) / (1 / 4) ^ 122 :=
            (Law.pr_mono _ fun e h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans
              (Law.pr_ge_le _ (fun _ => pow_nonneg (by norm_num) _) (by positivity))
        _ ≤ ((1 + 4 * ((384 : ℕ) + 1) / 65536) / 4) ^ t / (1 / 4) ^ 122 := by grw [ex_quarter_pow_weight_le t_eq.le]
        _ ≤ _ := by rw [t_eq]; numerical
    have heavy : 1 - 1 / 2 ^ 100 ≤ (χ t).pr fun e => ¬hammingNorm e ≤ 122 := by
      rw [Law.pr_not]
      linarith
    rw [success_decoding]
    refine le_trans ?_ (Law.ex_mono _ (φ := fun H => if UniquelyDecodable H then 1 - 1 / 2 ^ 100 else 0) fun H => ?_)
    · rw [Law.ex_ite, mul_zero, add_zero]
      exact le_trans (by numerical) (mul_le_mul_of_nonneg_right pr_uniquelyDecodable (by norm_num))
    · refine Law.const_le_ex _ fun c => ?_
      split_ifs with unique
      · exact heavy.trans (Law.pr_mono_support _ fun e he h =>
          finding_eq_some.2 ⟨unique.leftInvOn_invFunOn (hammingNorm_le_of_mem_support he), h⟩)
      · exact Law.pr_nonneg _ _
  · refine (success_finding_le v).trans (le_trans (Law.pr_eq_zero_iff.2 fun e he h => ?_).le (Real.rpow_pos_of_pos two_pos _).le)
    exact h ((hammingNorm_le_of_mem_support he).trans hv)

theorem recovery_is_hard : RecoveryIsHard := fun ops hard Coins coins A T long time => by
  obtain ⟨B, samples, few, finds⟩ := exists_finder time t
  have := Finder.finds_le hard samples (fun X b body => (few X b body).trans (by linarith)) (by linarith)
  norm_num at long this ⊢
  linarith

end EarlyWarning
