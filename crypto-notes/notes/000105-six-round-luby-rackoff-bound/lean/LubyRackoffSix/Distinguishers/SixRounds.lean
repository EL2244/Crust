import LubyRackoffSix.Sanity
import LubyRackoffSix.Statements
import LubyRackoffSix.Distinguishers.Ratio
import LubyRackoffSix.Distinguishers.TypicalTranscripts
import Shared.LinearAlgebra.Estimates

/-!
# Proof of Theorem 1.1

The users are independent, so the fractions by which their transcripts fall short in the real world add up. By Theorem 5.2 each
fraction is small unless the transcript has many alike pairs, and in the ideal world it has few. The expectation method then
bounds the advantage.
-/

noncomputable section
namespace LubyRackoffSix
open Finset Function Cryptography

variable {G H U A : Type}

private theorem one_sub_sum_le_prod {ratio loss : U → ℝ} (ratio_nonneg : ∀ u, 0 ≤ ratio u) (loss_nonneg : ∀ u, 0 ≤ loss u)
    (h : ∀ u, 1 - loss u ≤ ratio u) (s : Finset U) : 1 - ∑ u ∈ s, loss u ≤ ∏ u ∈ s, ratio u :=
  calc 1 - ∑ u ∈ s, loss u ≤ 1 - ∑ u ∈ s, min 1 (loss u) := by gcongr; exact min_le_right _ _
    _ ≤ ∏ u ∈ s, (1 - min 1 (loss u)) :=
      Real.one_sub_sum_le_prod_one_sub s (fun u _ => le_min zero_le_one (loss_nonneg u)) fun _ _ => min_le_left _ _
    _ ≤ ∏ u ∈ s, ratio u := prod_le_prod₀ (by simp) fun u _ => by grind [h u, ratio_nonneg u]

section
variable [Fintype U] [DecidableEq U]

theorem pr_agrees_multiUserOracle (μ : Law (A ≃ A)) (τ : List ((U × Bool × A) × A)) :
    (multiUserOracle U μ).pr (Agrees · τ) = ∏ user, (twoWayOracle μ).pr (Agrees · (atKey user τ)) := by
  simp only [multiUserOracle, twoWayOracle, Law.pr_map, agrees_cipher]
  exact Law.pr_pi_forall _ fun user π => Agrees (bothWays π) (atKey user τ)

/-- **The expectation method for many users.** If no attainable transcript of one user loses more than the fraction `loss` of its
probability, then the advantage is at most the sum over the users of the mean loss. -/
theorem advantage_multiUser_le [Fintype A] [DecidableEq A] {μ : Law (A ≃ A)} {qmax : ℕ} {loss : List ((Bool × A) × A) → ℝ}
    (nonneg : ∀ τ, 0 ≤ loss τ)
    (ratio : ∀ τ, Possible (idealPermutation A) τ → τ.length ≤ qmax → 1 - loss τ ≤ relativeProb μ (inputsOf τ) (outputsOf τ))
    {D : QueryAlg (U × Bool × A) A Bool} (hD : ∀ user, AsksUserAtMost D user qmax) :
    D.advantage (multiUserOracle U μ) (idealCipher U A) ≤
      ∑ user, (idealCipher U A).ex fun O => loss (atKey user (D.trace O)) := by
  rw [← Law.ex_sum]
  refine D.expectation_method _ _ (fun τ => ∑ user, loss (atKey user τ)) (fun _ => sum_nonneg fun _ _ => nonneg _) ?_
  rintro O hO _ rfl
  have attainable (user : U) := (given_idealCipher ⟨O, hO, D.agrees_trace O⟩ user).1
  rw [pr_agrees_multiUserOracle, prod_congr rfl fun user _ => pr_agrees_twoWayOracle μ (attainable user), prod_mul_distrib,
    ← pr_agrees_idealCipher]
  exact mul_le_mul_of_nonneg_right (one_sub_sum_le_prod (fun _ => relativeProb_nonneg _ _ _) (fun _ => nonneg _)
    (fun user => ratio _ (attainable user) ((hD user).length_le O)) univ) (Law.pr_nonneg _ _)

end

section
variable [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] {qmax : ℕ}

/-- A bound on the fraction by which six rounds fall short on the transcript of one user. -/
def userLoss (qmax : ℕ) (τ : List ((Bool × G × H) × G × H)) : ℝ :=
  96.5 * qmax / halfSize G H ^ 2 * τ.length + 1 / 288 / halfSize G H * chanceAgreements τ

theorem one_sub_userLoss_le (few : 24 * qmax ≤ halfSize G H) (τ : List ((Bool × G × H) × G × H))
    (attainable : Possible (idealPermutation (G × H)) τ) (short : τ.length ≤ qmax) :
    1 - userLoss qmax τ ≤ relativeProb (Ψ₆ G H) (inputsOf τ) (outputsOf τ) := by
  have known := card_known_le_length τ
  have pos : (0 : ℝ) < halfSize G H := Nat.cast_pos.2 halfSize_pos
  have alike : alikePairs (inputsOf τ) (outputsOf τ) ≤ chanceAgreements τ :=
    (add_comm _ _).trans_le (add_le_add (min_le_left _ _) (min_le_right _ _))
  obtain ⟨inputs, outputs⟩ := injective_of_attainable attainable
  refine le_trans ?_ (relativeProb_six_ge (by omega) inputs outputs)
  generalize Fintype.card (knownPairs τ) = q at *
  have main : (q / halfSize G H : ℝ) ^ 2 ≤ qmax * τ.length / halfSize G H ^ 2 := by
    rw [div_pow, sq (q : ℝ)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (known.trans short) known) (sq_nonneg _)
  have sparse : (q / halfSize G H : ℝ) ^ 2 ≤ (1 / 24) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ pos (by norm_num)).2 ?_) 2
    exact_mod_cast (by omega : q * 24 ≤ 1 * halfSize G H)
  rw [userLoss, sub_sub]
  refine sub_le_sub_left (add_le_add ?_ ?_) 1
  · exact (mul_le_mul_of_nonneg_left main (by norm_num)).trans_eq (by ring)
  · exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) pos.le) (Nat.cast_le.2 alike) (Nat.cast_nonneg _) (by positivity)

theorem ex_userLoss_le [Finite U] [DecidableEq U] (few : 24 * qmax ≤ halfSize G H)
    {D : QueryAlg (U × Bool × G × H) (G × H) Bool} {user : U} (hD : AsksUserAtMost D user qmax) :
    ((idealCipher U (G × H)).ex fun O => userLoss qmax (atKey user (D.trace O))) ≤
      100 * qmax / halfSize G H ^ 2 * (idealCipher U (G × H)).ex fun O => (atKey user (D.trace O)).length := by
  have typical := ex_chanceAgreements_le few hD
  have nonneg := (idealCipher U (G × H)).ex_nonneg (fun O => (atKey user (D.trace O)).length) fun _ => Nat.cast_nonneg _
  simp only [userLoss, Law.ex_add, Law.ex_const_mul]
  generalize (idealCipher U (G × H)).ex (fun O => (atKey user (D.trace O)).length) = queries at *
  calc _ ≤ 96.5 * qmax / halfSize G H ^ 2 * queries + 1 / 288 / halfSize G H * (8 * qmax / halfSize G H * queries) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left typical (by positivity))
    _ = (96.5 + 1 / 36) * (qmax / halfSize G H ^ 2 * queries) := by ring
    _ ≤ 100 * (qmax / halfSize G H ^ 2 * queries) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end

/-- **Theorem 1.1, with many users.** -/
theorem six_rounds_multi_user : SixRoundsMultiUser := by
  intro G H U _ _ _ _ _ _ q qmax few D total perUser
  classical
  have queries : (∑ user, (idealCipher U (G × H)).ex fun O => (atKey user (D.trace O)).length) ≤ q := by
    rw [← Law.ex_sum]
    exact Law.ex_le_const _ fun O => by exact_mod_cast (sum_length_atKey _).trans_le (total.length_trace_le O)
  calc D.advantage (multiUserOracle U (Ψ₆ G H)) (idealCipher U (G × H))
      ≤ ∑ user, (idealCipher U (G × H)).ex fun O => userLoss qmax (atKey user (D.trace O)) :=
        advantage_multiUser_le (fun τ => by unfold userLoss; positivity) (one_sub_userLoss_le few) perUser
    _ ≤ ∑ user, 100 * qmax / halfSize G H ^ 2 * (idealCipher U (G × H)).ex fun O => (atKey user (D.trace O)).length :=
        sum_le_sum fun user _ => ex_userLoss_le few (perUser user)
    _ ≤ 100 * qmax / halfSize G H ^ 2 * q := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left queries (by positivity)
    _ = 100 * q * qmax / halfSize G H ^ 2 := by ring

/-- **Theorem 1.1** is the case of one user. -/
theorem six_rounds : SixRounds := by
  intro G H _ _ _ _ q few
  have oneUser : QueryIndist (q * 1) (100 * q ^ 2 / halfSize G H ^ 2)
      (multiUserOracle Unit (Ψ₆ G H)) (idealCipher Unit (G × H)) := by
    rw [mul_one]
    exact fun D hD =>
      (six_rounds_multi_user G H Unit q q few D hD fun _ => QueryAlg.atMost_iff_costsAtMost.1 hD).trans_eq (by ring)
  have forget (μ : Law (G × H ≃ G × H)) : ((multiUserOracle Unit μ).map fun O query => O ((), query)) = twoWayOracle μ :=
    congrArg twoWayOracle (Law.pi_map_apply (fun _ : Unit => μ) ())
  have h := oneUser.map (C := fun O query => O ((), query)) fun query => .query ((), query)
  rwa [← multiUserOracle_unif, forget, forget] at h

end LubyRackoffSix
