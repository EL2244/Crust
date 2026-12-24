import ApproximateObfuscation.Background.Attackers
import Shared.Complexity.Circuit.Majority
import Shared.Cryptography.OneWay.Counting
import Shared.Cryptography.OneWay.Losses
import Shared.Probability.Concentration.Hoeffding

/-!
# Majority votes

If a trial gets each bit of a string right more often than not, then the bitwise majority of many independent trials is
almost surely the whole string. With the coins of the trials drawn once and for all, this corrects a function.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-- The bitwise majority of some strings. -/
def vote {ι : Type} [Fintype ι] {L : ℕ} (y : ι → Str L) : Str L := fun j => majority fun i => y i j

@[ptime] theorem ptime_vote {α : Type} {e : α → Tree} {m L : α → ℕ} {y : ∀ a, Fin (m a) → Str (L a)} (hm : PTime e m)
    (hL : PTime e L) (hy : PTime e y) : PTime e fun a => vote (y a) := by
  unfold vote majority
  ptime

variable {Ω X : Type} {L m k : ℕ} {γ : ℝ}

/-- Hoeffding's inequality for each of the `L` bits. -/
theorem pr_vote_ne_le (μ : Law Ω) (trial : Ω → Str L) (y : Str L) (hγ : 0 ≤ γ) (enough : k ≤ 2 * m * γ ^ 2)
    (h : ∀ j, 1 / 2 + γ ≤ μ.pr fun ω => trial ω j = y j) :
    ((μ.iid (Fin m)).pr fun ω => vote (fun i => trial (ω i)) ≠ y) ≤ L / 2 ^ k := by
  have bit (j : Fin L) : ((μ.iid (Fin m)).pr fun ω => vote (fun i => trial (ω i)) j ≠ y j) ≤ 1 / 2 ^ k :=
    ((Law.pr_mono _ fun _ wrong => two_mul_card_le_of_majority_ne wrong).trans
      (Law.hoeffding_majority (fun _ : Fin m => μ) (fun _ ω => trial ω j = y j) (fun _ => h j) hγ)).trans
      (exp_neg_le_one_div_two_pow (by simpa using enough))
  refine ((Law.pr_mono _ fun _ => Function.ne_iff.1).trans (Law.pr_exists_le_card_mul_const _ bit)).trans_eq ?_
  rw [Fintype.card_fin, mul_one_div]

/-- The majority of `m` trials with fixed coins errs on hardly any inputs but the `bad` ones, where a trial is unreliable. -/
theorem ex_distance_vote_le [Finite X] [Nonempty X] (μ : Law Ω) (trial : Ω → X → Str L) (f : X → Str L) (bad : X → Prop)
    (hγ : 0 ≤ γ) (enough : k ≤ 2 * m * γ ^ 2) (h : ∀ x, ¬bad x → ∀ j, 1 / 2 + γ ≤ μ.pr fun ω => trial ω x j = f x j) :
    ((μ.iid (Fin m)).ex fun ω => distance (fun x => vote fun i => trial (ω i) x) f) ≤ L / 2 ^ k + (unif X).pr bad :=
  le_trans (Law.ex_comm (μ.iid (Fin m)) (unif X) _).le <| Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _)
    fun x good => pr_vote_ne_le μ (trial · x) (f x) hγ enough (h x good)

end ApproximateObfuscation
