import Shared.Cryptography.Definitions.Attackers
import Shared.Cryptography.Ideal.Presampling

/-! # Many successive games

Step 2 of Proposition 10.1, for any distribution of an oracle. Suppose that a fixed adversary has a small advantage on
average over the oracle, and that this stays true given any short list τ of queries and answers. Then it has a small
advantage for all but a tiny fraction of the oracles, so tiny that we can afford a union bound over all adversaries. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {Q R : Type} {μ : Law (Q → R)} {real ideal : (Q → R) → Law F2} {T N S b : ℕ} {ε : ℝ}

/-- `G O` is the distribution of the output of an experiment that tosses coins and makes at most T queries to O. -/
def IsExperiment (G : (Q → R) → Law F2) (T : ℕ) : Prop :=
  ∃ (Ω : Type) (coins : Law Ω) (play : Ω → (Q → R) → F2),
    (∀ ω, HasQueries (play ω) T) ∧ ∀ O, G O = coins.map (play · O)

/-- The difference between the probabilities that two experiments accept, for a fixed oracle. -/
def acceptanceGap (real ideal : (Q → R) → Law F2) (O : Q → R) : ℝ := (real O).pr (· = 1) - (ideal O).pr (· = 1)

/-- If one of the two experiments is chosen at random, its output identifies the choice with probability (1 + gap)/2.
Play N such games with the same oracle. The earlier games fix few answers, so it is hard to win them all. -/
theorem winning_all_games (real_asks : IsExperiment real T) (ideal_asks : IsExperiment ideal T)
    (one_game : ∀ τ, τ.length ≤ N * T → Possible μ τ → Close ε ((given μ τ).bind real) ((given μ τ).bind ideal)) :
    (μ.ex fun O => ((1 + acceptanceGap real ideal O) / 2) ^ N) ≤ ((1 + ε) / 2) ^ N := by
  obtain ⟨Ω, coins, play, queries, real_eq⟩ := real_asks
  obtain ⟨Ω', coins', play', queries', ideal_eq⟩ := ideal_asks
  let choice : Law (Ω ⊕ Ω') := (unif Bool).bind fun c => if c then coins.map .inl else coins'.map .inr
  let wins : Ω ⊕ Ω' → (Q → R) → Bool := Sum.elim (fun ω O => play ω O = 1) fun ω O => ¬play' ω O = 1
  have chance (O : Q → R) : (1 + acceptanceGap real ideal O) / 2 = choice.pr (wins · O = true) := by
    simp [choice, wins, acceptanceGap, real_eq, ideal_eq, ex_unif_bool, Law.pr_not]
    ring
  simp only [chance]
  refine ex_pr_pow_le (T := T) (P := N * T) ?_ (fun τ short possible => ?_) (Nat.mul_le_mul_right T (N.sub_le 1))
  · rintro (ω | ω)
    exacts [(queries ω).map fun y => decide (y = 1), (queries' ω).map fun y => decide (¬y = 1)]
  · have close := (one_game τ short possible).pr_le (· = 1)
    simp only [← chance, acceptanceGap, Law.ex_div_const, Law.ex_add, Law.ex_sub, Law.ex_const, Law.pr_bind] at close ⊢
    linarith

/-- So few oracles have a large gap. -/
private theorem pr_gap_large (pos : 0 < S) (real_asks : IsExperiment real T) (ideal_asks : IsExperiment ideal T)
    (one_game : ∀ τ, τ.length ≤ 3 * S * b * T → Possible μ τ →
      Close (1 / (2 * S)) ((given μ τ).bind real) ((given μ τ).bind ideal)) :
    (μ.pr fun O => 1 / S < acceptanceGap real ideal O) ≤ 1 / 2 ^ b := by
  have one_le : (1 : ℝ) ≤ S := Nat.one_le_cast.2 pos
  have nonneg (O : Q → R) : 0 ≤ (1 + acceptanceGap real ideal O) / 2 := by
    rw [acceptanceGap]
    linarith [(real O).pr_nonneg (· = 1), (ideal O).pr_le_one (· = 1)]
  -- An oracle with a large gap makes it 2^b times more likely that all the games are won.
  have doubles : (2 : ℝ) ≤ (1 + 1 / (3 * S)) ^ (3 * S) := by
    have step : (0 : ℝ) ≤ 1 / (3 * S) := by positivity
    exact le_trans (by push_cast; field_simp; norm_num) (one_add_mul_le_pow (by linarith) _)
  have better : (1 + 1 / (3 * S)) * (1 + 1 / (2 * S)) ≤ (1 + 1 / S : ℝ) := by field_simp; nlinarith
  have likely (O : Q → R) (large : 1 / S < acceptanceGap real ideal O) :
      2 ^ b * ((1 + 1 / (2 * S : ℝ)) / 2) ^ (3 * S * b) ≤ ((1 + acceptanceGap real ideal O) / 2) ^ (3 * S * b) :=
    calc _ ≤ ((1 + 1 / (3 * S : ℝ)) ^ (3 * S)) ^ b * ((1 + 1 / (2 * S : ℝ)) / 2) ^ (3 * S * b) := by gcongr
      _ ≤ _ := by rw [← pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  -- Now apply Markov's inequality.
  refine (μ.pr_mono likely).trans ((μ.pr_ge_le (fun O => pow_nonneg (nonneg O) _) (by positivity)).trans ?_)
  rw [div_le_iff₀ (by positivity), ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
  exact winning_all_games real_asks ideal_asks one_game

/-- **Many games.** An advantage of 1/(2S) on average, whichever few answers are fixed, gives an advantage of 1/S for
all but a fraction 2^-b of the oracles. -/
theorem many_games (pos : 0 < S) (real_asks : IsExperiment real T) (ideal_asks : IsExperiment ideal T)
    (one_game : ∀ τ, τ.length ≤ 3 * S * (b + 1) * T → Possible μ τ →
      Close (1 / (2 * S)) ((given μ τ).bind real) ((given μ τ).bind ideal)) :
    (μ.pr fun O => 1 / S < |acceptanceGap real ideal O|) ≤ 1 / 2 ^ b :=
  calc _ ≤ (μ.pr fun O => 1 / S < acceptanceGap real ideal O) + μ.pr fun O => 1 / S < acceptanceGap ideal real O :=
        μ.pr_le_add fun _ large => (lt_abs.1 large).imp_right fun large => large.trans_eq (neg_sub ..)
    _ ≤ 1 / 2 ^ (b + 1) + 1 / 2 ^ (b + 1) := add_le_add (pr_gap_large pos real_asks ideal_asks one_game)
        (pr_gap_large pos ideal_asks real_asks fun τ short possible => (one_game τ short possible).symm)
    _ = 1 / 2 ^ b := by rw [pow_succ]; field_simp; norm_num

end OwnKey
