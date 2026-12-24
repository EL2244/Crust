import WhiteBox.Separation.Break.Tests

/-!
# Scoring an eavesdropper's strategy (Lemma 8.7)

A predictor guesses Bob's bit from the conversation. Under a key, it is charged 1 for a wrong guess, and it is credited 1 if
the test fails, which shows that the key does not fit the program. Its loss is its score under the worst key. So a predictor
with a small loss works against all the keys that agree with the program.

The paper averages the score over a random target. We take the worst target, so that its distribution does not matter.
-/

noncomputable section
namespace WhiteBox.Break
open Complexity Cryptography

abbrev Predictor (p : Params) : Type := Target p → Conversation p → F2

variable {p : Params} {Q R : Type}

/-- The charge for one test, given the access pattern that it returned. -/
def charge (guess : Predictor p) (k : Key p) (i : Target p) : Option (Addresses p) → ℝ
  | none => -1
  | some c => if guess i (conversation k i c) = bobBit k i c then 0 else 1

theorem abs_charge_le (guess : Predictor p) (k : Key p) (i : Target p) (c : Option (Addresses p)) :
    |charge guess k i c| ≤ 1 := by
  cases c <;> simp only [charge] <;> try split_ifs
  all_goals norm_num

/-- Alice sends the addresses of a conversation if and only if her input leads to that conversation. -/
theorem conversation_eq_iff (P : Rounds p) (k : Key p) (i : Target p) (c : Addresses p) (v : Block p) :
    conversation k i (accessPattern P k.1 v) = conversation k i c ↔
      sent P i.table (first i.table (entries k.1 c)) v = first (i.table + 1) c := by
  rw [sent_eq_iff]
  exact ⟨congrArg Prod.fst, fun addresses => Prod.ext addresses
    (Prod.ext (first_eq_iff.2 fun ℓ hℓ => congrArg (k.1 ℓ) (first_eq_iff.1 addresses ℓ (by omega))) rfl)⟩

/-- Given the key, the conversation determines Bob's bit. -/
theorem bobBit_conversation (k : Key p) (i : Target p) (c : Addresses p) :
    bobBit k i (conversation k i c).1 = bobBit k i c := by
  rcases i with ⟨ℓ, j⟩ | j
  exacts [congrArg (k.1 ℓ · j) (first_of_lt (Nat.lt_succ_self _)), rfl]

namespace Instance
variable (I : Instance p Q R) (O : Q → R) (guess : Predictor p)

/-- The expected charge, which the paper calls `val`. -/
def score (k : Key p) (i : Target p) : ℝ := (unif (Block p)).ex fun v => charge guess k i ((I.test k v).run O)

/-- The score under the worst key and target. -/
def loss : ℝ := ⨆ x : Key p × Target p, I.score O guess x.1 x.2

theorem score_le_loss (k : Key p) (i : Target p) : I.score O guess k i ≤ I.loss O guess :=
  Finite.le_ciSup (fun x : Key p × Target p => I.score O guess x.1 x.2) (k, i)

theorem loss_le_iff {ε : ℝ} : I.loss O guess ≤ ε ↔ ∀ k i, I.score O guess k i ≤ ε :=
  ⟨fun h k i => (I.score_le_loss O guess k i).trans h, fun h => ciSup_le fun x => h x.1 x.2⟩

/-- If the rounds are permutations, then the predictor errs little more often than the program does. -/
theorem pr_wrong_le (inverts : ∀ ℓ x, I.inverses O ℓ (I.rounds O ℓ x) = x) (k : Key p) (i : Target p) :
    ((law (accessPattern (I.rounds O) k.1)).pr fun c => guess i (conversation k i c) ≠ bobBit k i c) ≤
      I.loss O guess + 2 * (unif (Block p)).pr fun v => (I.program v).run O ≠ encrypt (I.rounds O) k v := by
  refine le_trans ?_ (add_le_add (I.score_le_loss O guess k i) le_rfl)
  rw [pr_law, Law.pr_eq, Law.pr_eq, score, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun v => ?_
  have checks (ℓ) : I.Checks O k.1 v ℓ := by rw [Checks, state_eq, inverts]
  by_cases right : (I.program v).run O = encrypt (I.rounds O) k v
  · simp [run_test, Passes, checks, right, charge]
  · simp only [run_test, Passes, right, and_false, ite_false, charge, ne_eq, not_false_eq_true, ite_true]
    split_ifs <;> norm_num

/-- A change of the oracle that a random probe rarely notices has little effect on the loss of any predictor. -/
theorem abs_loss_sub_le (O' : Q → R) : |I.loss O guess - I.loss O' guess| ≤
    2 * ((p.L + 2) * (unif (Probe p)).pr fun z => ∃ q ∈ (I.probe z).asked O, O' q ≠ O q) := by
  classical
  have close (k i) : |I.score O guess k i - I.score O' guess k i| ≤
      2 * (unif (Block p)).pr fun v => ∃ q ∈ (I.test k v).asked O, O' q ≠ O q := by
    rw [Law.pr_eq, ← Law.ex_const_mul]
    refine Law.abs_ex_sub_le _ fun v => ?_
    split_ifs with noticed
    · linarith [abs_sub (charge guess k i ((I.test k v).run O)) (charge guess k i ((I.test k v).run O')),
        abs_charge_le guess k i ((I.test k v).run O), abs_charge_le guess k i ((I.test k v).run O')]
    · simp [QueryAlg.run_congr (A := I.test k v) (O := O) (O' := O') (by simpa using noticed)]
  have rare (k) := I.pr_test_asks_le O k fun q => O' q ≠ O q
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, loss_le_iff, loss_le_iff]
  exact ⟨fun k i => by linarith [(abs_le.1 (close k i)).2, rare k, I.score_le_loss O' guess k i],
    fun k i => by linarith [(abs_le.1 (close k i)).1, rare k, I.score_le_loss O guess k i]⟩

/-! ## Imagining Alice -/

/-- Alice's output, given Bob's part of the conversation `τ`. -/
def alice (v : Block p) (i : Target p) (τ : Conversation p) : F2 :=
  aliceBit (I.rounds O) (I.inverses O) v ((I.program v).run O) τ.2.1 τ.2.2 i

/-- The probability that Alice, given Bob's part of `τ` and an oracle drawn from `μ`, sends the addresses of `τ` and outputs
`α`. -/
def likelihood (μ : Law (Q → R)) (i : Target p) (τ : Conversation p) (α : F2) : ℝ :=
  (μ.prod (unif (Block p))).pr fun ω => sent (I.rounds ω.1) i.table τ.2.1 ω.2 = τ.1 ∧ I.alice ω.1 ω.2 i τ = α

/-- The predictor that gives Alice's most likely output. It knows the distribution of the oracle, and makes no queries. -/
def bestGuess (μ : Law (Q → R)) : Predictor p := fun i τ => if I.likelihood μ i τ 0 < I.likelihood μ i τ 1 then 1 else 0

theorem likelihood_le (μ : Law (Q → R)) (i : Target p) (τ : Conversation p) (α : F2) :
    I.likelihood μ i τ α ≤ I.likelihood μ i τ (I.bestGuess μ i τ) := by
  unfold bestGuess
  rcases F2.eq_zero_or_one α with rfl | rfl <;> split_ifs <;> linarith

/-- **Lemma 8.7.** On average over the oracle, this predictor does well under every key: it agrees with Alice at least as
often as Bob does. -/
theorem mean_score_nonpos (μ : Law (Q → R)) (k : Key p) (i : Target p) :
    (μ.ex fun O => I.score O (I.bestGuess μ) k i) ≤ 0 := by
  let ν := μ.prod (unif (Block p))
  let τ (ω : (Q → R) × Block p) := conversation k i (accessPattern (I.rounds ω.1) k.1 ω.2)
  let Agrees (g : Conversation p → F2) (ω : (Q → R) × Block p) : Prop := I.alice ω.1 ω.2 i (τ ω) = g (τ ω)
  have fiber (g : Conversation p → F2) (c : Addresses p) : (ν.pr fun ω => τ ω = conversation k i c ∧ Agrees g ω) =
      I.likelihood μ i (conversation k i c) (g (conversation k i c)) :=
    ν.pr_congr fun ω => (and_congr_right fun h => by simp only [Agrees, h]).trans
      (and_congr_left fun _ => conversation_eq_iff _ k i c _)
  have better : ν.pr (Agrees fun τ => bobBit k i τ.1) ≤ ν.pr (Agrees (I.bestGuess μ i)) := by
    rw [ν.pr_eq_sum_fiber _ τ, ν.pr_eq_sum_fiber (Agrees (I.bestGuess μ i)) τ]
    refine Finset.sum_le_sum fun τ₀ _ => ?_
    by_cases possible : ∃ c, conversation k i c = τ₀
    · obtain ⟨c, rfl⟩ := possible
      rw [fiber fun τ => bobBit k i τ.1, fiber]
      exact I.likelihood_le ..
    · exact (ν.pr_eq_zero fun _ h => possible ⟨_, h.1⟩).trans_le (ν.pr_nonneg _)
  refine le_trans ?_ (sub_nonpos.2 better)
  rw [Law.pr_eq, Law.pr_eq, ← Law.ex_sub, Law.ex_prod]
  refine μ.ex_mono fun O => Law.ex_mono _ fun v => ?_
  by_cases passes : I.Passes O k v
  · have agree : I.alice O v i (τ (O, v)) = bobBit k i (accessPattern (I.rounds O) k.1 v) := by
      rw [alice, passes.2]
      exact aliceBit_eq_bobBit passes.1 i
    simp only [run_test, ite_eq_left passes, charge, Agrees, agree]
    simp only [τ, bobBit_conversation, ite_true, eq_comm (a := bobBit k i _)]
    split_ifs <;> norm_num
  · simp only [run_test, ite_eq_right passes, charge]
    split_ifs <;> norm_num

end Instance
end WhiteBox.Break
