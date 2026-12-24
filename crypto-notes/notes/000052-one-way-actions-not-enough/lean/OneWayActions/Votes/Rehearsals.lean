import OneWayActions.Votes.Conditioning
import OneWayActions.Tables.Unlikely
import OneWayActions.Background.Queries
import OneWayActions.Background.Conditioning
import Shared.Probability.Concentration.Azuma
import Shared.Probability.Concentration.Jensen

/-!
# Many trials on one oracle

Circuits and protocols are chosen after the oracle, so we need failure probabilities that survive a union bound over all of
them. We get these by repeating an experiment many times on the same oracle. If every trial has a low mean score given the
earlier ones, then the total score has a small exponential moment, as in the inequality of Azuma and Hoeffding. The paper
argues in this way twice, under *Advice* in Section 5.3 and for the machine `E` in Section 6.2.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical Real

variable {H : Hashing} {C : Type} (start : List H.Query) (trial : H.History → C → H.Alg ℝ)

/-- Ask the queries `start`, run a trial with each of the listed coins (the last ones first), and return the history. -/
def rehearse : List C → H.Alg H.History
  | [] => askAll start
  | c :: earlier => (rehearse earlier).bind fun h => (trial h c).withTrace.map fun r => h ++ r.2

/-- The sum of the scores of these trials. -/
def totalScore (O : H.Query → Answer) : List C → ℝ
  | [] => 0
  | c :: earlier => totalScore O earlier + (trial ((rehearse start trial earlier).run O) c).run O

/-- The mean score of a trial that follows a random number, less than `k`, of earlier trials. -/
def meanScore (coins : Law C) (k : ℕ) [NeZero k] (O : H.Query → Answer) : ℝ :=
  (unif (Fin k)).ex fun j => (coins.iid (Fin j)).ex fun earlier => coins.ex fun c =>
    (trial ((rehearse start trial (List.ofFn earlier)).run O) c).run O

theorem ex_iid_succ (coins : Law C) (j : ℕ) (φ : List C → ℝ) :
    ((coins.iid (Fin (j + 1))).ex fun c => φ (List.ofFn c)) =
      (coins.iid (Fin j)).ex fun earlier => coins.ex fun c => φ (c :: List.ofFn earlier) := by
  rw [Law.iid, Law.pi_finCons, Law.ex_comm]
  simp [List.ofFn_succ]

theorem ex_totalScore (coins : Law C) (k : ℕ) [NeZero k] (O : H.Query → Answer) :
    ((coins.iid (Fin k)).ex fun c => totalScore start trial O (List.ofFn c)) = k * meanScore start trial coins k O := by
  rw [meanScore, ex_unif, Fintype.card_fin, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne k))]
  clear ‹NeZero k›
  induction k with
  | zero => simp [totalScore]
  | succ k ih =>
    rw [ex_iid_succ, Fin.sum_univ_castSucc]
    simp only [totalScore, Law.ex_add, Law.ex_const, ih]
    rfl

/-! ## The history determines the past -/

theorem agrees_run_rehearse (O : H.Query → Answer) (earlier : List C) : Agrees O ((rehearse start trial earlier).run O) := by
  induction earlier with
  | nil => simp [rehearse, Agrees]
  | cons c earlier ih => simpa [rehearse] using ih

variable {start trial}

theorem rehearse_congr {O O' : H.Query → Answer} {earlier : List C} (h : Agrees O' ((rehearse start trial earlier).run O)) :
    (rehearse start trial earlier).run O' = (rehearse start trial earlier).run O ∧
      totalScore start trial O' earlier = totalScore start trial O earlier := by
  induction earlier with
  | nil => simpa [rehearse, totalScore, Agrees] using h
  | cons c earlier ih =>
    simp only [rehearse, totalScore, QueryAlg.run_bind, QueryAlg.run_map, QueryAlg.run_withTrace, agrees_append] at h ⊢
    have trace := QueryAlg.trace_eq_iff.2 h.2
    simp only [ih h.1, trace, QueryAlg.run_eq_of_trace_eq trace, and_self]

/-- The tables that have the same history after some trials form the classes of a partition. -/
theorem equivalence_same_rehearse (earlier : List C) :
    Equivalence fun F₁ F : Table H.Query => ((rehearse start trial earlier).run (oracle F₁)).Same F₁ F :=
  have past {F₁ F : Table H.Query} (same : ((rehearse start trial earlier).run (oracle F₁)).Same F₁ F) :=
    (rehearse_congr (same.agrees (agrees_run_rehearse start trial _ earlier))).1
  ⟨fun _ => .refl _ _, fun same => past same ▸ same.symm, fun same same' => same.trans (past same ▸ same')⟩

/-! ## The exponential moment -/

variable {coins : Law C} {V : Finset H.Query} {a l : ℝ} {F₀ : Table H.Query}

/-- Given the history, the earlier scores are fixed, and Hoeffding's lemma applies to the next one. -/
theorem ex_exp_given_le (nonneg : 0 ≤ l) (proper : F₀.Proper) {earlier : List C} {h : H.History}
    (history : (rehearse start trial earlier).run (oracle F₀) = h)
    (bounded : ∀ c O, 0 ≤ (trial h c).run O ∧ (trial h c).run O ≤ 1)
    (low : ((h.given V F₀).ex fun F => coins.ex fun c => (trial h c).run (oracle F)) ≤ a) :
    ((h.given V F₀).ex fun F => coins.ex fun c => exp (l * totalScore start trial (oracle F) (c :: earlier))) ≤
      exp (l * totalScore start trial (oracle F₀) earlier) * exp (l * a + l ^ 2) := by
  let μ := (h.given V F₀).prod coins
  let score (x : Table H.Query × C) := (trial h x.2).run (oracle x.1)
  have mean : l * μ.ex score ≤ l * a := mul_le_mul_of_nonneg_left low nonneg
  have hoeffding : (μ.ex fun x => exp (l * score x)) ≤ exp (l * a + l ^ 2) :=
    ((Law.subGaussian_of_bounded (μ := μ) (X := score) fun x _ => bounded _ _).ex_exp_le l).trans
      (exp_le_exp.2 (by linarith [sq_nonneg l]))
  calc _ = exp (l * totalScore start trial (oracle F₀) earlier) * μ.ex fun x => exp (l * score x) := by
        rw [← Law.ex_const_mul, Law.ex_prod]
        refine Law.ex_congr_support _ fun F mem => Law.ex_congr _ fun c => ?_
        obtain ⟨-, -, agrees⟩ := History.of_mem_given proper (history ▸ agrees_run_rehearse start trial _ earlier) mem
        obtain ⟨sameHistory, sameScore⟩ := rehearse_congr (history.symm ▸ agrees)
        rw [totalScore, sameScore, sameHistory, history, mul_add, exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left hoeffding (exp_pos _).le

/-- So one more trial multiplies the exponential moment by a small factor. -/
theorem ex_exp_trial_le (nonneg : 0 ≤ l) (proper : F₀.Proper) (earlier : List C)
    (bounded : ∀ h c O, 0 ≤ (trial h c).run O ∧ (trial h c).run O ≤ 1)
    (step : ∀ F₁ : Table H.Query, F₁.Proper → ∀ h, h = (rehearse start trial earlier).run (oracle F₁) →
      ((h.given V F₁).ex fun F => coins.ex fun c => (trial h c).run (oracle F)) ≤ a) :
    (((redraw V F₀).cond Table.Proper).ex fun F =>
      coins.ex fun c => exp (l * totalScore start trial (oracle F) (c :: earlier))) ≤
    (((redraw V F₀).cond Table.Proper).ex fun F => exp (l * totalScore start trial (oracle F) earlier)) *
      exp (l * a + l ^ 2) := by
  -- Condition on the history of a table `F₁`.
  rw [← ex_ex_cond_class _ (equivalence_same_rehearse (start := start) (trial := trial) earlier), ← Law.ex_mul_const]
  refine Law.ex_mono_support _ fun F₁ mem => ?_
  obtain ⟨mem, proper₁⟩ := (Law.mem_support_cond (proper.valid.pr_pos proper)).1 mem
  rw [← redraw_congr (mem_support_redraw.1 mem).2, Law.cond_cond (proper₁.valid.pr_pos ⟨proper₁, .refl _ _⟩)]
  exact ex_exp_given_le nonneg proper₁ rfl (bounded _) (step F₁ proper₁ _ rfl)

/-- The exponential moment of the total score of `k` trials, over their coins and a random proper table. -/
theorem ex_exp_totalScore_le (nonneg : 0 ≤ l) (proper : F₀.Proper) {k : ℕ}
    (bounded : ∀ h c O, 0 ≤ (trial h c).run O ∧ (trial h c).run O ≤ 1)
    (step : ∀ F₁ : Table H.Query, F₁.Proper → ∀ earlier : List C, earlier.length < k →
      ∀ h, h = (rehearse start trial earlier).run (oracle F₁) →
        ((h.given V F₁).ex fun F => coins.ex fun c => (trial h c).run (oracle F)) ≤ a) :
    ((coins.iid (Fin k)).ex fun c => ((redraw V F₀).cond Table.Proper).ex fun F =>
      exp (l * totalScore start trial (oracle F) (List.ofFn c))) ≤ exp (k * (l * a + l ^ 2)) := by
  induction k with
  | zero => simp [totalScore]
  | succ k ih =>
    have before := ih fun F₁ proper₁ earlier few => step F₁ proper₁ earlier (Nat.lt_succ_of_lt few)
    rw [ex_iid_succ coins k fun c => Law.ex _ fun F => exp (l * totalScore start trial (oracle F) c), Nat.cast_succ,
      add_mul _ 1, one_mul, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right before (exp_pos _).le)
    rw [← Law.ex_mul_const]
    exact Law.ex_mono _ fun c => (Law.ex_comm _ _ _).trans_le <|
      ex_exp_trial_le nonneg proper _ bounded fun F₁ proper₁ => step F₁ proper₁ _ (by simp)

variable (start trial)

theorem dependsFinitely_meanScore (coins : Law C) (k : ℕ) [NeZero k] :
    DependsFinitely fun F => meanScore start trial coins k (oracle F) :=
  .ex _ fun j => .ex _ fun earlier => .ex _ fun c => by
    simpa using dependsFinitely_run ((rehearse start trial (List.ofFn earlier)).bind (trial · c))

/-- **From one trial to almost every oracle.** Let each trial have a score between 0 and 1, with mean at most `a` given any
history that can precede it. Then an oracle for which the mean score reaches `a + ε` is exponentially unlikely. -/
theorem unlikely_meanScore (coins : Law C) (k : ℕ) [NeZero k] (V : Finset H.Query) {a ε : ℝ} (pos : 0 < ε) {t : ℕ}
    (many : 4 * t ≤ k * ε ^ 2) (bounded : ∀ h c O, 0 ≤ (trial h c).run O ∧ (trial h c).run O ≤ 1)
    (step : ∀ F₀ : Table H.Query, F₀.Proper → ∀ earlier : List C, earlier.length < k →
      ∀ h, h = (rehearse start trial earlier).run (oracle F₀) →
        ((h.given V F₀).ex fun F => coins.ex fun c => (trial h c).run (oracle F)) ≤ a) :
    Unlikely (fun F => a + ε ≤ meanScore start trial coins k (oracle F)) (1 / 2 ^ t) := by
  refine ⟨_, V, fun _ _ => id, fun F proper high => ?_, by positivity, fun F₀ proper => ?_⟩
  · obtain ⟨K, same⟩ := dependsFinitely_meanScore start trial coins k F proper.valid
    exact ⟨K, fun F' proper' agree => high.trans (same F' proper'.valid agree).ge⟩
  let μ := (redraw V F₀).cond Table.Proper
  have moment := ex_exp_totalScore_le (l := ε / 2) (by positivity) proper bounded step
  -- Markov's inequality for the table, and Jensen's for the coins.
  calc _ ≤ μ.pr fun F => a + ε ≤ meanScore start trial coins k (oracle F) :=
        (Law.pr_mul_pr_cond _ _ _).ge.trans (mul_le_of_le_one_left (Law.pr_nonneg _ _) (Law.pr_le_one _ _))
    _ ≤ μ.pr fun F => exp (ε / 2 * (k * (a + ε))) ≤
          (coins.iid (Fin k)).ex fun c => exp (ε / 2 * totalScore start trial (oracle F) (List.ofFn c)) :=
        μ.pr_mono fun F high => le_trans (by rw [Law.ex_const_mul, ex_totalScore]; gcongr) (Law.jensen_exp _ _)
    _ ≤ exp (k * (ε / 2 * a + (ε / 2) ^ 2)) / exp (ε / 2 * (k * (a + ε))) :=
        (μ.pr_ge_le (fun _ => Law.ex_nonneg _ _ fun _ => (exp_pos _).le) (exp_pos _)).trans
          (div_le_div_of_nonneg_right ((Law.ex_comm _ _ _).trans_le moment) (exp_pos _).le)
    _ ≤ 1 / exp 1 ^ t := by
        rw [← exp_sub, ← exp_nat_mul, one_div, ← exp_neg]
        exact exp_le_exp.2 (by linarith)
    _ ≤ 1 / 2 ^ t := by gcongr; linarith [add_one_le_exp 1]

end OneWayActions.Hashing
