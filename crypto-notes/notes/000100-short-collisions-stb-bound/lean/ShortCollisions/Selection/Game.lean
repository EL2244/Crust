import ShortCollisions.Statements
import ShortCollisions.Runs.Advice
import ShortCollisions.Selection.Functions
import Shared.Cryptography.Ideal.Basic
import Shared.LinearAlgebra.Logb

/-!
# The selection game

The informal selection lemma of the paper's second section, from the general one. With the advice string fixed, the online algorithm
is a selector. Conditioning on a string that is not very rare costs about `S` bits of density.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype Cryptography

namespace Selection
variable {N M S T D : ℕ} [NeZero N] [NeZero M] {L s : ℝ}

theorem le_exp_lg {x : ℝ} (h : 1 ≤ x) : x ≤ exp (lg x) := (le_exp_log x).trans (exp_le_exp.2 (log_le_logb_two h))

/-- The logarithmic factor `lg (4 N M)` is large enough to name an input or a value. -/
theorem sizes (N M : ℕ) [NeZero N] [NeZero M] :
    1 ≤ lg (4 * N * M) ∧ 4 * N ≤ exp (lg (4 * N * M)) ∧ M ≤ exp (lg (4 * N * M)) := by
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_neZero N)
  have hM : (1 : ℝ) ≤ M := Nat.one_le_cast.2 (Nat.pos_of_neZero M)
  have := le_exp_lg (x := 4 * N * M) (by nlinarith)
  exact ⟨exp_le_exp.1 (by nlinarith [exp_one_lt_three]), by nlinarith, by nlinarith⟩

/-- The game for an algorithm without advice, and a dense function. -/
theorem game_without_advice (range : SelectionRange M N S T L) (targets : D ≤ T) {μ : Law (Fin M → Fin N)} (dense : Dense μ s)
    {earlier : QueryAlg (Fin M) (Fin N) Unit} (long : earlier.AtMost (S * T))
    {online : (Fin D → Fin N) → QueryAlg (Fin M) (Fin N) (Fin D)} (short : ∀ y, (online y).AtMost T) :
    (μ.ex fun f => (unif (Fin D → Fin N)).pr fun y => ∃ x ∈ earlier.asked f, f x = y ((online y).run f)) ≤
      2 ^ 59 * L ^ 4 * T * (S + s + L * D) / N := by
  obtain ⟨before, asked⟩ := Strategy.exists_of_atMost long
  choose sel spec using fun y => Strategy.exists_of_atMost ((short y).map some)
  -- Cut the earlier computation into `S` pieces of `T` queries.
  have position {t : ℕ} (lt : t < S * T) : ∃ p : Fin S × Fin T, p.1 * T + p.2 = t :=
    ⟨(⟨t / T, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, ⟨t % T, Nat.mod_lt _ range.time_pos⟩), Nat.div_add_mod' t T⟩
  let offline : Exploration (randomFunction (Fin M) (Fin N)) (Fin S × Fin T) :=
    { rank p := p.1 * T + p.2
      rank_injective := (Exploration.ofRuns (randomFunction (Fin M) (Fin N)) (fun _ : Fin S => before) T).rank_injective
      query f p := before.query f (p.1 * T + p.2)
      adapted f f' p h := Strategy.query_eq (Strategy.view_eq_iff.2 fun t lt => by
        obtain ⟨p', rfl⟩ := position (t := t) (by nlinarith [p.1.2, p.2.2])
        exact h p' lt) le_rfl }
  have bound := offline_preferences_le (ι := Fin D) (H := Fin 0) (L := L) (by simpa using range) (by simpa using targets)
    (by simpa using (exp_pos L).le) offline dense (fun _ => sel) fun _ _ => False
  simp only [count_false, Law.ex_const, mul_zero, add_zero, card_fin] at bound
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_neZero N)
  rw [le_div_iff₀' pos, ← Law.ex_const_mul]
  refine (μ.ex_mono fun f => ?_).trans bound
  simp only [Model.preference, card_fin, mul_left_comm (ind _), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Law.pr_exists_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)) pos.le
  by_cases hx : x ∈ earlier.asked f
  · obtain ⟨t, lt, e⟩ := (asked f).2 x hx
    obtain ⟨p, rfl⟩ := position lt
    rw [ind_of (show offline.Reveals f x from ⟨p, .inl e.symm⟩), one_mul]
    exact Law.pr_mono _ fun y h => ⟨_, (spec y f).1.trans (QueryAlg.run_map _ _), h.2.symm⟩
  · rw [Law.pr_eq_zero _ fun _ h => hx h.1]
    exact mul_nonneg (ind_nonneg _) (Law.pr_nonneg _ _)

/-- A bound that holds for all dense laws survives advice: the rare strings contribute only `δ`. -/
theorem ex_advice_le {Ω Z : Type} [Finite Ω] [Nonempty Ω] [Fintype Z] {μ : Law Ω} (dense : Dense μ s) (advice : Ω → Z)
    {win : Z → Ω → ℝ} (le_one : ∀ z F, win z F ≤ 1) {t b : ℝ} (nonneg : 0 ≤ b)
    (bound : ∀ z ν, Dense ν (s + t) → ν.ex (win z) ≤ b) : (μ.ex fun F => win (advice F) F) ≤ b + card Z * exp (-t) := by
  classical
  rw [← μ.ex_ex_cond advice win, Law.ex_eq_sum_mass]
  refine (Finset.sum_le_sum (g := fun z => (μ.map advice).mass z * b + exp (-t)) fun z _ => ?_).trans
    (by simp [Finset.sum_add_distrib, ← Finset.sum_mul])
  rcases le_total (μ.pr (advice · = z)) (exp (-t)) with rare | likely
  · exact le_add_of_nonneg_of_le (mul_nonneg (Law.mass_nonneg _ _) nonneg)
      ((mul_le_of_le_one_right (Law.mass_nonneg _ _) (Law.ex_le_const _ (le_one z))).trans rare)
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (bound z _ fun φ h => ?_) (Law.mass_nonneg _ _)) (exp_pos _).le
    rw [Law.ex_cond ((exp_pos _).trans_le likely), exp_add, mul_right_comm, ← div_inv_eq_mul _ (exp t), ← exp_neg]
    exact div_le_div₀ (mul_nonneg (exp_pos _).le (Law.ex_nonneg _ _ h))
      ((Law.ex_mono _ fun F => by split_ifs; exacts [le_rfl, h F]).trans (dense φ h)) (exp_pos _) likely

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp n := exp_one_pow n ▸ pow_le_pow_left₀ zero_le_two exp_one_gt_two.le n

end Selection

/-- **The selection lemma, as a game.** -/
theorem selection_lemma : SelectionLemma := by
  refine ⟨2 ^ 61, fun N M S T D s _ _ ⟨_, hS, hD, targets⟩ μ density earlier long => ?_⟩
  obtain ⟨hL, values, inputs⟩ := Selection.sizes N M
  dsimp only
  generalize lg (4 * N * M) = L at *
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_neZero N)
  have hS' : (1 : ℝ) ≤ S := Nat.one_le_cast.2 hS
  have hT : (1 : ℝ) ≤ T := Nat.one_le_cast.2 (hD.trans targets)
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hLD : L ≤ L * D := le_mul_of_one_le_right (by linarith) (Nat.one_le_cast.2 hD)
  have guessing : (S * T / N : ℝ) ≤ L ^ 4 * ((S + s + L * D) * T / N) :=
    le_trans (by gcongr; linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL))
  -- The bound is trivial unless the earlier answers are sparse.
  rcases le_total N (2 ^ 10 * (S * T)) with large | sparse
  · have : (1 / 2 ^ 10 : ℝ) ≤ S * T / N := by
      rw [le_div_iff₀ pos]; linarith [show (N : ℝ) ≤ 2 ^ 10 * (S * T) by exact_mod_cast large]
    exact (Game.advantage_le_one _ _ _).trans (by linarith)
  have dense : Dense μ s := fun φ nonneg => by
    rw [Law.ex_eq_sum, Law.ex_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => (mul_le_mul_of_nonneg_right ((density _).trans
      (mul_le_mul_of_nonneg_right (Selection.two_pow_le_exp s) (Law.pr_nonneg _ _))) (nonneg f)).trans (mul_assoc _ _ _).le
  -- Condition on the advice string, and apply the game without advice.
  refine Game.advantage_le _ (by positivity) fun A => ?_
  refine (Selection.ex_advice_le (t := S + L) dense A.advice (fun _ _ => Law.pr_le_one _ _) (by positivity) fun z ν dense =>
    Selection.game_without_advice (L := L) ⟨hS, hD.trans targets, sparse, by linarith, inputs⟩ targets dense long
      (A.atMost z)).trans ?_
  have rare : card (Fin S → Bool) * exp (-(S + L)) ≤ (S * T / N : ℝ) :=
    calc _ ≤ exp S * exp (-(S + L)) := mul_le_mul_of_nonneg_right (by simpa using Selection.two_pow_le_exp S) (exp_pos _).le
      _ = 1 / exp L := by rw [one_div, ← exp_neg, ← exp_add]; congr 1; ring
      _ ≤ _ := div_le_div₀ (by positivity) (by nlinarith) pos (by linarith)
  have main : 2 ^ 59 * L ^ 4 * T * (S + (s + (S + L)) + L * D) / N ≤ 2 ^ 60 * (L ^ 4 * ((S + s + L * D) * T / N)) :=
    calc _ ≤ 2 ^ 59 * L ^ 4 * T * (2 * (S + s + L * D)) / N := by gcongr _ * ?_ / _; linarith
      _ = _ := by ring
  linarith [show (0 : ℝ) ≤ S * T / N by positivity]

end ShortCollisions
