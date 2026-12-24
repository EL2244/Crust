import OneKey.Game.Martingale

/-!
# Predictions that are fixed in advance

Each key `k` predicts that a query in `L k` will be answered in `R k`. We listen to a key only if `R k` has at most `θR`
members, and only for the first `θL` queries in `L k`. At most `N θL θR` predictions are then made in all, each before its
answer, so about `θL θR` come true. If no answer counts more than `θ` times, the tail is exponential in units of `θ`.
-/

noncomputable section
namespace OneKey.Events
open Cryptography Finset Real

variable {ι K X α : Type} [DecidableEq ι] [DecidableEq X] (σ : Letter ι)

/-- The number of queries to `σ` in the set `T`. -/
def visits (T : Finset X) (h : History ι X) : ℕ := h.countP fun s => s.letter = σ ∧ s.query ∈ T

theorem visits_cons (T : Finset X) (s : Step ι X) (past : History ι X) :
    visits σ T (s :: past) = visits σ T past + if s.letter = σ ∧ s.query ∈ T then 1 else 0 := by
  simp [visits, List.countP_cons]

theorem visits_le (T : Finset X) {h : History ι X} (new : Irredundant h) : visits σ T h ≤ #{e ∈ table h σ | e.1 ∈ T} := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons s past ih =>
    have sub : {e ∈ table past σ | e.1 ∈ T} ⊆ {e ∈ table (s :: past) σ | e.1 ∈ T} :=
      filter_subset_filter _ (table_mono (List.subset_cons_self s past))
    rw [visits_cons]
    split_ifs with here
    · obtain ⟨rfl, inside⟩ := here
      refine (ih new.2).trans_lt (card_lt_card ((ssubset_iff_of_subset sub).2 ⟨(s.query, s.answer), ?_, fun old => ?_⟩))
      · exact mem_filter.2 ⟨mem_table.2 (.inl List.mem_cons_self), inside⟩
      · exact new.1 (mem_inputs.2 ⟨_, (mem_filter.1 old).1⟩)
    · exact (ih new.2).trans (card_le_card sub)

theorem forward_cons (s : Step ι X) (past : History ι X) :
    forward (s :: past) σ = if s.letter = σ then insert (s.query, s.answer) (forward past σ) else forward past σ := by
  rw [forward, List.toFinset_cons, filter_insert]
  split_ifs
  exacts [image_insert _ _ _, rfl]

variable [Fintype K] (L R : K → Finset X) (θL θR θ : ℕ)

/-- The number of true predictions, at most `θ` for each answer, by the keys that turn out to have made few predictions. -/
def foretold (h : History ι X) : ℕ :=
  ∑ e ∈ forward h σ, min θ #{k | (e.1 ∈ L k ∧ e.2 ∈ R k) ∧ #{e' ∈ table h σ | e'.1 ∈ L k} ≤ θL ∧ #(R k) ≤ θR}

/-- The key `k` predicts the step `s`, and has not yet made too many predictions. -/
abbrev Heard (past : History ι X) (s : Step ι X) (k : K) : Prop :=
  ((s.letter = σ ∧ s.query ∈ L k) ∧ visits σ (L k) past < θL ∧ #(R k) ≤ θR) ∧ s.answer ∈ R k

/-- The score of a step. Unlike `foretold`, it depends only on the past. -/
def score (past : History ι X) (s : Step ι X) : ℝ := (min θ #{k | Heard σ L R θL θR past s k} : ℕ) / θ

/-- A key that ends with few predictions was heard every time. -/
theorem foretold_le_score {h : History ι X} (new : Irredundant h) :
    foretold σ L R θL θR θ h / θ ≤ sumAlong (score σ L R θL θR θ) h := by
  suffices ∀ (modest : K → Prop) [DecidablePred modest], (∀ k, modest k → visits σ (L k) h ≤ θL ∧ #(R k) ≤ θR) →
      (∑ e ∈ forward h σ, min θ #{k | (e.1 ∈ L k ∧ e.2 ∈ R k) ∧ modest k} : ℕ) / θ ≤ sumAlong (score σ L R θL θR θ) h from
    this _ fun k hk => ⟨(visits_le σ (L k) new).trans hk.1, hk.2⟩
  clear new
  intro modest _ few
  induction h with
  | nil => simp [forward, sumAlong]
  | cons s past ih =>
    simp only [visits_cons] at few
    refine le_trans ?_ (add_le_add le_rfl (ih fun k hk => ⟨(Nat.le_add_right _ _).trans (few k hk).1, (few k hk).2⟩))
    rw [score, ← add_div, ← Nat.cast_add, forward_cons]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) θ.cast_nonneg
    split_ifs with same
    · rw [insert_eq]
      refine ((Nat.le_add_right _ _).trans_eq sum_union_inter).trans (Nat.add_le_add_right ?_ _)
      rw [sum_singleton]
      refine min_le_min le_rfl (card_le_card fun k hk => ?_)
      obtain ⟨⟨query, answer⟩, hk⟩ := (mem_filter.1 hk).2
      have := few k hk
      rw [ite_eq_left ⟨same, query⟩] at this
      exact mem_filter.2 ⟨mem_univ k, ⟨⟨same, query⟩, this⟩, answer⟩
    · exact Nat.le_add_left _ _

variable [Fintype X]

/-- Each key is heard for at most `θL` queries and `θR` answers to each. -/
theorem sum_score_le (h : History ι X) :
    sumAlong (fun past s => ∑ y, score σ L R θL θR θ past ⟨s.letter, s.query, y⟩) h ≤
      (∑ k, min θL (visits σ (L k) h) * θR : ℕ) / θ := by
  induction h with
  | nil => exact div_nonneg (Nat.cast_nonneg _) θ.cast_nonneg
  | cons s past ih =>
    refine (add_le_add le_rfl ih).trans ?_
    simp only [score, ← sum_div, ← add_div, ← Nat.cast_sum, ← Nat.cast_add]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) θ.cast_nonneg
    refine (Nat.add_le_add_right (sum_le_sum fun y _ => (min_le_right _ _).trans_eq (card_filter _ _)) _).trans ?_
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [visits_cons]
    by_cases heard : (s.letter = σ ∧ s.query ∈ L k) ∧ visits σ (L k) past < θL ∧ #(R k) ≤ θR
    · have answers : (∑ y, if Heard σ L R θL θR past ⟨s.letter, s.query, y⟩ k then 1 else 0) = #(R k) := by
        simp [Heard, heard]
      rw [answers, ite_eq_left heard.1, min_eq_right heard.2.1.le, min_eq_right (Nat.succ_le_of_lt heard.2.1), Nat.succ_mul]
      omega
    · rw [sum_eq_zero fun y _ => ite_eq_right fun a => heard a.1, zero_add]
      exact Nat.mul_le_mul_right _ (min_le_min le_rfl (Nat.le_add_right _ _))

/-- Beyond what chance explains, each further `θ` true predictions halve the probability. -/
theorem pr_foretold [Fintype ι] {D : QueryAlg (ι × Bool × X) X α} {budget : ι → ℕ} (hD : Within D budget)
    (pos : 0 < Fintype.card X) (few : 4 * budget σ.1 ≤ Fintype.card X) (hK : Fintype.card K ≤ Fintype.card X)
    (hθ : 1 ≤ θ) (z : ℕ) :
    ((unif (World ι X)).pr fun ω => 2 * θL * θR + z * θ < foretold σ L R θL θR θ (history D ω)) ≤ 1 / 2 ^ z := by
  have hθ : (0 : ℝ) < θ := Nat.cast_pos.2 hθ
  have pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 pos
  have few : (4 : ℝ) * budget σ.1 ≤ Fintype.card X := by exact_mod_cast few
  have log_two : 2 / 3 ≤ log 2 := by linarith [log_two_gt_d9]
  have moment := ex_exp_score_le_one hD {σ.1} (score σ L R θL θR θ)
    (fun past s other => by simp [score, Heard, show s.letter ≠ σ from fun eq => other (by simp [eq])])
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) hθ.le) (fun _ _ => (div_le_one hθ).2 (Nat.cast_le.2 (min_le_left _ _)))
    (N' := 3 * Fintype.card X / 4) (t := log 2) (by positivity) (by simp only [mem_singleton, forall_eq]; linarith)
    (by linarith)
  refine le_trans (Law.pr_mono _ fun ω many => ?_) ((Law.pr_ge_le _ (fun _ => (exp_pos _).le) (pow_pos two_pos z)).trans
    (div_le_div_of_nonneg_right moment (by positivity)))
  have gained : 2 * (θL * θR / θ) + z ≤ sumAlong (score σ L R θL θR θ) (history D ω) := by
    refine le_trans ?_ (foretold_le_score σ L R θL θR θ (irredundant_history D ω))
    rw [le_div_iff₀ hθ, add_mul, mul_assoc, div_mul_cancel₀ _ hθ.ne', ← mul_assoc]
    exact_mod_cast many.le
  have made : ∑ k, min θL (visits σ (L k) (history D ω)) * θR ≤ Fintype.card X * (θL * θR) :=
    (sum_le_card_nsmul _ _ _ fun k _ => Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.mul_le_mul_right _ hK)
  have chance := mul_le_mul_of_nonneg_left ((sum_score_le σ L R θL θR θ (history D ω)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.2 made) hθ.le)) (show (0 : ℝ) ≤ 1 / (3 * Fintype.card X / 4) by positivity)
  rw [show 1 / (3 * Fintype.card X / 4) * ((Fintype.card X * (θL * θR) : ℕ) / θ : ℝ) = 4 / 3 * (θL * θR / θ) by
    push_cast; field_simp] at chance
  rw [← log_le_iff_le_exp (by positivity), log_pow, exp_log two_pos, show (2 : ℝ) - 1 = 1 by norm_num]
  nlinarith [show (0 : ℝ) ≤ θL * θR / θ by positivity]

end OneKey.Events
