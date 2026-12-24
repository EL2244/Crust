import CliqueToHypergraph.Ladder.Progress

/-!
# One stage of the ladder

We follow one number up the ladder: the chance that we have won or that the current function responds, minus a penalty
for its mean square. The penalty is multiplied by `2 ^ a` at stage `a`, which is what the twists gain. Building the next
score loses almost nothing (`build`). While the real clique predicts the remainder, so does an auxiliary one, and
learning from it raises the number (`learn`). It cannot rise for ever (`settle`), and then either the remainder wins or
the stand-in responds (`split`).
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset Function

/-- The price of noise after `a` stages. -/
def penalty (a : ℕ) : ℝ := 2 ^ a.choose 2 / 2000

theorem penalty_succ (a : ℕ) : penalty (a + 1) = 2 ^ a * penalty a := by
  rw [penalty, penalty, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_div_assoc]

theorem le_penalty (a : ℕ) : 1 / 2000 ≤ penalty a :=
  div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num)

variable {α : ℝ} {h n Γ : ℕ}

namespace LadderBounds

variable (B : LadderBounds α h n Γ)
include B

theorem one_le_Γ : (1 : ℝ) ≤ Γ := by have := B.stages; have := B.reliable; exact_mod_cast (by omega : 1 ≤ Γ)

theorem sqrt_pos : 0 < √n := lt_of_lt_of_le (by have := B.one_le_Γ; positivity) B.room

theorem n_pos : 0 < n := Nat.cast_pos.1 (Real.sqrt_pos.1 B.sqrt_pos)

theorem pow_le {a : ℕ} (ha : a ≤ h) : α ^ (6 * h) ≤ α ^ (6 * a) :=
  pow_le_pow_of_le_one B.pos.le (by linarith [B.small]) (by omega)

theorem cliques_lt : h * (1000 * Γ ^ 3) < Γ ^ 4 := by
  have := B.stages
  have := B.reliable
  rw [← mul_assoc, pow_succ' Γ 3]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))

/-- The rows that meet one of `m` cliques add little noise, even at the highest price. -/
theorem penalty_mul_le {a m : ℕ} (ha : a ≤ h) (hm : m ≤ Γ ^ 4) : penalty a * (2 * m / √n) ≤ 1 / Γ := by
  have := B.one_le_Γ
  have hm : (m : ℝ) ≤ Γ ^ 4 := by exact_mod_cast hm
  have price : (2 : ℝ) ^ a.choose 2 ≤ 2 ^ h ^ 2 :=
    pow_le_pow_right₀ (by norm_num) ((Nat.choose_le_pow a 2).trans (Nat.pow_le_pow_left ha 2))
  have price : 2 * penalty a ≤ 2 ^ h ^ 2 := by have := le_penalty a; unfold penalty at *; linarith
  rw [← mul_div_assoc, div_le_div_iff₀ B.sqrt_pos (by linarith), one_mul]
  calc _ = 2 * penalty a * (m * Γ) := by ring
    _ ≤ 2 ^ h ^ 2 * (Γ ^ 4 * Γ) := by gcongr
    _ ≤ √n := B.room

end LadderBounds

namespace Progress

variable {L : Setting α h n Γ} {a used : ℕ} {f q g : GraphScore h n}

/-- The value of the stand-in `g` at the end of stage `a`. -/
def value (P : Progress L a used) (g : GraphScore h n) : ℝ :=
  P.chance (L.Responds (α ^ (6 * a)) g) - penalty a * P.graph.ex fun H => normSq (g H)

/-- The value of the score `f` of stage `a + 1`, with the sum `q` learned so far. -/
def promise (P : Progress L a used) (f q : GraphScore h n) : ℝ :=
  P.chance (L.Responds (3 * α ^ (6 * (a + 1))) f)
    - 2 * penalty (a + 1) * P.graph.ex fun H => normSq (f H) + misfit (f H) (q H)

/-- **Lemmas 5.8 and 5.9.** The score that is built on a stand-in keeps its value. -/
theorem build {a : Fin h} {S : ℕ} (P : Progress L a used) (hg : StandIn L.costs a S g) :
    P.value g - 1 / Γ ≤ P.promise (fun H => nextScore α a (g H) H) fun _ _ => 0 := by
  have pos := L.pos
  have signal : P.chance (L.Responds (α ^ (6 * a.val)) g)
      ≤ P.chance (L.Responds (3 * α ^ (6 * (a.val + 1))) fun H => nextScore α a (g H) H) := by
    refine Law.ex_mono_support _ fun X hX => Law.pr_mono (crowd _ _ _) fun H old typical =>
      (old typical).imp_right fun responds => le_trans ?_ <|
        le_response_nextScore pos L.small L.n_pos (hg.odd _) (hg.bounded _) (fun e h₁ h₂ => ite_eq_left ⟨h₁, h₂⟩) (typical a)
          (L.sparse X hX a) (by positivity) (pow_le_one₀ pos.le (by linarith [L.small]))
          (le_trans (by positivity) responds)
    have h₁ := mul_le_mul_of_nonneg_left responds (show 0 ≤ α ^ 2 * α ^ 3 by positivity)
    have h₂ := L.clipping.trans (L.pow_le (a := a + 1) a.2)
    have h₃ := mul_le_mul_of_nonneg_left L.small (show 0 ≤ α ^ 2 * α ^ 3 * α ^ (6 * a.val) by positivity)
    have h₄ : α ^ (6 * (a.val + 1)) = α ^ 2 * α ^ 3 * α ^ (6 * a.val) * α := by ring
    linarith [pow_pos pos (6 * (a.val + 1))]
  have noise := ex_normSq_nextScore_le L.π L.inner hg.odd hg.bounded hg.cheap.choose_spec.reads L.n_pos
    (fun X hX => L.sparse X hX a) α (P.hidden + 1)
  have rare := L.penalty_mul_le a.2 (P.hidden_le.trans_lt L.cliques_lt)
  have nonneg := P.graph.ex_nonneg _ fun H => normSq_nonneg (g H)
  simp only [value, promise, misfit_zero, Law.ex_add]
  rw [← graph] at noise
  generalize (P.graph.ex fun H => normSq (g H)) = old at *
  have quarter : α ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ pos.le L.small 2).trans (by norm_num)
  have noise := mul_le_mul_of_nonneg_left (noise.trans (mul_le_mul_of_nonneg_right quarter (by positivity)))
    (le_trans (by norm_num) (le_penalty (a + 1)))
  have gain : penalty (a + 1) * (old / 2 ^ a.val) = penalty a * old := by rw [penalty_succ]; field_simp
  linarith

/-- As long as the real clique often predicts the remainder, we learn something from the next auxiliary clique. -/
theorem learn {j : ℕ} (P : Progress L a used) (fit : Fit L.costs (a + 1) (L.memory used) j f q) (hj : j ≤ 1000 * Γ ^ 3)
    (left : used < L.cliques) (exposed : 2 / Γ ≤ P.exposure fun H => remainder (f H) (q H)) :
    ∃ (P' : Progress L a (used + 1)) (f' q' : GraphScore h n), Fit L.costs (a + 1) (L.memory (used + 1)) (j + 1) f' q' ∧
      P.promise f q + 1 / (1000 * Γ ^ 3) ≤ P'.promise f' q' := by
  have := L.one_le_Γ
  have left : 0 < P.hidden := by have := P.le_hidden; omega
  choose q' fit' better using fun D => (fit.addClique (L.inner D)).learn hj (L.learnable D) (P.reveal D).graph
  obtain ⟨D, best⟩ := L.π.exists_ex_le fun D => (P.reveal D).promise (fun H => f (addClique (L.inner D) H)) (q' D)
  refine ⟨P.reveal D, _, _, (fit' D).mono (add_one_mul _ _).ge le_rfl, le_trans ?_ best⟩
  have better := L.π.ex_mono better
  rw [Law.ex_sub, Law.ex_div_const, Law.ex_sub, Law.ex_const, P.ex_graph_reveal left fun H => misfit (f H) (q H),
    P.ex_predicts_reveal left fun H => remainder (f H) (q H)] at better
  have rate : 1 / (1000 * Γ ^ 3)
      ≤ 2 * penalty (a + 1) * (((P.exposure fun H => remainder (f H) (q H)) - 1 / Γ) / Γ ^ 2) :=
    calc (1 / (1000 * Γ ^ 3) : ℝ) = 2 * (1 / 2000) * (1 / Γ / Γ ^ 2) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul (by linarith [le_penalty (a + 1)])
        (div_le_div_of_nonneg_right (by linarith [show (2 / Γ : ℝ) = 2 * (1 / Γ) by ring]) (by positivity))
        (by positivity) (by linarith [le_penalty (a + 1)])
  have better := mul_le_mul_of_nonneg_left better (le_trans (by norm_num) (le_penalty (a + 1)))
  have same : (L.π.ex fun D => (P.reveal D).chance (L.Responds _ fun H => f (addClique (L.inner D) H))) = _ :=
    P.ex_chance_reveal left (L.Responds (3 * α ^ (6 * (a + 1))) f)
  simp only [promise, Law.ex_sub, Law.ex_const_mul, Law.ex_add, same, P.ex_graph_reveal left fun H => normSq (f H)]
  linarith

theorem promise_le_one (P : Progress L a used) (bounded : ∀ H y, |f H y| ≤ 1) : P.promise f q ≤ 1 := by
  refine (sub_le_self _ (mul_nonneg (by linarith [le_penalty (a + 1)]) (Law.ex_nonneg _ _ fun H => ?_))).trans
    (P.chance_le_one _)
  linarith [normSq_standIn_le (bounded H) (q H), normSq_nonneg fun y => clip (q H y)]

/-- **Lemma 5.7.** With only so much to learn, there comes a point when the real clique rarely predicts the
remainder. -/
theorem settle (P : Progress L a used) (fit : Fit L.costs (a + 1) (L.memory used) 0 f q)
    (left : used + 1000 * Γ ^ 3 ≤ L.cliques) (positive : 0 < P.promise f q) :
    ∃ (P' : Progress L a (used + 1000 * Γ ^ 3)) (f' q' : GraphScore h n),
      Fit L.costs (a + 1) (L.memory (used + 1000 * Γ ^ 3)) (1000 * Γ ^ 3) f' q' ∧ P.promise f q ≤ P'.promise f' q' ∧
      (P'.exposure fun H => remainder (f' H) (q' H)) ≤ 2 / Γ := by
  have steps : (0 : ℝ) < 1000 * Γ ^ 3 := by have := L.one_le_Γ; positivity
  have climb (j : ℕ) (hj : j ≤ 1000 * Γ ^ 3) : ∃ (P' : Progress L a (used + j)) (f' q' : GraphScore h n),
      Fit L.costs (a + 1) (L.memory (used + j)) j f' q' ∧ P.promise f q ≤ P'.promise f' q' ∧
      ((P'.exposure fun H => remainder (f' H) (q' H)) ≤ 2 / Γ ∨
        P.promise f q + j / (1000 * Γ ^ 3) ≤ P'.promise f' q') := by
    induction j with
    | zero => exact ⟨P, f, q, fit, le_rfl, .inr (by simp)⟩
    | succ j ih =>
      obtain ⟨P₁, f₁, q₁, fit₁, le, state⟩ := ih (by omega)
      by_cases quiet : (P₁.exposure fun H => remainder (f₁ H) (q₁ H)) ≤ 2 / Γ
      · exact ⟨P₁.idle, f₁, q₁, fit₁.mono (Nat.mul_le_mul_right _ (by omega)) (by omega), le, .inl quiet⟩
      obtain ⟨P₂, f₂, q₂, fit₂, gain⟩ := P₁.learn fit₁ (by omega) (by omega) (not_le.1 quiet).le
      refine ⟨P₂, f₂, q₂, fit₂, by linarith [one_div_pos.2 steps], .inr ?_⟩
      rw [Nat.cast_succ, add_div]
      linarith [state.resolve_left quiet]
  obtain ⟨P', f', q', fit', le, state⟩ := climb _ le_rfl
  refine ⟨P', f', q', fit', le, state.resolve_right fun high => ?_⟩
  push_cast at high
  linarith [div_self steps.ne', P'.promise_le_one (q := q') fit'.bounded]

/-- The score responds, so one of its two parts does. If it is the remainder, we have nearly always won. -/
theorem split (P : Progress L a used) (ha : a < h) (left : used ≤ L.cliques)
    (fit : Fit L.costs (a + 1) (L.memory used) (1000 * Γ ^ 3) f q) : ∃ P' : Progress L (a + 1) used,
      P.promise f q - (P.exposure fun H => remainder (f H) (q H)) ≤ P'.value fun H y => clip (q H y) := by
  classical
  let P' := P.list (fun H => remainder (f H) (q H))
    (fit.easy_remainder.mono (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ left))))
    fun H => abs_remainder_le (fit.bounded H) _
  have signal : P.chance (L.Responds (3 * α ^ (6 * (a + 1))) f) ≤
      P'.chance (L.Responds (α ^ (6 * (a + 1))) fun H y => clip (q H y))
        + P.exposure fun H => remainder (f H) (q H) := by
    refine (L.π.ex_mono fun X => Law.pr_le_add _ fun H old => or_iff_not_imp_right.2 fun unseen typical => ?_).trans_eq
      (Law.ex_add _ _ _)
    obtain ⟨r, hr, useful⟩ | responds := old typical
    · exact .inl ⟨r, by simp [P', list, hr], useful⟩
    by_cases wins : α ^ (6 * h) ≤ |response (α ^ 3) (· ∈ L.inner X) (remainder (f H) (q H))|
    · exact .inl ⟨fun H => remainder (f H) (q H), by simp [P', list], wins, .inl unseen⟩
    have small := (abs_lt.1 (not_le.1 wins)).2.trans_le (L.pow_le (a := a + 1) ha)
    unfold remainder at small
    simp only [Setting.Responds, response, Law.ex_div_const, Law.ex_sub] at small responds ⊢
    exact .inr (by linarith)
  have noise := (P.graph.ex_mono fun H => normSq_standIn_le (fit.bounded H) (q H)).trans_eq (Law.ex_const_mul _ _ _)
  have noise := mul_le_mul_of_nonneg_left noise (le_trans (by norm_num) (le_penalty (a + 1)))
  refine ⟨P', ?_⟩
  rw [value, promise, show P'.graph = P.graph from rfl]
  linarith

/-- **One stage** leads from a stand-in to the next, and loses at most `3 / Γ` of its value. -/
theorem stage (P : Progress L a used) (ha : a < h) (left : used + 1000 * Γ ^ 3 ≤ L.cliques)
    (hg : StandIn L.costs a (L.memory used) g) (positive : 1 / Γ < P.value g) :
    ∃ (P' : Progress L (a + 1) (used + 1000 * Γ ^ 3)) (g' : GraphScore h n),
      StandIn L.costs (a + 1) (L.memory (used + 1000 * Γ ^ 3)) g' ∧ P.value g - 3 / Γ ≤ P'.value g' := by
  have built := build (a := ⟨a, ha⟩) P hg
  obtain ⟨P₁, f, q, fit, learned, unseen⟩ := P.settle (hg.next (a := ⟨a, ha⟩)) left (by linarith)
  obtain ⟨P₂, divided⟩ := P₁.split ha left fit
  exact ⟨P₂, _, fit.standIn, by linarith [show (3 / Γ : ℝ) = 1 / Γ + 2 / Γ by ring]⟩

end Progress

end CliqueToHypergraph
