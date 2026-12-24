import EkexMemory.Levels.Labels
import EKEX.DirectProduct.Tails

/-! # The numbers of a batch -/

noncomputable section
namespace EkexMemory
open EKEX Finset
set_option exponentiation.threshold 3000
open Tails
variable {P : Protocol} {R : RunModel P} {O : Observers} {U V : ℝ} {labels : Law Verdict}

/-- The runs of eKEX-402: its numbers, and the bound for one run that the assumption gives. -/
structure Of402 (R : RunModel P) (O : Observers) : Prop where
  runs : P.runs = 400
  fewest : P.fewest = 269
  size : R.size = 400
  balance : R.most = 208
  firstDegree : R.firstDegree = 37
  degree : R.degree = 227
  hidden : ∃ s ≥ 0.73384, ∀ a, (R.plan a).pr (R.verdict · = .hidden) = s
  kept : ∀ a, (R.plan a).pr (R.verdict · ≠ .discarded) ≤ 0.7384
  fails : P.batch.pr (¬P.Accepts ·) ≤ 1 / 250
  short : Complexity.len P.Messages ≤ 2 ^ 60
  efficient : R.Efficient (2 ^ 24)
  oneRun : R.OneRun O (2 ^ 220) 0.00036 (0.0008 / 2 ^ 283)

/-- The law of the label of a run. -/
def Likely (labels : Law Verdict) : Prop := ∃ s, 0.73384 ≤ s ∧ s ≤ 0.7384 ∧ IsLabelling labels s 0.7384

/-- The patterns to which we do not apply the potential: there are too few hidden runs or too many, or too many other runs have the same bit. -/
def Unusual (R : RunModel P) (S : Finset (Fin P.runs)) (a : P.String) : Prop := (#S < 255 ∨ 336 ≤ #S) ∨ ¬R.Even S 86 a

namespace Of402
variable (N : Of402 R O)
include N

theorem hides (hU : 2 ^ 150 ≤ U) (hV : 2 ^ 220 ≤ V) : R.Hides O (2 ^ 220) 0.00036 (0.0008 / 2 ^ 283) U V (2 ^ 24) :=
  ⟨by norm_num, N.efficient, N.oneRun, by norm_num, by positivity, by linarith, by linarith, hV,
    by linarith [pow_le_pow_left₀ (by positivity) hU 2]⟩

theorem card_runs : #(univ : Finset (Fin P.runs)) = 400 := by rw [card_univ, Fintype.card_fin, N.runs]

/-- Uniform coins are almost balanced with probability at least 0.604. -/
theorem balanced : 0.604 ≤ (unif P.String).pr R.Balanced := by
  have crowded := Law.pr_exists_le_card_mul_const _ fun x : Bool => pr_count_ge_le (unif Bool) (· = x) N.card_runs 500000 209 (198 / 1000)
    (by norm_num [pr_unif_eq]) (by decide +kernel)
  rw [← unif_fun] at crowded
  have := ((unif P.String).pr_mono (E := (¬R.Balanced ·)) fun a unbalanced => ?_).trans crowded
  · rw [Law.pr_not, Fintype.card_bool] at this; push_cast at this; linarith
  simp only [Layout.Balanced, not_forall, not_le, N.balance] at unbalanced
  obtain ⟨g, x, many⟩ := unbalanced
  exact ⟨x, many.trans_le (card_le_card fun i => by simp +contextual)⟩

/-- From patterns to batches. -/
theorem exists_labels : ∃ labels, Likely labels ∧ ∀ {p : P.Messages × P.String → ℝ} {bound : Finset (Fin P.runs) → ℝ}, (∀ y, 0 ≤ p y) →
    (∀ (π : Pattern R) views, (unif P.String).ex (π.value ∅ ∅ views p) ≤ bound π.hidden) →
    0.604 * (P.batch.ex fun B => if P.Accepts B then p (B.messages, B.bobString) else 0) ≤
      (labels.iid (Fin P.runs)).ex fun v => if 269 ≤ #{i | v i ≠ .discarded} then bound {i | v i = .hidden} else 0 := by
  obtain ⟨s, large, hidden⟩ := N.hidden
  have le : s ≤ 0.7384 := (hidden true).ge.trans ((Law.pr_mono _ fun x e => by simp [e]).trans (N.kept true))
  obtain ⟨labels, h⟩ := exists_labelling (by linarith) le (by norm_num)
  refine ⟨labels, ⟨s, large, le, h⟩, fun {p bound} nonneg each => ?_⟩
  have := h.ex_accepted_le (by linarith) (by norm_num) hidden N.kept ((unif P.String).exists_of_pr_pos (by linarith [N.balanced])) nonneg each
  rw [N.fewest] at this
  exact (mul_le_mul_of_nonneg_right N.balanced (Law.ex_nonneg _ _ fun B => by split_ifs; exacts [nonneg _, le_rfl])).trans this

/-- The chance of guessing the hidden bits of an accepted batch, if each is guessed with probability `r`. -/
theorem guessing (likely : Likely labels) (r Z a : ℚ) (X : ℕ) (numbers : (0 ≤ r ∧ r ≤ 1 ∧ 1 - 0.73384 * (1 - r) ≤ Z ∧
      0.7384 - 0.73384 * (1 - r) ≤ Z * (X / 10 ^ 6)) ∧ X ≤ 10 ^ 6 ∧ Z ^ 400 * (1 - below 400 X 269) ≤ a) :
    ((labels.iid (Fin P.runs)).ex fun v => if 269 ≤ #{i | v i ≠ .discarded} then (r : ℝ) ^ #{i | v i = .hidden} else 0) ≤ a := by
  obtain ⟨s, large, -, law⟩ := likely
  obtain ⟨numbers, chance, computed⟩ := numbers
  simp only [← Rat.cast_le (K := ℝ)] at numbers
  push_cast at numbers
  obtain ⟨r0, r1, total, inside⟩ := numbers
  have more := mul_le_mul_of_nonneg_right large (sub_nonneg.2 r1)
  have tilted := ex_prod_le (ι := Fin P.runs) labels (· ≠ .discarded) (w := fun v => if v = .hidden then r else 1) (Z := Z) (p := X / 10 ^ 6)
    (fun v => by split_ifs; exacts [r0, zero_le_one]) (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast chance))
    (by rw [law]; simp only [reduceCtorEq, ite_true, ite_false]; linarith)
    (by rw [law]; simp only [ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, ite_true, ite_false]; linarith) univ 269
  rw [N.card_runs, pr_ge chance (by decide), ← Rat.cast_pow, ← Rat.cast_mul] at tilted
  simp only [← prod_filter, prod_const] at tilted
  exact tilted.trans (Rat.cast_le.2 computed)

/-- A bound `Γ rʰ + e` for the patterns with `h` hidden runs gives a bound for the batch. -/
theorem batch_le (r Z a : ℚ) (X : ℕ) (numbers : (0 ≤ r ∧ r ≤ 1 ∧ 1 - 0.73384 * (1 - r) ≤ Z ∧
      0.7384 - 0.73384 * (1 - r) ≤ Z * (X / 10 ^ 6)) ∧ X ≤ 10 ^ 6 ∧ Z ^ 400 * (1 - below 400 X 269) ≤ a)
    {p : P.Messages × P.String → ℝ} (nonneg : ∀ y, 0 ≤ p y) {Γ e : ℝ} (Γ0 : 0 ≤ Γ) (e0 : 0 ≤ e) {j : ℕ}
    (each : ∀ (π : Pattern R) views, (unif P.String).ex (π.value ∅ ∅ views p) ≤ Γ * r ^ min #π.hidden j + e) :
    0.604 * (P.batch.ex fun B => if P.Accepts B then p (B.messages, B.bobString) else 0) ≤ Γ * a + (Γ * r ^ j + e) := by
  obtain ⟨labels, likely, batch⟩ := N.exists_labels
  have r0 : (0 : ℝ) ≤ r := by exact_mod_cast numbers.1.1
  refine (batch (bound := fun S => Γ * r ^ min #S j + e) nonneg each).trans (le_trans ?_
    (add_le_add (mul_le_mul_of_nonneg_left (N.guessing likely r Z a X numbers) Γ0) ((labels.iid (Fin P.runs)).ex_const _).le))
  rw [← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun v => ?_
  have power (h : ℕ) : 0 ≤ Γ * r ^ h := by positivity
  rw [min_def]
  split_ifs <;> linarith [power j, power #{i | v i = .hidden}]

theorem few_hidden (likely : Likely labels) (K : ℕ) (ε : ℚ) (computed : K ≤ 401 ∧ below 400 733840 K ≤ ε) :
    ((labels.iid (Fin P.runs)).pr fun v => #{i | v i = .hidden} < K) ≤ ε :=
  let ⟨s, large, _, law⟩ := likely
  pr_count_lt_le labels (· = .hidden) N.card_runs 733840 K ε (by rw [Law.pr_eq, law]; simp; linarith) ⟨by decide, computed⟩

theorem unusual (likely : Likely labels) :
    ((labels.iid (Fin P.runs)).ex fun v => (unif P.String).pr (Unusual R {i | v i = .hidden})) ≤ 0.00002 := by
  have few := N.few_hidden likely 255 (11 / 10 ^ 6) (by decide +kernel)
  obtain ⟨s, large, small, law⟩ := likely
  have hidden : labels.pr (· = .hidden) = s := by rw [Law.pr_eq, law]; simp
  have many := pr_count_ge_le labels (· = .hidden) N.card_runs 738400 336 (2 / 10 ^ 6) (by push_cast; linarith) (by decide +kernel)
  have uneven := Law.pr_exists_le_card_mul_const _ fun x : Bool =>
    pr_count_ge_le (labels.prod (unif Bool)) (fun y => y.1 ≠ .hidden ∧ y.2 = x) N.card_runs 133080 87 (3 / 10 ^ 6)
      (by rw [Law.pr_prod_and _ _ (· ≠ Verdict.hidden) (· = x), Law.pr_not, hidden, pr_unif_eq, Fintype.card_bool]; push_cast; linarith)
      (by decide +kernel)
  rw [Law.iid, Law.pi_prod, Law.pr_map, Law.pr_prod, ← unif_pi] at uneven
  have first := (Law.pr_or_le _ _ _).trans (add_le_add few many)
  rw [Law.pr_eq] at first
  refine le_trans ?_ ((add_le_add first uneven).trans (by norm_num))
  rw [← Law.ex_add]
  refine Law.ex_mono _ fun v => (Law.pr_or_le _ _ _).trans (add_le_add ?_ (Law.pr_mono _ fun a uneven => ?_))
  · simp only [Law.pr_eq, Law.ex_const, le_refl]
  · simp only [Layout.Even, not_forall, not_le] at uneven
    obtain ⟨g, x, many⟩ := uneven
    exact ⟨x, many.trans_le (card_le_card fun i => by simp +contextual)⟩

end Of402
end EkexMemory
