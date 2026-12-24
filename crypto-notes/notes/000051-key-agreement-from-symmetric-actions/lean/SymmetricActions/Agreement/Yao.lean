import Shared.Probability.Basic
import Shared.LinearAlgebra.Estimates

/-! # Yao's argument (the first two steps of Lemma 13.9)

If a noticeable fraction of all tuples of samples are weak, then there are a position, and a few ways to fill the other
positions, such that most samples form a weak tuple with one of these. -/

noncomputable section
namespace SymmetricActions
open Function (update)

theorem one_sub_pow_le {x : ℝ} {k n : ℕ} (le : x ≤ 1) (many : n + 2 ≤ k * x) : (1 - x) ^ k ≤ 1 / 2 ^ n / 4 :=
  calc (1 - x) ^ k ≤ Real.exp (-((n + 2 : ℕ) * 1)) :=
        (Real.one_sub_pow_le_exp_neg_mul le k).trans (Real.exp_le_exp.2 (by push_cast; linarith))
    _ ≤ 1 / 2 ^ (n + 2) := by
        rw [Real.exp_neg, Real.exp_nat_mul, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
    _ = 1 / 2 ^ n / 4 := by rw [div_div, pow_add]; norm_num

variable {X : Type} (μ : Law X) {k : ℕ} (Weak : (Fin k → X) → Prop) {δ p : ℝ}

/-- In some position, few samples are unlikely to be completed to a weak tuple. -/
theorem exists_position (nonneg : 0 ≤ δ) (often : k * δ + (1 - p) ^ k < (μ.iid (Fin k)).pr Weak) :
    ∃ i, (μ.pr fun x => ((μ.iid (Fin k)).pr fun xs => Weak (update xs i x)) < δ) < p := by
  by_contra! many
  let Bad (i : Fin k) (x : X) := ((μ.iid (Fin k)).pr fun xs => Weak (update xs i x)) < δ
  have some (i) : ((μ.iid (Fin k)).pr fun xs => Weak xs ∧ Bad i (xs i)) ≤ δ := by
    refine ((Law.pr_pi_update _ i _).trans (Law.ex_comm ..)).trans_le (μ.ex_le_const fun x => ?_)
    by_cases bad : Bad i x
    · exact (Law.pr_mono _ fun _ => And.left).trans bad.le
    · simpa [bad, Law.ex_const] using nonneg
  have none : ((μ.iid (Fin k)).pr fun xs => ∀ i, ¬Bad i (xs i)) ≤ (1 - p) ^ k :=
    calc _ = ∏ i, μ.pr fun x => ¬Bad i x := Law.pr_pi_forall _ fun i x => ¬Bad i x
      _ ≤ ∏ _i : Fin k, (1 - p) := Finset.prod_le_prod₀ (fun _ _ => μ.pr_nonneg _) fun i _ => by
          rw [Law.pr_not]; exact sub_le_sub_left (many i) 1
      _ = _ := by simp
  have either := (Law.pr_or_le ..).trans (add_le_add (Law.pr_exists_le_card_mul_const _ some) none)
  rw [Fintype.card_fin] at either
  exact often.not_ge (le_trans (Law.pr_mono _ fun xs weak => by
    by_cases bad : ∃ i, Bad i (xs i)
    exacts [.inl (bad.imp fun _ => And.intro weak), .inr (not_exists.1 bad)]) either)

theorem exists_completions (nonneg : 0 ≤ δ) (le : δ ≤ 1) (often : k * δ + (1 - p) ^ k < (μ.iid (Fin k)).pr Weak) (N : ℕ) :
    ∃ (i : Fin k) (others : Fin N → Fin k → X), (μ.pr fun x => ∀ j, ¬Weak (update (others j) i x)) < (1 - δ) ^ N + p := by
  obtain ⟨i, few⟩ := exists_position μ Weak nonneg often
  obtain ⟨others, average⟩ := ((μ.iid (Fin k)).iid (Fin N)).exists_le_ex fun others => μ.pr fun x => ∀ j, ¬Weak (update (others j) i x)
  refine ⟨i, others, ((average.trans_eq (Law.ex_comm ..)).trans ?_).trans_lt ((add_lt_add_iff_left _).2 few)⟩
  refine μ.ex_le_add_pr (pow_nonneg (by linarith) _) (fun _ => Law.pr_le_one ..) fun x good => ?_
  refine (Law.pr_iid_forall _ fun xs => ¬Weak (update xs i x)).trans_le ?_
  rw [Fintype.card_fin]
  exact pow_le_pow_left₀ (Law.pr_nonneg ..) (by rw [Law.pr_not]; linarith [not_lt.1 good]) _

end SymmetricActions
