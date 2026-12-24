import OrDegree.Rounds.Score

/-!
# Random lifetimes

The paper's lifetimes are geometric. Here they are cut off at the number `m` of rounds, so that they have finite support.
This changes neither the law of `Tⱼ` for `j ≤ m` nor the bound `θᵇ` on the density of `R_b`.
-/

noncomputable section

namespace OrDegree

open Finset

theorem θ_mem_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num [θ]

theorem θ_pow_mem_Icc (b : ℕ) : θ ^ b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg θ_mem_Icc.1 b, pow_le_one₀ θ_mem_Icc.1 θ_mem_Icc.2⟩

/-- The number of rounds that a variable survives, out of `m`, when it survives each with probability `θ`. -/
def lifetime : ℕ → Law ℕ
  | 0 => .pure 0
  | m + 1 => (coin θ).bind fun survives => if survives then (lifetime m).map (· + 1) else .pure 0

theorem pr_le_lifetime (m c : ℕ) : (lifetime m).pr (c ≤ ·) = if c ≤ m then θ ^ c else 0 := by
  induction m generalizing c with
  | zero => cases c <;> simp [lifetime, Law.pr_pure]
  | succ m ih =>
    cases c with
    | zero => simp
    | succ c => simp [lifetime, ex_coin θ_mem_Icc.1 θ_mem_Icc.2, Law.pr_pure, ih, pow_succ']

theorem le_of_mem_support_lifetime {m a : ℕ} (h : a ∈ (lifetime m).support) : a ≤ m := by
  by_contra long
  exact Law.pr_eq_zero_iff.1 ((pr_le_lifetime m a).trans (ite_eq_right long)) a h le_rfl

/-- Given that a lifetime is between `j` and `j + b`, it is `j + b` with probability at most `θᵇ`. -/
theorem pr_lifetime_eq_le (m j b : ℕ) :
    (lifetime m).pr (· = j + b) ≤ θ ^ b * (lifetime m).pr fun a => j ≤ a ∧ a ≤ j + b := by
  have last : (lifetime m).pr (j + b ≤ ·) = (lifetime m).pr (· = j + b) + (lifetime m).pr (j + b < ·) := by
    rw [← Law.pr_or_of_disjoint _ fun a => by omega]
    exact Law.pr_congr _ fun a => by omega
  have window : (lifetime m).pr (j ≤ ·) =
      ((lifetime m).pr fun a => j ≤ a ∧ a ≤ j + b) + (lifetime m).pr (j + b < ·) := by
    rw [← Law.pr_or_of_disjoint _ fun a => by omega]
    exact Law.pr_congr _ fun a => by omega
  have decay : (lifetime m).pr (j + b ≤ ·) ≤ θ ^ b * (lifetime m).pr (j ≤ ·) := by
    rw [pr_le_lifetime m (j + b)]
    split_ifs
    · rw [pr_le_lifetime, ite_eq_left (by omega), pow_add, mul_comm]
    · exact mul_nonneg (θ_pow_mem_Icc b).1 (Law.pr_nonneg _ _)
  rw [last, window] at decay
  linarith [mul_le_of_le_one_left ((lifetime m).pr_nonneg (j + b < ·)) (θ_pow_mem_Icc b).2]

variable {ι : Type} [Fintype ι]

/-- Conditioning on partial information. Suppose that the event `E` has probability at most `η` given any `view` of a sample.
Then, given the views of independent samples, those that satisfy `E` form an independent subset of density at most `η`. -/
theorem ex_le_of_forall_view {α β : Type} (ν : Law α) (view : α → β) (E : α → Prop) [DecidablePred E] {η c : ℝ}
    (rare : ∀ v, (ν.pr fun a => view a = v ∧ E a) ≤ η * ν.pr (view · = v)) (φ : (ι → β) → Finset ι → ℝ)
    (h : ∀ v p, (∀ i, p i ∈ Set.Icc 0 η) → (independentSubset p).ex (φ v) ≤ c) :
    ((ν.iid ι).ex fun a => φ (fun i => view (a i)) {i | E (a i)}) ≤ c := by
  rw [← (ν.iid ι).ex_ex_cond (fun a i => view (a i)) fun v a => φ v {i | E (a i)}, Law.ex_map]
  refine Law.ex_le_const_support _ fun a ha => ?_
  have pos (i : ι) : 0 < ν.pr (view · = view (a i)) := Law.pr_fiber_pos view (Law.mem_support_pi.1 ha i)
  let given (i : ι) := ν.cond (view · = view (a i))
  have bound := h (fun i => view (a i)) (fun i => (given i).pr fun a => decide (E a) = true) fun i =>
    ⟨Law.pr_nonneg _ _, by simpa [given, Law.pr_cond (pos i), div_le_iff₀ (pos i)] using rare _⟩
  simp only [independentSubset, ← Law.map_eq_coin, Law.pi_map, Law.ex_map] at bound
  simp only [funext_iff, decide_eq_true_eq] at bound ⊢
  rwa [Law.pi_cond (μ := fun _ => ν) (E := fun i b => view b = view (a i)) pos]

/-- **Not looking ahead.** Given `Tⱼ` and the lifetimes beyond round `j + b`, the set `R_b` of the variables that survive
exactly `b` rounds more is an independent subset of density at most `θᵇ`. -/
theorem ex_lifetime_le {m j b : ℕ} (hb : 0 < b) {c : ℝ} (φ : Finset ι → (ι → ℕ) → Finset ι → ℝ)
    (h : ∀ T later p, (∀ i, p i ∈ Set.Icc 0 (θ ^ b)) → (independentSubset p).ex (φ T later) ≤ c) :
    (((lifetime m).iid ι).ex fun life =>
      φ {i | j ≤ life i} (after b (after j life)) {i | after j life i = b}) ≤ c := by
  let view (a : ℕ) := (decide (j ≤ a), a - j - b)
  have rare (v) : ((lifetime m).pr fun a => view a = v ∧ a - j = b) ≤ θ ^ b * (lifetime m).pr (view · = v) := by
    obtain rfl | ne := eq_or_ne v (true, 0)
    · refine (Law.pr_mono _ fun a ha => by omega).trans ((pr_lifetime_eq_le m j b).trans_eq ?_)
      exact congrArg _ (Law.pr_congr _ fun a => by simp only [view, Prod.mk.injEq, decide_eq_true_eq]; omega)
    · rw [Law.pr_eq_zero _ fun a ⟨seen, _⟩ => ne (by simp only [← seen, view, Prod.mk.injEq, decide_eq_true_eq]; omega)]
      exact mul_nonneg (θ_pow_mem_Icc b).1 (Law.pr_nonneg _ _)
  have := ex_le_of_forall_view (lifetime m) view (· - j = b) rare
    (fun v : ι → Bool × ℕ => φ {i | (v i).1} fun i => (v i).2) fun _ => h _ _
  simp only [view, decide_eq_true_eq] at this
  exact this

/-- A uniform point of the cube of round `j` has independent bits, each set with probability `θʲ / 2`. -/
theorem ex_μ_support_atRound [DecidableEq ι] (P : Multilinear ι) {m j : ℕ} (h : j ≤ m) :
    (((lifetime m).iid ι).ex fun life => μ (Function.support (P.atRound life j).eval)) =
      ((coin (θ ^ j / 2)).iid ι).pr fun x => P.eval x ≠ 0 := by
  have one_bit : coin (θ ^ j / 2) = ((lifetime m).prod (unif Bool)).map fun w => decide (j ≤ w.1) && w.2 := by
    rw [Law.map_eq_coin]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [Law.pr_prod_and _ _ (j ≤ ·) (· = true), pr_le_lifetime, ite_eq_left h, pr_unif_eq]
    simp [div_eq_mul_inv]
  simp only [Law.iid, one_bit, Law.pi_map, Law.pi_prod, Law.pr_map, Law.pr_prod, ← unif_pi]
  simp [μ, Multilinear.atRound, Multilinear.eval_restrict]

end OrDegree
