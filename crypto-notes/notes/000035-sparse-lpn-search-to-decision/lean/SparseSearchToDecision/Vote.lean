import Shared.Cryptography.OneWay.Counting
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Fourier.Cube
import SparseSearchToDecision.Background.Probability

/-!
# Estimating a sign (Section 4.3)

An algorithm outputs a bit `c`, which stands for the sign `(-1) ^ c`. So the algorithm `A` *computes in expectation* the
function `fun W => meanSign (A W)`. A vote over many runs on the same input has two sources of error, the input and the
coins of the runs. Repetition removes only the second.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {X : Type}

/-! ## Random signs -/

/-- The mean of the sign that a random bit stands for. -/
def meanSign (μ : Law F2) : ℝ := μ.ex bitSign

theorem meanSign_eq (μ : Law F2) : meanSign μ = 1 - 2 * μ.pr (· = 1) := μ.ex_bitSign id

theorem abs_meanSign_le (μ : Law F2) : |meanSign μ| ≤ 1 := μ.abs_ex_le_const fun c => (abs_bitSign c).le

theorem pr_eq_of_meanSign (μ : Law F2) (c : F2) : μ.pr (· = c) = (1 + bitSign c * meanSign μ) / 2 := by
  have agreement : meanSign μ * bitSign c = 2 * μ.pr (· = c) - 1 :=
    (μ.ex_mul_const _ _).symm.trans (μ.ex_bitSign_mul id fun _ => c)
  linarith

/-- The law of a sign is determined by its mean. -/
theorem meanSign_injective : Injective meanSign := fun μ ν same =>
  Law.ext_pr fun c => by rw [pr_eq_of_meanSign, pr_eq_of_meanSign, same]

@[simp] theorem meanSign_pure (c : F2) : meanSign (.pure c) = bitSign c := rfl

@[simp] theorem meanSign_unif : meanSign (unif F2) = 0 := ex_unif_bitSign

theorem meanSign_bind (ν : Law X) (A : X → Law F2) : meanSign (ν.bind A) = ν.ex fun W => meanSign (A W) := rfl

theorem meanSign_map_add (μ : Law F2) (c : F2) : meanSign (μ.map (· + c)) = bitSign c * meanSign μ := by
  simp only [meanSign, Law.ex_map, bitSign_add, Law.ex_mul_const]
  exact mul_comm _ _

/-! ## Votes -/

/-- The majority of `Q` independent runs. -/
def vote (Q : ℕ) (μ : Law F2) : Law F2 := (μ.iid (Fin Q)).map majority

/-- A vote follows an edge of `ε`, except with probability `exp (-Q ε² / 2)`. -/
theorem pr_vote_ne_le (Q : ℕ) {μ : Law F2} {c : F2} {ε : ℝ} (nonneg : 0 ≤ ε) (edge : ε ≤ bitSign c * meanSign μ) :
    (vote Q μ).pr (· ≠ c) ≤ Real.exp (-(Q * ε ^ 2 / 2)) := by
  have hoeffding := Law.hoeffding_majority (ε := ε / 2) (fun _ : Fin Q => μ) (fun _ y => y = c)
    (fun _ => by rw [pr_eq_of_meanSign]; linarith) (by linarith)
  refine le_trans ?_ (hoeffding.trans_eq (by rw [Fintype.card_fin]; congr 1; ring))
  exact (μ.iid (Fin Q)).pr_mono (E := fun y => majority y ≠ c) fun _ => two_mul_card_le_of_majority_ne

variable {Q : ℕ} {f κ : ℝ}

/-- The mean squared error of `A` as an estimator of `f`, on an input drawn from `ν`. -/
def squaredError (ν : Law X) (A : X → Law F2) (f : ℝ) : ℝ := ν.ex fun W => (meanSign (A W) - f) ^ 2

theorem squaredError_nonneg (ν : Law X) (A : X → Law F2) (f : ℝ) : 0 ≤ squaredError ν A f :=
  ν.ex_nonneg _ fun _ => sq_nonneg _

/-- **Lemma 4.7.** If `f` stands well above the error in estimating it, then a vote over runs on the same input gives
the sign `c` of `f` with probability at least 0.7. -/
theorem vote_follows_sign {ν : Law X} {A : X → Law F2} {c : F2} (sign : bitSign c * f = |f|) (runs : 24 ≤ Q * κ)
    (clear : 16 * squaredError ν A f + κ ≤ f ^ 2) : 7 / 10 ≤ (ν.bind fun W => vote Q (A W)).pr (· = c) := by
  have κ_pos : 0 < κ := pos_of_mul_pos_right (by linarith) Q.cast_nonneg
  have κ_le : κ ≤ f ^ 2 := by linarith [squaredError_nonneg ν A f]
  have bad_input : (ν.pr fun W => f ^ 2 / 4 ≤ (meanSign (A W) - f) ^ 2) ≤ 1 / 4 :=
    calc _ ≤ squaredError ν A f / (f ^ 2 / 4) := ν.pr_ge_le (fun _ => sq_nonneg _) (by linarith)
      _ ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have bad_coins (W : X) (good : ¬f ^ 2 / 4 ≤ (meanSign (A W) - f) ^ 2) : (vote Q (A W)).pr (· ≠ c) ≤ 1 / 20 := by
    have near : |bitSign c * (meanSign (A W) - f)| ≤ |f| / 2 :=
      abs_le_of_sq_le_sq (by rw [mul_pow, bitSign_sq, div_pow, sq_abs]; linarith [not_le.1 good]) (by positivity)
    have twenty : 20 ≤ Real.exp 3 :=
      le_trans (by norm_num [sum_range_succ, Nat.factorial]) (Real.sum_le_exp_of_nonneg (by norm_num) 9)
    calc _ ≤ Real.exp (-(Q * (|f| / 2) ^ 2 / 2)) := pr_vote_ne_le Q (by positivity) (by linarith [(abs_le.1 near).1])
      _ ≤ Real.exp (-3) := by
          rw [Real.exp_le_exp, div_pow, sq_abs]
          linarith [mul_le_mul_of_nonneg_left κ_le (Nat.cast_nonneg (α := ℝ) Q)]
      _ ≤ 1 / 20 := by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) twenty
  have wrong : (ν.bind fun W => vote Q (A W)).pr (¬· = c) ≤ 1 / 20 + _ :=
    ν.ex_le_add_pr (by norm_num) (fun _ => Law.pr_le_one _ _) bad_coins
  rw [Law.pr_not] at wrong
  linarith

/-- A vote tells apart two inputs on which the estimated quantity has opposite signs. -/
theorem vote_separates {ν ν' : Law X} {A : X → Law F2} (runs : 24 ≤ Q * κ)
    (clear : 16 * squaredError ν A f + κ ≤ f ^ 2) (clear' : 16 * squaredError ν' A (-f) + κ ≤ f ^ 2) :
    2 / 5 ≤ |(ν.bind fun W => vote Q (A W)).pr (· = 1) - (ν'.bind fun W => vote Q (A W)).pr (· = 1)| := by
  wlog nonneg : 0 ≤ f generalizing ν ν' f
  · rw [abs_sub_comm]
    exact this (f := -f) (by rwa [neg_sq]) (by rwa [neg_neg, neg_sq]) (by linarith [not_le.1 nonneg])
  have rejects := vote_follows_sign (c := 0) (by simp [abs_of_nonneg nonneg]) runs clear
  have accepts := vote_follows_sign (c := 1) (f := -f) (by simp [abs_of_nonneg nonneg]) runs (neg_sq f ▸ clear')
  rw [pr_eq_of_meanSign, bitSign_zero, meanSign_eq] at rejects
  exact le_abs.2 (.inr (by linarith))

/-! ## From a few bits to one -/

/-- If changing the bits in `V` changes `g` by more than `#V * δ`, then on the way some single bit changes it by more
than `δ`. -/
theorem exists_sensitive_bit {α : Type} [DecidableEq α] (g : (α → F2) → ℝ) {V : Finset α} {x y : α → F2} {δ : ℝ}
    (nonneg : 0 ≤ δ) (agree : ∀ v ∉ V, x v = y v) (gap : #V * δ < |g x - g y|) :
    ∃ u ∈ V, ∃ ξ : α → F2, (∀ v ∉ V, ξ v = x v) ∧ δ < |g (update ξ u 1) - g (update ξ u 0)| := by
  induction V using Finset.induction_on generalizing y with
  | empty => simp [funext fun v => agree v (notMem_empty v)] at gap
  | insert u V new ih =>
    by_cases last : δ < |g (update y u 1) - g (update y u 0)|
    · exact ⟨u, mem_insert_self u V, y, fun v hv => (agree v hv).symm, last⟩
    have step (c c' : F2) : |g (update y u c) - g (update y u c')| ≤ δ := by
      obtain rfl | rfl := F2.eq_zero_or_one c <;> obtain rfl | rfl := F2.eq_zero_or_one c'
      exacts [by simpa, abs_sub_comm (g _) _ ▸ not_lt.1 last, not_lt.1 last, by simpa]
    have rest : #V * δ < |g x - g (update y u (x u))| := by
      have := step (x u) (y u)
      rw [update_eq_self] at this
      rw [card_insert_of_notMem new, Nat.cast_succ] at gap
      linarith [abs_sub_le (g x) (g (update y u (x u))) (g y)]
    obtain ⟨u', mem, ξ, outside, sensitive⟩ := ih (fun v hv => by by_cases h : v = u <;> simp [h, agree v, hv]) rest
    exact ⟨u', mem_insert_of_mem mem, ξ, fun v hv => outside v fun h => hv (mem_insert_of_mem h), sensitive⟩

end SparseSearchToDecision
