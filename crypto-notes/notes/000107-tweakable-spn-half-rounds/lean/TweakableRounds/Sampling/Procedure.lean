import TweakableRounds.Sampling.Bias

/-!
# The procedure and its abort rules (Section 6.4)

As in the paper, the procedure stops as soon as some query is bad. The paper also aborts when the errors so far sum to more than
1/4. We abort before each step with probability equal to its error instead. That needs no running total, and in Section 7 the lost
probability pays for the conditioning in that same step.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting

variable {τ : Setting} {o : Outcome τ} {j : τ.ι} {k : ℕ}

namespace History

variable (h : History o)

/-- The probability that the step for `j` is carried out. -/
def survival (j : τ.ι) : ℝ := max 0 (1 - h.error j)

/-- Try to complete `j`. A bad history stays as it is, and `none` is an abort. -/
def attempt (j : τ.ι) : Law (Option (History o)) :=
  if h.Bad then .pure (some h) else (coin (h.survival j)).bind fun go => if go then (h.step j).map some else .pure none

variable {h}

theorem survival_nonneg : 0 ≤ h.survival j := le_max_left _ _

theorem ex_attempt (φ : History o → ℝ) :
    (h.attempt j).ex (·.elim 0 φ) = if h.Bad then φ h else h.survival j * (h.step j).ex φ := by
  rw [attempt]
  split_ifs
  · rfl
  · simp [ex_coin survival_nonneg (max_le zero_le_one (sub_le_self _ error_nonneg))]

theorem Next.survival_mul_fair_le (next : h.Next j) : h.survival j * h.fair j ≤ h.φ j := by
  rw [survival, _root_.max_def]
  split_ifs
  exacts [next.one_sub_error_le, (zero_mul _).trans_le (Law.pr_nonneg _ _)]

theorem Next.survival_mul_le (next : h.Next j) : h.survival j * (1 - τ.ε) ≤ h.φ j :=
  (mul_le_mul_of_nonneg_left next.le_fair survival_nonneg).trans next.survival_mul_fair_le

end History

namespace Outcome

variable (o)

/-- A query outside `A` that got as far as any other outside `A`. -/
def furthest (A : Finset τ.ι) : τ.ι := Classical.epsilon fun j => j ∉ A ∧ ∀ ℓ, o.m j < o.m ℓ → ℓ ∈ A

/-- The first `k` queries in order of nonincreasing `m`. -/
def first : ℕ → Finset τ.ι
  | 0 => ∅
  | k + 1 => insert (o.furthest (first k)) (first k)

/-- The query that comes after those. -/
def order (k : ℕ) : τ.ι := o.furthest (o.first k)

/-- The history after `k` attempts. -/
def stage : ℕ → Law (Option (History o))
  | 0 => .pure (some o.start)
  | k + 1 => (stage k).bind (·.elim (.pure none) (·.attempt (o.order k)))

/-- The mean of `φ` after `k` attempts, where an abort counts as zero. -/
def mean (k : ℕ) (φ : History o → ℝ) : ℝ := (o.stage k).ex (·.elim 0 φ)

/-- The probability of the event Bad. -/
def badChance : ℝ := o.mean τ.q fun h => if h.Bad then 1 else 0

/-- The expected error of the query in place `k`, which counts as zero if the procedure does not reach it. -/
def meanError (k : ℕ) : ℝ := o.mean k fun h => if h.Bad then 0 else h.error (o.order k)

variable {o}

private theorem furthest_spec {A : Finset τ.ι} (h : #A < τ.q) : o.furthest A ∉ A ∧ ∀ ℓ, o.m (o.furthest A) < o.m ℓ → ℓ ∈ A := by
  obtain ⟨j, hj, max⟩ := Aᶜ.exists_max_image o.m (card_pos.1 (by rw [card_compl]; exact Nat.sub_pos_of_lt h))
  exact Classical.epsilon_spec (p := fun j => j ∉ A ∧ ∀ ℓ, o.m j < o.m ℓ → ℓ ∈ A)
    ⟨j, mem_compl.1 hj, fun ℓ lt => not_not.1 fun hℓ => not_le.2 lt (max ℓ (mem_compl.2 hℓ))⟩

theorem card_first (hk : k ≤ τ.q) : #(o.first k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [first, card_insert_of_notMem (furthest_spec ((ih (by omega)).trans_lt hk)).1, ih (by omega)]

theorem order_spec (hk : k < τ.q) : o.order k ∉ o.first k ∧ ∀ ℓ, o.m (o.order k) < o.m ℓ → ℓ ∈ o.first k :=
  furthest_spec ((card_first hk.le).trans_lt hk)

theorem order_injOn : Set.InjOn o.order (range τ.q) := by
  have earlier {k k'} (lt : k < k') : o.order k ∈ o.first k' :=
    monotone_nat_of_le_succ (f := o.first) (fun _ => subset_insert _ _) lt.nat_succ_le (mem_insert_self _ _)
  intro k hk k' hk' e
  exact le_antisymm (not_lt.1 fun lt => (order_spec (mem_range.1 hk)).1 (e ▸ earlier lt))
    (not_lt.1 fun lt => (order_spec (mem_range.1 hk')).1 (e ▸ earlier lt))

theorem next_order {h : History o} (valid : h.Valid) (hk : k < τ.q) (done : h.done = o.first k) : h.Next (o.order k) :=
  ⟨valid, done ▸ (order_spec hk).1, done ▸ (order_spec hk).2⟩

theorem mean_zero (φ : History o → ℝ) : o.mean 0 φ = φ o.start := rfl

theorem mean_succ (φ : History o → ℝ) :
    o.mean (k + 1) φ = o.mean k fun h => if h.Bad then φ h else h.survival (o.order k) * (h.step (o.order k)).ex φ :=
  (o.stage k).ex_congr fun
    | none => rfl
    | some _ => History.ex_attempt φ

theorem mean_const_mul (c : ℝ) (φ : History o → ℝ) : (o.mean k fun h => c * φ h) = c * o.mean k φ :=
  (Law.ex_congr _ fun h => by cases h <;> simp).trans (Law.ex_const_mul ..)

theorem mean_sub (φ ψ : History o → ℝ) : (o.mean k fun h => φ h - ψ h) = o.mean k φ - o.mean k ψ :=
  (Law.ex_congr _ fun h => by cases h <;> simp).trans (Law.ex_sub ..)

theorem mean_sum {α : Type} (s : Finset α) (φ : α → History o → ℝ) : (o.mean k fun h => ∑ a ∈ s, φ a h) = ∑ a ∈ s, o.mean k (φ a) :=
  (Law.ex_congr _ fun h => by cases h <;> simp).trans (Law.ex_sum ..)

theorem mean_ex {α : Type} (μ : Law α) (φ : α → History o → ℝ) : (o.mean k fun h => μ.ex (φ · h)) = μ.ex fun a => o.mean k (φ a) :=
  (Law.ex_congr _ fun h => by cases h <;> simp).trans (Law.ex_comm ..)

/-- Only valid histories occur, and those that are not bad have completed the first `k` queries. -/
theorem mean_mono (hk : k ≤ τ.q) {φ ψ : History o → ℝ} (le : ∀ h : History o, h.Valid → (¬h.Bad → h.done = o.first k) → φ h ≤ ψ h) :
    o.mean k φ ≤ o.mean k ψ := by
  induction k generalizing φ ψ with
  | zero => exact le _ (History.start_valid o) fun _ => rfl
  | succ k ih =>
    rw [mean_succ, mean_succ]
    refine ih (by omega) fun h valid done => ?_
    split_ifs with bad
    · exact le h valid fun good => absurd bad good
    have next := next_order valid hk (done bad)
    rcases (h.survival_nonneg (j := o.order k)).eq_or_lt with zero | pos
    · simp [← zero]
    have joins : 0 < h.fill.pr (τ.Joins o.T · (o.order k)) := by
      rw [next.pr_joins]
      exact div_pos ((mul_pos pos τ.one_sub_ε_pos).trans_le next.survival_mul_le) (next.freshCount_pos le_rfl)
    refine mul_le_mul_of_nonneg_left ((h.fill.cond _).ex_mono_support fun S hS => ?_) pos.le
    obtain ⟨hS, joined⟩ := (Law.mem_support_cond joins).1 hS
    exact le _ (next.valid_after (History.allows_of_mem_fill hS) joined) fun _ => congrArg (insert _) (done bad)

end Outcome
end TweakableRounds
