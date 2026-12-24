import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# One query at a time

Given the trace `τ` so far, the oracle has the law `given μ τ`, whatever strategy chose the queries. So an adaptive algorithm can
be analyzed by bounding what one more query achieves. The results here hold for every law of the oracle. The files on random
oracles and permutations say what `given μ τ` answers next.
-/

noncomputable section
namespace Cryptography

variable {Q R α : Type} {μ : Law (Q → R)} {τ : List (Q × R)} {n : ℕ}

/-- The law of the oracle, given that it agrees with `τ`. -/
def given (μ : Law (Q → R)) (τ : List (Q × R)) : Law (Q → R) := μ.cond (Agrees · τ)

/-- Some oracle that can occur agrees with `τ`. -/
def Possible (μ : Law (Q → R)) (τ : List (Q × R)) : Prop := ∃ O ∈ μ.support, Agrees O τ

theorem Possible.pos (h : Possible μ τ) : 0 < μ.pr (Agrees · τ) := Law.pr_pos_iff.2 h

theorem possible_nil (μ : Law (Q → R)) : Possible μ [] := let ⟨O, h⟩ := μ.support_nonempty; ⟨O, h, agrees_nil⟩

@[simp] theorem given_nil (μ : Law (Q → R)) : given μ [] = μ := Law.cond_eq_self fun _ _ => agrees_nil

theorem Possible.mem_support (h : Possible μ τ) {O : Q → R} : O ∈ (given μ τ).support ↔ O ∈ μ.support ∧ Agrees O τ :=
  Law.mem_support_cond h.pos

theorem Possible.snoc (h : Possible μ τ) {O : Q → R} (hO : O ∈ (given μ τ).support) (q : Q) :
    Possible μ (τ ++ [(q, O q)]) := ⟨O, (h.mem_support.1 hO).1, by simpa using (h.mem_support.1 hO).2⟩

/-- An old query gets its old answer. -/
theorem Possible.given_map_of_mem (h : Possible μ τ) {q : Q} {r : R} (old : (q, r) ∈ τ) :
    (given μ τ).map (· q) = Law.pure r :=
  (Law.map_congr_support _ fun _ hO => (h.mem_support.1 hO).2 _ old).trans (Law.map_const _ r)

/-- First draw the answer to `q`, and then the rest of the oracle. -/
theorem Possible.ex_given (h : Possible μ τ) (q : Q) (φ : R → (Q → R) → ℝ) :
    ((given μ τ).ex fun O => φ (O q) O) = (given μ τ).ex fun O => (given μ (τ ++ [(q, O q)])).ex (φ (O q)) := by
  rw [← Law.ex_ex_cond (given μ τ) (· q) φ, Law.ex_map]
  refine Law.ex_congr_support _ fun O hO => ?_
  have pos := (h.snoc hO q).pos
  simp only [given, agrees_append, agrees_cons, agrees_nil, and_true] at pos ⊢
  rw [Law.cond_cond pos]

namespace QueryAlg
variable {A : QueryAlg Q R α}

/-- At the end of a run, the oracle can be drawn afresh from among those that agree with the trace. -/
theorem ex_given_trace (A : QueryAlg Q R α) (μ : Law (Q → R)) (φ : α → List (Q × R) → (Q → R) → ℝ) :
    (μ.ex fun O => φ (A.run O) (A.trace O) O) = μ.ex fun O => (given μ (A.trace O)).ex (φ (A.run O) (A.trace O)) := by
  rw [← Law.ex_ex_cond μ (A.trace ·) fun _ O => φ (A.run O) (A.trace O) O, Law.ex_map]
  refine Law.ex_congr_support _ fun O hO => ?_
  simp only [trace_eq_iff]
  refine Law.ex_congr_support (given μ _) fun O' hO' => ?_
  have e := trace_eq_iff.2 ((Possible.mem_support ⟨O, hO, A.agrees_trace O⟩).1 hO').2
  rw [e, run_eq_of_trace_eq e]

/-- **The potential method.** `Φ m τ` bounds the expected payoff `φ` when the trace so far is `τ` and `m` is left to spend, provided
that it bounds the payoff of stopping and does not grow, on average, with any query. -/
theorem CostsAtMost.ex_le_potential {cost : Q → ℕ} (hA : A.CostsAtMost cost n) {φ : List (Q × R) → ℝ}
    (Φ : ℕ → List (Q × R) → ℝ)
    (stop : ∀ m τ, Possible μ τ → (τ.map (cost ·.1)).sum + m = n → φ τ ≤ Φ m τ)
    (step : ∀ m τ q, Possible μ τ → (τ.map (cost ·.1)).sum + (m + cost q) = n →
      ((given μ τ).ex fun O => Φ m (τ ++ [(q, O q)])) ≤ Φ (m + cost q) τ) :
    (μ.ex fun O => φ (A.trace O)) ≤ Φ n [] := by
  suffices h : ∀ (B : QueryAlg Q R α) m τ, B.CostsAtMost cost m → Possible μ τ → (τ.map (cost ·.1)).sum + m = n →
      ((given μ τ).ex fun O => φ (τ ++ B.trace O)) ≤ Φ m τ by
    simpa using h A n [] hA (possible_nil μ) (by simp)
  intro B
  induction B with
  | ret a => exact fun m τ _ hτ total => by simpa using stop m τ hτ total
  | ask q k ih =>
    intro m τ hB hτ total
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hB.1
    refine (hτ.ex_given q fun r O => φ (τ ++ (q, r) :: (k r).trace O)).trans_le
      ((Law.ex_mono_support _ fun O hO => ?_).trans (step m τ q hτ total))
    simpa using ih (O q) m _ (by simpa using hB.2 (O q)) (hτ.snoc hO q) (by simp; omega)

/-- The potential method when every query costs 1. -/
theorem AtMost.ex_le_potential (hA : A.AtMost n) {φ : List (Q × R) → ℝ} (Φ : ℕ → List (Q × R) → ℝ)
    (stop : ∀ m τ, Possible μ τ → τ.length + m = n → φ τ ≤ Φ m τ)
    (step : ∀ m τ q, Possible μ τ → τ.length + (m + 1) = n →
      ((given μ τ).ex fun O => Φ m (τ ++ [(q, O q)])) ≤ Φ (m + 1) τ) :
    (μ.ex fun O => φ (A.trace O)) ≤ Φ n [] :=
  (atMost_iff_costsAtMost.1 hA).ex_le_potential Φ (fun m τ h e => stop m τ h (by simpa using e))
    fun m τ q h e => step m τ q h (by simpa using e)

/-- One step of a union bound: a potential of the form `[bad] + c`. -/
private theorem union_step {bad : List (Q × R) → Prop} [DecidablePred bad] {q : Q} {p c : ℝ} (nonneg : 0 ≤ p)
    (h : ¬bad τ → ((given μ τ).pr fun O => bad (τ ++ [(q, O q)])) ≤ p) :
    ((given μ τ).ex fun O => (if bad (τ ++ [(q, O q)]) then 1 else 0) + c) ≤ (if bad τ then 1 else 0) + (p + c) := by
  rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
  split_ifs with old
  · linarith [(given μ τ).pr_le_one fun O => bad (τ ++ [(q, O q)])]
  · linarith [h old]

/-- **The adaptive union bound.** Query number `i`, counted from 0, makes a good trace bad with probability at most `p i`. -/
theorem AtMost.pr_bad_le_sum (hA : A.AtMost n) {bad : List (Q × R) → Prop} (start : ¬bad []) {p : ℕ → ℝ}
    (nonneg : ∀ i < n, 0 ≤ p i)
    (step : ∀ τ q, Possible μ τ → τ.length < n → ¬bad τ → ((given μ τ).pr fun O => bad (τ ++ [(q, O q)])) ≤ p τ.length) :
    (μ.pr fun O => bad (A.trace O)) ≤ ∑ i ∈ Finset.range n, p i := by
  classical
  rw [Law.pr_eq]
  refine (hA.ex_le_potential (φ := fun τ => if bad τ then 1 else 0)
    (fun m τ => (if bad τ then 1 else 0) + ∑ i ∈ Finset.range m, p (τ.length + i)) ?_ ?_).trans (by simp [start])
  · exact fun m τ _ e => le_add_of_nonneg_right
      (Finset.sum_nonneg fun i hi => nonneg _ (by have := Finset.mem_range.1 hi; omega))
  · intro m τ q hτ e
    have split : ∑ i ∈ Finset.range (m + 1), p (τ.length + i) = p τ.length + ∑ i ∈ Finset.range m, p (τ.length + 1 + i) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [add_zero, add_assoc, add_comm 1]
    simp only [List.length_append, List.length_singleton, split]
    exact union_step (nonneg _ (by omega)) (step τ q hτ (by omega))

/-- The adaptive union bound with the same bound for every query. -/
theorem AtMost.pr_bad_le (hA : A.AtMost n) {bad : List (Q × R) → Prop} (start : ¬bad []) {p : ℝ} (nonneg : 0 ≤ p)
    (step : ∀ τ q, Possible μ τ → τ.length < n → ¬bad τ → ((given μ τ).pr fun O => bad (τ ++ [(q, O q)])) ≤ p) :
    (μ.pr fun O => bad (A.trace O)) ≤ n * p := by
  simpa using hA.pr_bad_le_sum (p := fun _ => p) start (fun _ _ => nonneg) step

/-- The adaptive union bound when the risk of a query is proportional to its cost. -/
theorem CostsAtMost.pr_bad_le {cost : Q → ℕ} (hA : A.CostsAtMost cost n) {bad : List (Q × R) → Prop} (start : ¬bad [])
    {p : ℝ} (nonneg : 0 ≤ p)
    (step : ∀ τ q, Possible μ τ → (τ.map (cost ·.1)).sum + cost q ≤ n → ¬bad τ →
      ((given μ τ).pr fun O => bad (τ ++ [(q, O q)])) ≤ cost q * p) :
    (μ.pr fun O => bad (A.trace O)) ≤ n * p := by
  classical
  rw [Law.pr_eq]
  refine (hA.ex_le_potential (φ := fun τ => if bad τ then 1 else 0)
    (fun m τ => (if bad τ then 1 else 0) + m * p) ?_ ?_).trans (by simp [start])
  · exact fun m τ _ _ => le_add_of_nonneg_right (by positivity)
  · intro m τ q hτ e
    exact (union_step (by positivity) (step τ q hτ (by omega))).trans_eq (by push_cast; ring)

/-- **Many successes.** Each query raises a counter by at most 1, and does so with probability at most `p`. -/
theorem AtMost.pr_count_ge_le (hA : A.AtMost n) {count : List (Q × R) → ℕ} (start : count [] = 0)
    (slow : ∀ τ e, count (τ ++ [e]) ≤ count τ + 1) {p : ℝ} (nonneg : 0 ≤ p)
    (step : ∀ τ q, Possible μ τ → τ.length < n → ((given μ τ).pr fun O => count τ < count (τ ++ [(q, O q)])) ≤ p) (k : ℕ) :
    (μ.pr fun O => k ≤ count (A.trace O)) ≤ n.choose k * p ^ k := by
  classical
  -- The bound when `m` queries are left and at least `j` more successes are needed.
  suffices h : ∀ (B : QueryAlg Q R α) m τ j, B.AtMost m → Possible μ τ → τ.length + m = n →
      ((given μ τ).pr fun O => count τ + j ≤ count (τ ++ B.trace O)) ≤ m.choose j * p ^ j by
    simpa [start] using h A n [] k hA (possible_nil μ) (by simp)
  intro B
  induction B with
  | ret a =>
    rintro m τ (_ | j) _ _ _
    · simp
    · exact (Law.pr_eq_zero _ fun _ => by simp).trans_le (by positivity)
  | ask q k ih =>
    rintro m τ (_ | j) hB hτ total
    · simpa using Law.pr_le_one _ _
    obtain _ | m := m
    · simp at hB
    have next O (hO : O ∈ (given μ τ).support) :
        ((given μ (τ ++ [(q, O q)])).pr fun O' => count τ + (j + 1) ≤ count (τ ++ (q, O q) :: (k (O q)).trace O')) ≤
          (if count τ < count (τ ++ [(q, O q)]) then 1 else 0) * (m.choose j * p ^ j) + m.choose (j + 1) * p ^ (j + 1) := by
      have bound i := ih (O q) m _ i (atMost_ask_succ.1 hB _) (hτ.snoc hO q) (by simp; omega)
      simp only [List.append_assoc, List.singleton_append] at bound
      have := slow τ (q, O q)
      split_ifs with hit
      · rw [one_mul]
        exact ((Law.pr_mono _ fun _ h => by omega).trans (bound j)).trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_mul, zero_add]
        exact (Law.pr_mono _ fun _ h => by omega).trans (bound (j + 1))
    refine (hτ.ex_given q fun r O => (Law.pure O).pr fun O' =>
      count τ + (j + 1) ≤ count (τ ++ (q, r) :: (k r).trace O')).trans_le ((Law.ex_mono_support _ next).trans ?_)
    rw [Law.ex_add, Law.ex_const, Law.ex_mul_const, ← Law.pr_eq, Nat.choose_succ_succ']
    have := mul_le_mul_of_nonneg_right (step τ q hτ (by omega)) (show 0 ≤ (m.choose j : ℝ) * p ^ j by positivity)
    push_cast
    rw [pow_succ]
    linarith

end QueryAlg
end Cryptography
