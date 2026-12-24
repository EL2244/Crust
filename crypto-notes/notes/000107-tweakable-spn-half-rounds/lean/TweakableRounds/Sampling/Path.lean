import TweakableRounds.Sampling.Backward

/-!
# The backward path of one query (Definition 5.7)

When the unknown entries are drawn at random, the states of a backward run form a Markov chain with doubly stochastic transitions.
The query is joined with a probability that depends only on whether this run is blocked.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting

variable {τ : Setting} {o : Outcome τ} {j : τ.ι} {i k : ℕ} {S S' : τ.SBoxes} {v : τ.State}

namespace Outcome

/-- One round backward, from the output of round `i + 1` to the output of round `i`, if the S-box is `π`. -/
def undo (o : Outcome τ) (j : τ.ι) (i : ℕ) (π : Perm τ.X) : Perm τ.State := (blockwise π * o.T i (τ.t j)).symm

/-- The states of the run with the tweak of `j` that has the state `v` in round `i`. -/
def run (o : Outcome τ) (j : τ.ι) (i : ℕ) (v : τ.State) (S : τ.SBoxes) (k : ℕ) : τ.State :=
  τ.upTo o.T S (τ.t j) k ((τ.upTo o.T S (τ.t j) i).symm v)

/-- The state in round `r` from which the backward path of `j` starts. -/
abbrev last (o : Outcome τ) (j : τ.ι) : τ.State := (o.T τ.r (τ.t j)).symm (τ.y j)

theorem undo_apply (π : Perm τ.X) : o.undo j i π v = (o.T i (τ.t j)).symm (π.symm ∘ v) := rfl

@[simp] theorem run_self : o.run j i v S i = v := apply_symm_apply _ _

theorem run_succ : o.run j (i + 1) v S = o.run j i (o.undo j i (S (i + 1)) v) S := rfl

/-- A backward run depends only on the S-boxes that it has passed. -/
theorem run_congr (le : k ≤ i) (same : ∀ k', k < k' → k' ≤ i → S' k' = S k') : o.run j i v S' k = o.run j i v S k := by
  induction i, le using Nat.le_induction generalizing v with
  | base => simp
  | succ i le ih => rw [run_succ, run_succ, same _ (by omega) le_rfl, ih fun k' lt _ => same k' lt (by omega)]

/-- The network joins a query if and only if its backward run meets its forward run, in any one round. -/
theorem joins_iff (k : ℕ) : τ.Joins o.T S j ↔ o.run j τ.r (o.last j) S k = τ.output o.T S j k := by
  rw [run, output, (Equiv.injective _).eq_iff, symm_apply_eq, symm_apply_eq]
  exact eq_comm

end Outcome

namespace History

variable (h : History o)

/-- The state in round `i` of a backward path that has the state `v` in round `i + 1`. -/
def back (j : τ.ι) (i : ℕ) (v : τ.State) : Law τ.State := (extension (h.known (i + 1)) (h.S (i + 1))).map (o.undo j i · v)

/-- The backward path from the state `v` in round `i`. -/
def path (j : τ.ι) (i : ℕ) (v : τ.State) : Law (ℕ → τ.State) := h.fill.map (o.run j i v)

/-- The probability that this path arrives at a fresh output in round `m j`. -/
def unblocked (j : τ.ι) (i : ℕ) (v : τ.State) : ℝ := (h.path j i v).pr fun p => Fresh (h.known (o.m j)) (p (o.m j))

/-- The probability φⱼ that the join of `j` is not blocked. -/
abbrev φ (j : τ.ι) : ℝ := h.unblocked j τ.r (o.last j)

variable {h}

theorem ex_fill_update (hi : i < τ.r) (φ : τ.SBoxes → ℝ) :
    h.fill.ex φ = (extension (h.known (i + 1)) (h.S (i + 1))).ex fun π => h.fill.ex fun S => φ (update S (i + 1) π) :=
  ex_independent_update (μ := fun i => extension (h.known i) (h.S i)) (mem_Icc.2 ⟨Nat.le_add_left 1 i, hi⟩) φ

/-- The Markov property. -/
theorem ex_path_succ (hi : i < τ.r) {F : (ℕ → τ.State) → ℝ} (G : τ.State → (ℕ → τ.State) → ℝ)
    (split : ∀ p p', p (i + 1) = v → (∀ k ≤ i, p k = p' k) → F p = G (p' i) p') :
    (h.path j (i + 1) v).ex F = (h.back j i v).ex fun v' => (h.path j i v').ex (G v') := by
  refine (ex_fill_update hi _).trans ?_
  refine Law.ex_congr _ fun π => Law.ex_congr _ fun S => ?_
  refine (split _ (o.run j i (o.undo j i π v) S) Outcome.run_self fun k le => ?_).trans (by simp)
  rw [Outcome.run_succ, update_self]
  exact Outcome.run_congr le fun k' _ _ => update_of_ne (by omega) _ _

/-- The transitions are doubly stochastic. -/
theorem sum_back (φ : τ.State → ℝ) : ∑ v, (h.back j i v).ex φ = ∑ v, φ v :=
  (sum_ex_symm_comp _ fun u => φ ((o.T i (τ.t j)).symm u)).trans (Equiv.sum_comp _ φ)

/-- **Lemma 5.8,** for one round: after a fresh state, no state has probability above `θ`. The later rounds follow by `sum_back`. -/
theorem Next.back_le_of_fresh (next : h.Next j) (hi : o.m j ≤ i) (fresh : Fresh (h.known (i + 1)) v) {φ : τ.State → ℝ}
    (nonneg : ∀ v, 0 ≤ φ v) : (h.back j i v).ex φ ≤ τ.θ * ∑ v, φ v := by
  rw [← Equiv.sum_comp (o.T i (τ.t j)).symm φ]
  exact τ.ex_le_of_fresh (next.room (by omega)) fresh _ fun u => nonneg ((o.T i (τ.t j)).symm u)

theorem unblocked_self : h.unblocked j (o.m j) v = if Fresh (h.known (o.m j)) v then 1 else 0 := by
  split_ifs with fresh <;> simp [unblocked, path, fresh]

theorem unblocked_succ (le : o.m j ≤ i) (hi : i < τ.r) : h.unblocked j (i + 1) v = (h.back j i v).ex (h.unblocked j i) :=
  ex_path_succ hi _ fun p p' _ same => by simp only [same _ le]

/-- **A blocked join costs nothing.** Given the backward path, the S-box of round `m j` makes the join with probability 0 if
the path is blocked, and otherwise with probability one over the number of fresh outputs. -/
theorem Next.ex_joins (next : h.Next j) {F : (ℕ → τ.State) → ℝ}
    (depends : ∀ p p', (∀ k, o.m j ≤ k → k ≤ τ.r → p k = p' k) → F p = F p') :
    (h.fill.ex fun S => open Classical in if τ.Joins o.T S j then F (τ.output o.T S j) else 0) =
      ((h.path j τ.r (o.last j)).ex fun p => if Fresh (h.known (o.m j)) (p (o.m j)) then F p else 0) /
        freshCount (h.known (o.m j)) τ.w := by
  obtain ⟨i, m⟩ : ∃ i, o.m j = i + 1 := ⟨o.m j - 1, by have := o.one_le_m j; omega⟩
  have hi : i + 1 ≤ τ.r := m ▸ o.m_le j
  have fresh := next.fresh_input
  rw [m] at fresh depends ⊢
  refine (ex_fill_update hi _).trans ?_
  rw [Law.ex_comm, ← Law.ex_div_const]
  refine h.fill.ex_congr_support fun S hS => ?_
  have above (π k) (hk : i + 1 ≤ k) (le : k ≤ τ.r) : o.run j τ.r (o.last j) (update S (i + 1) π) k = o.run j τ.r (o.last j) S k :=
    Outcome.run_congr le fun _ _ _ => update_of_ne (by omega) _ _
  have below (π) : τ.output o.T (update S (i + 1) π) j i = h.state j i :=
    (output_congr (fun _ _ => rfl) (fun _ _ => update_of_ne (by omega) _ _) j).trans
      ((allows_of_mem_fill hS).output_eq (by omega) (.inl (by omega)))
  have joins (π) : τ.Joins o.T (update S (i + 1) π) j ↔
      π.symm ∘ o.run j τ.r (o.last j) S (i + 1) = o.T i (τ.t j) (h.state j i) := by
    rw [Outcome.joins_iff (i + 1), above π _ le_rfl hi, output_succ, below, update_self]
    exact (blockwise π).symm_apply_eq.symm
  trans ((extension (h.known (i + 1)) (h.S (i + 1))).pr fun π =>
    π.symm ∘ o.run j τ.r (o.last j) S (i + 1) = o.T i (τ.t j) (h.state j i)) * F (o.run j τ.r (o.last j) S)
  · rw [Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_congr _ fun π => ?_
    by_cases join : τ.Joins o.T (update S (i + 1) π) j
    · rw [ite_eq_left join, ite_eq_left ((joins π).1 join), one_mul]
      exact depends _ _ fun k hk le => ((Outcome.joins_iff k).1 join).symm.trans (above π k hk le)
    · rw [ite_eq_right join, ite_eq_right (mt (joins π).2 join), zero_mul]
  · rw [Fresh.pr_extension_join (u := o.T i (τ.t j) (h.state j i)) fresh, Law.ex_pure]
    split_ifs <;> ring

theorem Next.le_freshCount (next : h.Next j) (hi : o.m j ≤ i) : (1 - τ.ε) * τ.N ^ τ.w ≤ freshCount (h.known i) τ.w := by
  simpa using τ.le_freshCount 1 (by simpa using next.room hi)

theorem Next.freshCount_pos (next : h.Next j) (hi : o.m j ≤ i) : (0 : ℝ) < freshCount (h.known i) τ.w :=
  (mul_pos τ.one_sub_ε_pos (pow_pos τ.N_pos _)).trans_le (next.le_freshCount hi)

theorem Next.pr_joins (next : h.Next j) : h.fill.pr (τ.Joins o.T · j) = h.φ j / freshCount (h.known (o.m j)) τ.w := by
  rw [φ, unblocked, (h.path ..).pr_eq]
  exact next.ex_joins (F := fun _ => 1) fun _ _ _ => rfl

/-- The step for `j` samples its backward path conditioned on not being blocked. -/
theorem Next.φ_mul_step_le (next : h.Next j) {M : History o → ℝ} {F : (ℕ → τ.State) → ℝ}
    (depends : ∀ p p', (∀ k, o.m j ≤ k → k ≤ τ.r → p k = p' k) → F p = F p')
    (le : ∀ S, h.Allows S → M (h.after j S) ≤ F (τ.output o.T S j)) :
    h.φ j * (h.step j).ex M ≤ (h.path j τ.r (o.last j)).ex fun p => if Fresh (h.known (o.m j)) (p (o.m j)) then F p else 0 := by
  classical
  rw [← div_le_div_iff_of_pos_right (next.freshCount_pos le_rfl), ← next.ex_joins depends, mul_div_right_comm, ← next.pr_joins,
    step, Law.ex_map, Law.pr_mul_ex_cond]
  exact h.fill.ex_mono_support fun S hS => by split_ifs; exacts [le S (allows_of_mem_fill hS), le_rfl]

end History
end TweakableRounds
