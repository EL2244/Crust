import NoQuantumKEM.Background.Weights
import NoQuantumKEM.ClassicalKeys.TwoTrees
import Shared.Quantum.Queries.Search

/-!
# The points that Eve has not read go unnoticed

An algorithm that knows only what Eve knows cannot put much query weight on the unread points of `σ`, or else it would
give her a good guess. By the hybrid argument, it hardly matters to that algorithm whether `σ` is patched into a uniform
extension of `ρ`.
-/

namespace NoQuantumKEM.TwoTrees
open Finset

variable {X Y P K : Register} {t : TwoTrees X Y P K} {keys : (X → Y) → Law (P × K)} {η δ : ℝ} {n : ℕ}

theorem reprogram_secretTable_view (ω : (P × K) × (X → Y)) (U : X → Y) :
    reprogram (t.secretTable ω) (reprogram (t.view ω).2 U) = reprogram (t.secretTable ω) U := funext fun x => by
  by_cases asked : x ∈ (t.alice ω.1).asked ω.2
  · simp [secretTable, reprogram_leaf, asked]
  · simp [secretTable, view, reprogram_leaf, asked, mt (t.refines ω.1 ω.2 x) asked]

theorem reprogram_view_of_notMem {ω : (P × K) × (X → Y)} {x : X} (h : x ∉ t.unread ω) (U : X → Y) :
    reprogram (t.view ω).2 U x = reprogram (t.secretTable ω) U x := by
  have same : x ∈ (t.eve ω.1.1).asked ω.2 ↔ x ∈ (t.alice ω.1).asked ω.2 :=
    ⟨t.refines ω.1 ω.2 x, by simpa [mem_unread] using h⟩
  simp only [secretTable, view, reprogram_leaf, same]

/-- Of weights that depend only on Eve's view, at most a fraction `η` falls on unread points. -/
theorem Unguessable.ex_sum_le (hidden : t.Unguessable keys η) (a : P × Table X Y → X → ℝ) (nonneg : ∀ v x, 0 ≤ a v x)
    (total : ∀ v, ∑ x, a v x ≤ n) : (joint keys).ex (fun ω => ∑ x ∈ t.unread ω, a (t.view ω) x) ≤ n * η := by
  let given (v : P × Table X Y) := (joint keys).cond (t.view · = v)
  choose guess best using fun v => Finite.exists_max fun x => (given v).pr (x ∈ t.unread ·)
  have each (v) : (given v).ex (fun ω => ∑ x ∈ t.unread ω, a v x) ≤
      (given v).ex fun ω => n * if guess v ∈ t.unread ω then 1 else 0 :=
    calc _ = (given v).ex fun ω => ∑ x, a v x * if x ∈ t.unread ω then 1 else 0 := by simp
      _ = ∑ x, a v x * (given v).pr (x ∈ t.unread ·) := by simp only [Law.ex_sum, Law.ex_const_mul, Law.pr_eq]
      _ ≤ ∑ x, a v x * (given v).pr (guess v ∈ t.unread ·) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (best v x) (nonneg v x)
      _ ≤ _ := by
          rw [← sum_mul, Law.ex_const_mul, ← Law.pr_eq]
          exact mul_le_mul_of_nonneg_right (total v) (Law.pr_nonneg _ _)
  have all := ((joint keys).map t.view).ex_mono each
  rw [(joint keys).ex_ex_cond t.view fun v ω => ∑ x ∈ t.unread ω, a v x,
    (joint keys).ex_ex_cond t.view fun v ω => n * if guess v ∈ t.unread ω then 1 else 0,
    Law.ex_const_mul, ← Law.pr_eq] at all
  exact all.trans (mul_le_mul_of_nonneg_left (hidden guess) n.cast_nonneg)

/-- The hybrid argument between uniform extensions of `ρ` and of `ρ ∪ σ`, for an algorithm that knows Eve's view. -/
theorem Unguessable.hybrid (hidden : t.Unguessable keys (δ ^ 2 / n ^ 2)) (hn : 1 ≤ n) (hδ : 0 ≤ δ)
    {w : P × Table X Y → (X → Y) → X → ℝ} (weights : ∀ v, AreQueryWeights n (w v))
    {F F' : (P × K) × (X → Y) → (X → Y) → ℝ}
    (close : ∀ ω U, |F ω U - F' ω U| ≤
      hybridBound n (w (t.view ω)) (reprogram (t.view ω).2 U) (reprogram (t.secretTable ω) U)) :
    |(joint keys).ex (fun ω => (unif (X → Y)).ex fun U => F ω U) -
      (joint keys).ex fun ω => (unif (X → Y)).ex fun U => F' ω U| ≤ 2 * δ := by
  let μ := (joint keys).prod (unif (X → Y))
  let changed (ω : (P × K) × (X → Y)) (U : X → Y) : ℝ :=
    changedWeight (w (t.view ω) (reprogram (t.view ω).2 U)) (reprogram (t.view ω).2 U) (reprogram (t.secretTable ω) U)
  have light : μ.ex (fun p => changed p.1 p.2) ≤ n * (δ ^ 2 / n ^ 2) := by
    refine le_trans ((joint keys).ex_mono (φ := fun ω => (unif (X → Y)).ex (changed ω)) fun ω => ?_)
      (hidden.ex_sum_le (fun v x => (unif (X → Y)).ex fun U => w v (reprogram v.2 U) x)
        (fun v x => Law.ex_nonneg _ _ fun _ => (weights v).nonneg _ x) fun v => ?_) <;> rw [← Law.ex_sum]
    · exact Law.ex_mono _ fun U =>
        changedWeight_le_sum ((weights _).nonneg _) fun x read => reprogram_view_of_notMem read U
    · exact Law.ex_le_const _ fun _ => (weights v).sum_le _
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc _ ≤ 2 * √(μ.ex fun p => n * changed p.1 p.2) :=
        Shared.Quantum.abs_ex_sub_le_mul_sqrt μ (f := fun p => F p.1 p.2) (g := fun p => F' p.1 p.2) zero_le_two
          (fun _ => mul_nonneg n_pos.le (changedWeight_nonneg ((weights _).nonneg _) _ _)) fun p => close p.1 p.2
    _ ≤ 2 * √(n * (n * (δ ^ 2 / n ^ 2))) := by rw [Law.ex_const_mul]; gcongr
    _ = 2 * δ := by rw [show n * (n * (δ ^ 2 / n ^ 2)) = δ ^ 2 by field_simp, Real.sqrt_sq hδ]

end NoQuantumKEM.TwoTrees
