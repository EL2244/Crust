import CollisionMemory.Moments.Repeats
import CollisionMemory.Moments.Resampling
import CollisionMemory.Surroundings.AtZero

/-!
# Moments of iterated differences (Lemma 6.3)

The sensitivity `Σ_k` measures how strongly a state depends on `k` positions jointly. It is of order `d ^ k` for an algorithm that
reads `d` positions. In root mean square and up to logarithms, no quantum algorithm with `d` queries achieves more.

The paper repeats the proof of the memory paper for its law `μ`. At `θ = 0` our input is uniform, so we can import the Lean form
of that paper's Lemma 10.6. It is sharper, and `Δ` has one logarithm here where the paper has two.
-/

noncomputable section
namespace AdviceCollisions
open Finset Shared.Quantum CollisionMemory CollisionMemory.Moments
variable {X Γ E : Type} [Fintype X] [DecidableEq X] [LinearOrder Γ] [Nonempty Γ] [Fintype E]

/-- An algorithm with `d` quantum queries behaves as if it had read `Δ d` positions. -/
def Δ (d : ℕ) : ℝ := d * (4 / 3 * Real.logb 2 d + 15)

theorem Δ_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Δ d :=
  mul_nonneg d.cast_nonneg (by linarith [Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 hd : (1 : ℝ) ≤ d)])

/-- Joining a cluster either leaves the value of a position alone or replaces it. So `Σ_k` is at most the sum of the differences
that always replace it. A position that occurs for several indices gets the value of one of them. -/
theorem sensitivity_le_replaced (Ψ : HistorySum X Γ E) {k : ℕ} (y : Fin k → Γ) :
    ∃ new : Finset (Fin k) → Γ, (∀ A, A ≠ ∅ → ∃ i ∈ A, new A = y i) ∧ ∀ g : X → Γ,
      sensitivity k y (fun g => Ψ (product fun j => always (g j))) g ≤ ∑ J : Fin k → X, normSq (Ψ (product (changed g new J))) := by
  have pick (A : Finset (Fin k)) : ∃ v : Γ, A ≠ ∅ → lowest y A = v ∧ ∃ i ∈ A, v = y i := by
    by_cases empty : A = ∅
    · exact ⟨Classical.arbitrary Γ, fun ne => absurd empty ne⟩
    · obtain ⟨i, mem, eq⟩ := exists_mem_eq_inf A (nonempty_iff_ne_empty.2 empty) fun i => (y i : WithTop Γ)
      exact ⟨y i, fun _ => ⟨eq, i, mem, rfl⟩⟩
  choose new is_lowest chosen using pick
  refine ⟨new, chosen, fun g => ?_⟩
  refine (sensitivity_le Ψ k y (fun _ => always) g).trans (sum_le_sum fun J _ => normSq_product_le Ψ fun j => ?_)
  by_cases empty : block J j = ∅
  · exact ⟨1, norm_one.le, by rw [changed, ite_eq_left empty, empty, one_smul]; rfl⟩
  rw [changed, ite_eq_right empty, is_lowest _ empty]
  change ∃ s : ℂ, ‖s‖ ≤ 1 ∧ always (max (g j) (new (block J j))) - always (g j) = _
  rcases le_total (g j) (new (block J j)) with le | le
  · exact ⟨1, norm_one.le, by rw [max_eq_right le, one_smul]⟩
  · exact ⟨0, by simp, by rw [max_eq_left le, sub_self, zero_smul]⟩

/-- **Lemma 6.3.** The memory is not bounded here. -/
theorem ex_sensitivity_sq_le [Fintype Γ] {d D : ℕ} {G : (X → Γ) → Ket E} (state : QueryState d D G) (hd : 1 ≤ d) (k : ℕ) :
    ((unif (Fin k → Γ)).ex fun y => (unif (X → Γ)).ex fun g => sensitivity k y G g ^ 2) ≤ Real.exp 2 * (Δ d ^ 2) ^ k := by
  obtain ⟨A, t, V, t_le, -, isometry, rfl⟩ := state
  choose new chosen replaced using sensitivity_le_replaced (k := k) (V.mulVecLin.comp (run A t))
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, isometry.normSq_mulVec, run_always] at replaced
  have moment := ex_sum_changed_sq_le A t_le le_rfl hd chosen
  rw [Fintype.card_fin, Nat.cast_one, div_one] at moment
  refine le_trans (Law.ex_mono _ fun y => Law.ex_mono _ fun g =>
    pow_le_pow_left₀ (Surroundings.sensitivity_nonneg _ _ _ _) (replaced y g) 2) ?_
  exact moment.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (by positivity))

end AdviceCollisions
