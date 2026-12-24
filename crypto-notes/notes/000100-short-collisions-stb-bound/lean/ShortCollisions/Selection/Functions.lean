import ShortCollisions.Selection.Lemma

/-!
# The selection lemma for the offline edges of a function

A function is only queried forwards, so every offline edge has the same answer in the extended sequence, and the sample executions
can be forgotten.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {X V ι H : Type} [Fintype X] [Fintype V] [Nonempty V] [Fintype ι] [Fintype H] {S T : ℕ} {L s : ℝ}

/-- The selector's preferences for the heads of the `S T` offline edges add up to about `T (S + s + |hint| + D)`. -/
theorem offline_preferences_le (range : SelectionRange (card X) (card V) S T L) (targets : card ι ≤ T) (small : card H ≤ exp L)
    (offline : Exploration (randomFunction X V) (Fin S × Fin T)) {μ : Law (X → V)} (dense : Dense μ s)
    (sel : (H → Prop) → Selector X V ι) (hint : (X → V) → H → Prop) :
    (μ.ex fun F => ∑ x, ind (offline.Reveals F x) * (randomFunction X V).preference (sel (hint F)) T F (F x)) ≤
      2 ^ 59 * L ^ 4 * T * (S + s + L * (μ.ex fun F => count (hint F)) + L * card ι) := by
  classical
  obtain ⟨samples, bound⟩ := hardToSelect_function range ι H targets small offline μ s dense sel hint
  refine (μ.ex_mono fun F => ?_).trans bound
  let E := (samples (hint F)).append offline
  have first (x : X) : ind (offline.Reveals F x) ≤ count fun i => E.New F i ∧ x = E.query F i :=
    ind_le (count_nonneg _) fun ⟨p, same⟩ => by
      obtain ⟨i, -, new, same'⟩ := E.exists_new F (.inr p)
      exact one_le_count (a := i) ⟨new, (Model.sameEdge_function F _ _).1 (same'.trans same)⟩
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (first x)
    ((randomFunction X V).preference_nonneg (sel (hint F)) T F (F x))).trans (le_of_eq ?_)
  simp only [count, Finset.sum_mul, ind_and, mul_assoc]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.mul_sum]
  exact congrArg _ (by simp [ind_eq_ite, Exploration.answer, E])

end ShortCollisions
