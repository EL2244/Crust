import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Uniform

/-!
# Maximal correlation does not grow with the number of copies

The maximal correlation of two random variables is the largest correlation between a function of one and a function of
the other. Witsenhausen observed that it is the same for `t` independent copies of the pair as for one. This is how a
bound from linear cryptanalysis, which concerns a single state, comes to hold for functions of any number of states.
-/

noncomputable section
namespace OptimalRounds.Sparse

variable {Ω Ω' α β : Type} {μ : Law Ω} {X : Ω → α} {Y : Ω → β} {c c' : ℝ}

/-- The law of total covariance. -/
theorem covariance_bind (μ : Law Ω) (ν : Ω → Law Ω') (F G : Ω' → ℝ) :
    (μ.bind ν).covariance F G =
      (μ.ex fun ω => (ν ω).covariance F G) + μ.covariance (fun ω => (ν ω).ex F) fun ω => (ν ω).ex G := by
  simp only [Law.covariance_eq, Law.ex_bind, Law.ex_sub]
  ring

/-- The maximal correlation of `X` and `Y` is at most `c`. The variances are added and not multiplied, which comes to
the same after scaling `f` and `g`. -/
def CorrelationAtMost (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (c : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ), 2 * μ.covariance (fun ω => f (X ω)) (fun ω => g (Y ω)) ≤
    c * (μ.variance (fun ω => f (X ω)) + μ.variance fun ω => g (Y ω))

theorem CorrelationAtMost.mono (h : CorrelationAtMost μ X Y c) (le : c ≤ c') : CorrelationAtMost μ X Y c' := fun f g =>
  (h f g).trans (mul_le_mul_of_nonneg_right le (add_nonneg (μ.variance_nonneg _) (μ.variance_nonneg _)))

/-- **Tensorisation.** Condition on the first copy: the covariance and both variances split in the same way. -/
theorem CorrelationAtMost.iid (h : CorrelationAtMost μ X Y c) (t : ℕ) :
    CorrelationAtMost (μ.iid (Fin t)) (X ∘ ·) (Y ∘ ·) c := by
  induction t with
  | zero =>
    intro f g
    rw [Law.iid, Law.pi_of_isEmpty _ Fin.elim0]
    simp only [← Law.covariance_self, Law.covariance_eq, Law.ex_pure, sub_self, add_zero, mul_zero, le_rfl]
  | succ t ih =>
    intro f g
    have others := μ.ex_mono fun ω => ih (fun x => f (Fin.cons (X ω) x)) fun y => g (Fin.cons (Y ω) y)
    have first := h (fun x => (μ.iid (Fin t)).ex fun ω => f (Fin.cons x (X ∘ ω)))
      fun y => (μ.iid (Fin t)).ex fun ω => g (Fin.cons y (Y ∘ ω))
    have map (ν : Law (Fin t → Ω)) (φ : (Fin t → Ω) → Fin (t + 1) → Ω) (F G : (Fin (t + 1) → Ω) → ℝ) :
        (ν.map φ).covariance F G = ν.covariance (fun ω => F (φ ω)) fun ω => G (φ ω) := rfl
    rw [Law.iid, Law.pi_finCons]
    simp only [← Law.covariance_self, Law.ex_const_mul, Law.ex_add, Law.iid] at others first
    simp only [← Law.covariance_self, covariance_bind, map, Law.ex_map, Fin.comp_cons]
    linarith

end OptimalRounds.Sparse
