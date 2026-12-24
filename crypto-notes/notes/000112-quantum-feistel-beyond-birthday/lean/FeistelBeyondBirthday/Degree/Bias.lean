import FeistelBeyondBirthday.Definitions
import Shared.Probability.Events

/-! # The bias of a cipher on `t` plaintexts

The paper's `bias_t` (Section 2 and Definition 8.5), and the fact that biases multiply when ciphers are run in a row. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

variable {V : Type} {t : ℕ}

/-- Encrypt with `μ`, and then with an independent `ν`. -/
def andThen (μ ν : Law (Perm V)) : Law (Perm V) := μ.bind fun π => ν.map fun σ => σ * π

/-- The transition operator on tuples: the mean of `φ` on the ciphertexts of `X`. -/
def transition (μ : Law (Perm V)) (φ : (Fin t → V) → ℝ) (X : Fin t → V) : ℝ := μ.ex fun π => φ (π ∘ X)

theorem transition_andThen (μ ν : Law (Perm V)) (φ : (Fin t → V) → ℝ) :
    transition (andThen μ ν) φ = transition μ (transition ν φ) := rfl

variable [Fintype V]

/-- A test looks at `t` distinct ciphertexts, and averages to zero over any one of them. These are the paper's `H_t`. -/
structure IsTest (φ : (Fin t → V) → ℝ) : Prop where
  eq_zero : ∀ X, ¬X.Injective → φ X = 0
  sum_eq_zero : ∀ a X, ∑ v, φ (update X a v) = 0

/-- `bias_t ≤ β`: on tests, the transition operator has squared norm at most `β`. -/
def BiasAtMost (μ : Law (Perm V)) (t : ℕ) (β : ℝ) : Prop :=
  ∀ φ : (Fin t → V) → ℝ, IsTest φ → ∑ X, transition μ φ X ^ 2 ≤ β * ∑ X, φ X ^ 2

/-- Encrypting every coordinate permutes the tuples. -/
theorem sum_perm_comp (π : Perm V) (φ : (Fin t → V) → ℝ) : ∑ X, φ (π ∘ X) = ∑ X, φ X :=
  Equiv.sum_comp (Equiv.piCongrRight fun _ => π) φ

theorem IsTest.transition {φ : (Fin t → V) → ℝ} (h : IsTest φ) (μ : Law (Perm V)) : IsTest (transition μ φ) where
  eq_zero X hX := (μ.ex_congr fun π => h.eq_zero _ fun hi => hX hi.of_comp).trans (μ.ex_const 0)
  sum_eq_zero a X := by
    refine (μ.ex_sum _ _).symm.trans ((μ.ex_congr fun π => ?_).trans (μ.ex_const 0))
    simp only [comp_update]
    exact (Equiv.sum_comp π fun v => φ (update (π ∘ X) a v)).trans (h.sum_eq_zero a _)

theorem BiasAtMost.mono {μ : Law (Perm V)} {β β' : ℝ} (h : BiasAtMost μ t β) (hβ : β ≤ β') : BiasAtMost μ t β' :=
  fun φ hφ => (h φ hφ).trans (mul_le_mul_of_nonneg_right hβ (sum_nonneg fun _ _ => sq_nonneg _))

theorem biasAtMost_one (μ : Law (Perm V)) (t : ℕ) : BiasAtMost μ t 1 := fun φ _ =>
  calc ∑ X, transition μ φ X ^ 2 ≤ ∑ X : Fin t → V, μ.ex fun π => φ (π ∘ X) ^ 2 := sum_le_sum fun _ _ => μ.ex_sq_le _
    _ = 1 * ∑ X, φ X ^ 2 := by
      rw [← μ.ex_sum, one_mul]
      exact (μ.ex_congr fun π => sum_perm_comp π fun X => φ X ^ 2).trans (μ.ex_const _)

/-- **Biases multiply** (Remark 8.7). -/
theorem BiasAtMost.andThen {μ ν : Law (Perm V)} {α β : ℝ} (hμ : BiasAtMost μ t α) (hν : BiasAtMost ν t β) (hα : 0 ≤ α) :
    BiasAtMost (andThen μ ν) t (α * β) := fun φ hφ => by
  rw [transition_andThen, mul_assoc]
  exact (hμ _ (hφ.transition ν)).trans (mul_le_mul_of_nonneg_left (hν φ hφ) hα)

end FeistelBeyondBirthday
