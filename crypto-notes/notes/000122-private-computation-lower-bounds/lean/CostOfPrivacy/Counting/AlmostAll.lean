import CostOfPrivacy.Definitions
import Shared.Probability.Basic
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.GrowthTactic

/-! # Rules for "almost all functions" -/

namespace CostOfPrivacy

open Filter Topology

variable {k n : ℕ}

@[simp] theorem card_str (n : ℕ) : Fintype.card (Str n) = 2 ^ n := by simp [Str]

theorem card_inputs (k n : ℕ) : Fintype.card (Inputs k n) = (2 ^ n) ^ k := by simp [Inputs]

theorem fraction_mono {P Q : Fn k n → Prop} (h : ∀ f, P f → Q f) : fraction P ≤ fraction Q := Law.pr_mono _ h

theorem fraction_le_add {P Q R : Fn k n → Prop} (h : ∀ f, P f → Q f ∨ R f) : fraction P ≤ fraction Q + fraction R :=
  Law.pr_le_add _ h

namespace AlmostAll₂

variable {P Q : ∀ n, Fn 2 n → Prop}

theorem of_le {bound : ℕ → ℝ} (vanishes : Tendsto bound atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, fraction (¬P n ·) ≤ bound n) : AlmostAll₂ P :=
  squeeze_zero' (.of_forall fun _ => Law.pr_nonneg _ _) h vanishes

theorem mono (hP : AlmostAll₂ P) (h : ∀ᶠ n in atTop, ∀ f, P n f → Q n f) : AlmostAll₂ Q :=
  of_le hP (h.mono fun _ h => fraction_mono fun f => mt (h f))

theorem and (hP : AlmostAll₂ P) (hQ : AlmostAll₂ Q) : AlmostAll₂ fun n f => P n f ∧ Q n f := by
  have sum := Tendsto.add hP hQ
  rw [add_zero] at sum
  exact of_le sum (.of_forall fun _ => fraction_le_add fun _ => not_and_or.1)

end AlmostAll₂

namespace AlmostAll

variable {P Q : ∀ k n, Fn k n → Prop}

theorem of_le {bound : ℕ → ℝ} (vanishes : Tendsto bound atTop (𝓝 0))
    (h : ∀ᶠ s in atTop, ∀ k n, k * n = s → fraction (¬P k n ·) ≤ bound s) : AlmostAll P := by
  refine squeeze_zero' (.of_forall fun _ => Law.pr_nonneg _ _) ?_ (vanishes.comp tendsto_comap)
  exact (h.comap _).mono fun (k, n) h => h k n rfl

theorem mono (hP : AlmostAll P) (h : ∀ᶠ s in atTop, ∀ k n, k * n = s → ∀ f, P k n f → Q k n f) : AlmostAll Q := by
  refine squeeze_zero' (.of_forall fun _ => Law.pr_nonneg _ _) ?_ hP
  exact (h.comap _).mono fun (k, n) h => fraction_mono fun f => mt (h k n rfl f)

theorem and (hP : AlmostAll P) (hQ : AlmostAll Q) : AlmostAll fun k n f => P k n f ∧ Q k n f := by
  have sum := Tendsto.add hP hQ
  rw [add_zero] at sum
  refine squeeze_zero (fun _ => Law.pr_nonneg _ _) (fun _ => ?_) sum
  exact fraction_le_add fun _ => not_and_or.1

end AlmostAll

end CostOfPrivacy
