import Mathlib
import Foundations.Prob.Products

/-! Proves that the expected sign of a random bit equals one minus twice the probability that the bit is 1. -/

noncomputable section

namespace Pke

variable {Y : Type} [Fintype Y]

/-- The bias of a bit: its expected sign is one minus twice the probability that it equals 1. -/
theorem Law.ex_sign {α : Type} (μ : Law α) (f : α → F2) :
    (μ.ex fun a => F2.sign (f a)) = 1 - 2 * μ.pr fun a => f a = 1 := by
  simpa only [Pi.zero_apply, add_zero, ← F2.add_eq_one_iff] using μ.ex_sign_add f 0

end Pke
