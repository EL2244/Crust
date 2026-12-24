import PlantedClique.Parameters
import PlantedClique.Signals

/-!
# How two signals meet (Lemma 8.2)

At one node, the secret sets of two signals have s² / m = ν^(-p) points in common on average. This is large enough that
its product over all nodes is at least 1 / n, and small enough that the inner products of the signals are almost never
above ν.
-/

noncomputable section

namespace PlantedClique.Params

open Finset

variable (L : Params)

theorem s_sq_div_m : (L.s : ℝ) ^ 2 / L.m = 1 / (L.ν : ℝ) ^ L.p := by
  rw [← s_sq_mul]
  push_cast
  field_simp

/-- **Lemma 8.2(a).** The secret sets are large enough to meet. -/
theorem le_mean_overlap : 1 / (L.n : ℝ) ≤ ((L.s : ℝ) ^ 2 / L.m) ^ (L.v + 1) := by
  have few : L.p * (L.v + 1) ≤ 100 * L.p ^ 2 := by nlinarith only [L.v_lt_p]
  grw [s_sq_div_m, one_div_pow, ← pow_mul, ← L.ν_pow_le few, Nat.cast_pow]

/-- **Lemma 8.2(b),** in the form in which it is used. Two signals almost never share more than ν cells of an edge, so
their inner products are almost never above ν. -/
theorem pr_overlap_le {H : Pattern L.v} {ψ : H.edges → Fin L.m × Fin L.m → ℝ} (hψ : ψ ∈ (H.signal L.m L.s).support) :
    ((H.signal L.m L.s).pr fun φ => ∃ e, L.ν < |φ e ⬝ᵥ ψ e|) ≤ L.p * L.tiny := by
  have square : (L.ν : ℝ) = ((L.ℓ ^ 2 : ℕ) : ℝ) ^ 2 := by rw [ν_eq]; push_cast; ring
  have sparse : (L.s : ℝ) ^ 2 / L.m ≤ Real.exp (-(1 / 100)) :=
    calc _ = 1 / (L.ν : ℝ) ^ L.p := L.s_sq_div_m
      _ ≤ 1 / 100 := by grw [← le_self_pow₀ L.one_le_ν L.v_lt_p.ne_bot, ← L.ν_large]
      _ ≤ _ := by linarith [Real.add_one_le_exp (-(1 / 100))]
  rw [square]
  calc _ ≤ (L.v + 1) * ((L.s : ℝ) ^ 2 / L.m) ^ L.ℓ ^ 2 := Pattern.pr_signal_overlap L.s_le_m hψ _
    _ ≤ L.p * Real.exp (-(1 / 100)) ^ L.ℓ ^ 2 := by gcongr; exact_mod_cast L.v_lt_p
    _ = L.p * L.tiny := by rw [← Real.exp_nat_mul, tiny, Nat.cast_pow, mul_neg, mul_one_div]

end PlantedClique.Params
