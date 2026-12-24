import SumOfPermutations.AddingUp.Drift
import SumOfPermutations.AddingUp.ChainRule

/-!
# Adding up (Section 12.4)

An answer adds about `μ ε² + κ²` to the divergence of the two worlds (Proposition 12.4). Both `ε` and `κ` are about
`σ √(n / L)` (Propositions 11.3 and 12.5). So `q` answers add up to `μ n σ³`, and the advantage is the square root of
that.
-/

noncomputable section
namespace SumOfPermutations
open Finset
variable {Γ : Graph} {K : Type} [Fintype K] {P : Params Γ}

/-- A bound on the divergence of the next answer, whichever key is asked. -/
def Position.loss [Nonempty K] (C : Position Γ K) (P : Params Γ) : ℝ :=
  0.6 * (1.7 * √P.μ * C.ε P + 1.1 * (1.04 * C.spread P) + 1.2 * P.δ) ^ 2

theorem Position.le_loss [Nonempty K] (C : Position Γ K) (k : K) (early : (C.state k).Early P) (good : (C.state k).Good P) :
    (C.state k).loss P ≤ C.loss P := by
  have : 0 ≤ (C.state k).view.ε := rms_nonneg _ _
  have : 0 ≤ (C.state k).κ := Real.sqrt_nonneg _
  have := P.δ_pos
  rw [Timed.loss, loss]
  gcongr
  exacts [C.le_ε early good, C.κ_le early good]

theorem Params.sqrt_μ_ge (P : Params Γ) : 1.414 ≤ √P.μ :=
  Real.le_sqrt_of_sq_le (le_trans (by norm_num) (Nat.cast_le.2 P.μ_ge))

variable [DecidableEq K]

/-- The expected divergence of one answer. -/
theorem Distinguisher.ex_loss_le [Nonempty K] (D : Distinguisher Γ K) {j : ℕ} (hj : j < P.q) :
    (D.stage j).ex (·.loss P) ≤ 0.6 * (√P.μ * (5 * (P.σ * √(Γ.n / Γ.L)) + 66 * (P.μ / Γ.L))) ^ 2 := by
  have hδ := P.δ_pos
  have main := mul_nonneg P.σ_pos.le (Real.sqrt_nonneg (Γ.n / Γ.L))
  simp only [Position.loss, Law.ex_const_mul, ← rms_sq]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rms_nonneg _ _) ?_ 2) (by norm_num)
  calc _
    _ ≤ 1.7 * √P.μ * rms (D.stage j) (·.ε P) + 1.144 * rms (D.stage j) (·.spread P) + 1.2 * P.δ :=
      rms_le_add (by positivity) (by norm_num) (by positivity) fun C _ => by
        have ε := C.ε_nonneg P
        have spread : 0 ≤ C.spread P := Real.sqrt_nonneg _
        rw [abs_of_nonneg (by positivity), abs_of_nonneg ε, abs_of_nonneg spread]
        linarith
    _ ≤ 1.7 * √P.μ * P.ε + 1.144 * (0.75 * P.ε) + 1.2 * P.δ := by
      gcongr
      exacts [D.rms_ε_le hj, D.rms_spread_le hj]
    _ ≤ _ := by
      rw [Params.ε, show P.μ / Γ.L = P.δ / 16 by rw [Params.δ]; ring]
      linarith [mul_le_mul_of_nonneg_right P.sqrt_μ_ge main, mul_le_mul_of_nonneg_right P.sqrt_μ_ge hδ.le]

/-- **Theorem 8.1 for the exact simulator.** -/
theorem realAccept_le_exactAccept (P : Params Γ) {D : Distinguisher Γ K} (hD : D.AtMost P.q) :
    realAccept D ≤ ((unif _).ex fun F => exactAccept F D fun _ => ∅) + P.bound 37 := by
  have hL := Γ.L_pos
  have hσ := P.σ_pos
  have hμ : (2 : ℝ) ≤ P.μ := by exact_mod_cast P.μ_ge
  have hq : 1 ≤ √P.q := Real.le_sqrt_of_sq_le (by simpa using P.q_pos)
  obtain none | _ := isEmpty_or_nonempty K
  · have hN := Γ.d_pos.trans_le Γ.d_le_N
    have : 0 ≤ P.bound 37 := by rw [Params.bound]; positivity
    obtain ⟨b, rfl⟩ | ⟨k, -⟩ := D.cases
    exacts [by cases b <;> simpa [realAccept, exactAccept], none.elim k]
  obtain ⟨x, hx⟩ : ∃ x, x = √P.μ * (5 * (P.σ * √(Γ.n / Γ.L)) + 66 * (P.μ / Γ.L)) := ⟨_, rfl⟩
  have pos : 0 < x := hx ▸ mul_pos (by linarith [P.sqrt_μ_ge])
    (add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by norm_num) (div_pos (by linarith) hL)))
  have divergence : ∑ j ∈ range P.q, (D.stage j).ex (·.loss P) ≤ 2 * (0.55 * √P.q * x) ^ 2 := by
    refine (sum_le_sum fun j hj => D.ex_loss_le (mem_range.1 hj)).trans ?_
    rw [← hx, sum_const, card_range, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt P.q.cast_nonneg]
    linarith [mul_nonneg P.q.cast_nonneg (sq_nonneg x)]
  have advantage := Distinguisher.realAccept_le_of_divergence hD (fun C => by rw [Position.loss]; positivity) Position.le_loss
    (mul_pos (by linarith) pos) divergence
  -- What is left is to round the constants.
  have terms : √P.q * x = 5 * (√(P.μ * Γ.n) * (P.σ * √P.σ)) + 66 * (P.μ * √P.μ * √P.q / Γ.L) := by
    rw [hx, show √P.σ = √P.q / √Γ.L from Real.sqrt_div' _ hL.le, Real.sqrt_div' _ hL.le, Real.sqrt_mul P.μ.cast_nonneg]
    ring
  have first : 0 ≤ √(P.μ * Γ.n) * (P.σ * √P.σ) := by positivity
  have second : 2 * 1.414 * 1 / Γ.L ≤ P.μ * √P.μ * √P.q / Γ.L := by
    gcongr
    exact P.sqrt_μ_ge
  have stopping := D.pr_bad_le P
  rw [mul_div_assoc] at second
  rw [Params.bound, mul_assoc 37, mul_div_assoc 37]
  linarith [one_div_pos.2 hL]

end SumOfPermutations
