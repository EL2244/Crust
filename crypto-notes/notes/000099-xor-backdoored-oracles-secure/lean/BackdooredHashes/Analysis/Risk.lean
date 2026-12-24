import BackdooredHashes.Analysis.Fixing
import BackdooredHashes.Information.Peak

/-!
# Few positions are fixed

Section 7. Answers raise the deficiency of the tables, and fixing a predictable position uses it up. We turn this into
one number, the `risk` of a state, which is at least `1` if a deficiency exceeds `n` or the budget is spent. It starts
below `3 · 2⁻ⁿ`, does not grow on average during a chain reaction, and at most doubles with each answer.
-/

noncomputable section
namespace BackdooredHashes

variable {I : Type} [Fintype I] [DecidableEq I] (P : Parameters)

/-- The rate at which long chain reactions die out. -/
def Parameters.γ : ℝ := P.η * P.θ / (3 * P.n)

theorem Parameters.γ_pos : 0 < P.γ := by rw [γ]; positivity

theorem Parameters.γ_le : P.γ ≤ 1 / 3 := by
  rw [γ, θ, div_le_iff₀ (by positivity)]
  linarith [P.one_le_n, pow_le_pow_left₀ P.η_nonneg P.η_le 4]

theorem Parameters.decay_nonneg (k : ℕ) : 0 ≤ (1 - P.γ) ^ k := pow_nonneg (by linarith [P.γ_le]) k

/-- This is where the number `n⁶ / ε⁴` comes from. -/
theorem Parameters.decay_T_le : (1 - P.γ) ^ P.T ≤ 1 / 2 ^ P.n := by
  have exact : (P.n : ℝ) ^ 6 / P.ε ^ 4 * P.γ = 4 / 3 * P.n := by rw [γ, θ, η]; field_simp
  have enough : P.n ≤ P.T * P.γ := by
    have rounded : _ < (P.T : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [mul_lt_mul_of_pos_right rounded P.γ_pos, P.γ_le, P.one_le_n]
  calc (1 - P.γ) ^ P.T ≤ Real.exp (-P.γ) ^ P.T :=
        pow_le_pow_left₀ (by linarith [P.γ_le]) (Real.one_sub_le_exp_neg _) _
    _ ≤ 1 / Real.exp 1 ^ P.n := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, Real.exp_le_exp]
      linarith
    _ ≤ 1 / 2 ^ P.n := by gcongr; exact Real.exp_one_gt_two.le

namespace State
variable (σ : State I)

/-- The total deficiency `Δ` of the two tables. -/
def Δ : ℝ := deficiency σ.X σ.U + deficiency σ.Y σ.U

/-- A bound on the chance that a deficiency will exceed `n` (first term), or else that the budget will run out (second
term). -/
def risk : ℝ := (peak σ.X σ.U + peak σ.Y σ.U) / 2 ^ P.n + (1 + σ.Δ / P.n) * (1 - P.γ) ^ σ.budget

theorem le_risk : (peak σ.X σ.U + peak σ.Y σ.U) / 2 ^ P.n + (1 - P.γ) ^ σ.budget ≤ σ.risk P :=
  add_le_add le_rfl (le_mul_of_one_le_left (P.decay_nonneg _) (le_add_of_nonneg_right (by rw [Δ]; positivity)))

theorem decay_le_risk : (1 - P.γ) ^ σ.budget ≤ σ.risk P :=
  (le_add_of_nonneg_left (by positivity)).trans (σ.le_risk P)

theorem risk_nonneg : 0 ≤ σ.risk P := (P.decay_nonneg _).trans (σ.decay_le_risk P)

positivity_lemma risk_nonneg

theorem risk_initial : (initial P : State I).risk P ≤ 3 / 2 ^ P.n := by
  simp only [risk, Δ, initial, peak_unif, deficiency_unif, add_zero, zero_div, one_mul]
  exact (add_le_add le_rfl P.decay_T_le).trans_eq (by ring)

/-- An answer at most doubles the risk, on average. -/
theorem risk_answer (f : Question I) : ((σ.answer f).ex fun a => a.2.risk P) ≤ 2 * σ.risk P := by
  have doubles {Φ Δ : ℝ} (hΦ : Φ ≤ 2 * (peak σ.X σ.U + peak σ.Y σ.U)) (hΔ : Δ ≤ P.n + 2 * σ.Δ) :
      Φ / 2 ^ P.n + (1 + Δ / P.n) * (1 - P.γ) ^ σ.budget ≤ 2 * σ.risk P := by
    have := P.decay_nonneg σ.budget
    calc _ ≤ 2 * (peak σ.X σ.U + peak σ.Y σ.U) / 2 ^ P.n + (1 + (P.n + 2 * σ.Δ) / P.n) * (1 - P.γ) ^ σ.budget := by
          gcongr
      _ = _ := by rw [risk]; field_simp; ring
  have := peak_nonneg σ.X σ.U
  have := peak_nonneg σ.Y σ.U
  have := deficiency_nonneg σ.X σ.U
  have := deficiency_nonneg σ.Y σ.U
  obtain f | f := f <;>
    simp only [answer, Law.ex_map, risk, Δ, Law.ex_add, Law.ex_div_const, Law.ex_mul_const, Law.ex_const] at doubles ⊢
  · exact doubles (by linarith [peak_answer σ.X f σ.U]) (by linarith [deficiency_answer σ.X f σ.U, P.one_le_n])
  · exact doubles (by linarith [peak_answer σ.Y f σ.U]) (by linarith [deficiency_answer σ.Y f σ.U, P.one_le_n])

variable {P σ}

theorem budget_ne_zero (h : σ.risk P < 1) : σ.budget ≠ 0 := fun spent => by
  simpa [spent] using (σ.decay_le_risk P).trans_lt h

theorem deficiency_le (h : σ.risk P < 1) : deficiency σ.X σ.U ≤ P.n ∧ deficiency σ.Y σ.U ≤ P.n := by
  have low : peak σ.X σ.U + peak σ.Y σ.U ≤ 2 ^ P.n :=
    (div_le_one (by positivity)).1 (by linarith [σ.le_risk P, P.decay_nonneg σ.budget])
  constructor <;> apply deficiency_le_of_peak_le <;> linarith [peak_nonneg σ.X σ.U, peak_nonneg σ.Y σ.U]

/-- Fixing a predictable position lowers the deficiency by `η θ` on average. -/
theorem Δ_fix {j : I} (h : σ.next P = some j) : (σ.meanUnread P j fun s => (σ.fix j s).Δ) ≤ σ.Δ - P.η * P.θ := by
  obtain ⟨-, free, high⟩ := of_next_eq_some h
  have gain : P.θ ≤ extrinsic P.η σ.X σ.U j + extrinsic P.η σ.Y σ.U j := by
    rcases lt_max_iff.1 high with high | high <;>
      linarith [extrinsic_nonneg σ.X P.η σ.U j, extrinsic_nonneg σ.Y P.η σ.U j]
  simp only [meanUnread, Δ, fix, Law.ex_add, Law.ex_const]
  linarith [deficiency_fix σ.X P.η_nonneg P.η_le_one free, deficiency_fix σ.Y P.η_nonneg P.η_le_one free,
    mul_le_mul_of_nonneg_left gain P.η_nonneg]

/-- That makes up for the query that is spent, so the risk is a supermartingale. -/
theorem risk_fix {j : I} (low : σ.risk P < 1) (h : σ.next P = some j) :
    (σ.meanUnread P j fun s => (σ.fix j s).risk P) ≤ σ.risk P := by
  have npos : (0 : ℝ) < P.n := by positivity
  have peaks := add_le_add (peak_fix σ.X P.η_nonneg P.η_le_one (mem_of_next h))
    (peak_fix σ.Y P.η_nonneg P.η_le_one (mem_of_next h))
  have shrinks : 1 + (σ.meanUnread P j fun s => (σ.fix j s).Δ) / P.n ≤ (1 + σ.Δ / P.n) * (1 - P.γ) := by
    have rate : 3 * P.n * P.γ = P.η * P.θ := by rw [Parameters.γ]; field_simp
    have small : σ.Δ ≤ P.n + P.n := add_le_add (deficiency_le low).1 (deficiency_le low).2
    rw [one_add_div npos.ne', one_add_div npos.ne', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [Δ_fix h, mul_le_mul_of_nonneg_right small P.γ_pos.le]) npos.le
  have spent : (1 - P.γ) ^ σ.budget = (1 - P.γ) * (1 - P.γ) ^ (σ.budget - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (budget_ne_zero low))]
  simp only [meanUnread, risk, fix, Law.ex_add, Law.ex_div_const, Law.ex_mul_const, Law.ex_const, spent, ← mul_assoc]
  exact add_le_add (div_le_div_of_nonneg_right peaks (by positivity))
    (mul_le_mul_of_nonneg_right shrinks (P.decay_nonneg _))

end State
end BackdooredHashes
