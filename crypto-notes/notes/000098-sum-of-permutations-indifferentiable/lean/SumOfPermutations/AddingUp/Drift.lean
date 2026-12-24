import SumOfPermutations.AddingUp.Histogram
import SumOfPermutations.Divergence.Drift

/-!
# The unseen values stay close in the two worlds (Proposition 12.5, Step 4)

Each query adds a fluctuation and a drift to `Y = ln (w / w̃)`. Over `j` queries the fluctuations add up like `√j`, and
the drifts, which are far smaller, like `j`.
-/

noncomputable section
namespace SumOfPermutations
variable {Γ : Graph} {K : Type} [Fintype K] {P : Params Γ} {j : ℕ}

open Classical in
/-- The variance of `Y`, as long as the transcript is good. -/
def Timed.energy (P : Params Γ) (s : Timed Γ) : ℝ := if s.Good P then s.spread ^ 2 else 0

theorem Timed.energy_nonneg (P : Params Γ) (s : Timed Γ) : 0 ≤ s.energy P := by
  rw [energy]
  positivity

namespace Position
variable (C : Position Γ K)

/-- The norm of `Y` in the direct sum over the good keys. -/
def spread (P : Params Γ) : ℝ := √(C.total (Timed.energy P))

theorem spread_sq : C.spread P ^ 2 = C.total (Timed.energy P) := Real.sq_sqrt (C.total_nonneg (Timed.energy_nonneg P))

theorem κ_le {k : K} (hs : (C.state k).Early P) (good : (C.state k).Good P) : (C.state k).κ ≤ 1.04 * C.spread P :=
  (hs.κ_le good).trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le ((ite_eq_left good).ge.trans (C.le_total (Timed.energy_nonneg P) k))) (by norm_num))

theorem ex_step_spread_sq_le [DecidableEq K] [Nonempty K] (hC : ∀ k, (C.state k).Reached j) (hj : j + 1 < P.q) :
    C.step.ex (·.spread P ^ 2) ≤ (√(C.spread P ^ 2 + 64 * P.σ / Γ.L ^ 2) + (1.6 * C.ε P + 2 * P.δ) / Γ.L) ^ 2 := by
  have hb : 0 ≤ 64 * P.σ / Γ.L ^ 2 := div_nonneg (by linarith [P.σ_pos]) (sq_nonneg _)
  have ha {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ (1.6 * ε + 2 * P.δ) / Γ.L := div_nonneg (by linarith [P.δ_pos]) Γ.L_pos.le
  have one (k : K) (c : Query Γ) : ((C.state k).next c).ex (Timed.energy P) ≤
      (√((C.state k).energy P + 64 * P.σ / Γ.L ^ 2) + (1.6 * C.ε P + 2 * P.δ) / Γ.L) ^ 2 := by
    by_cases good : (C.state k).Good P
    · have early := (hC k).early (P := P) (by omega)
      refine (Law.ex_mono _ (ψ := (·.spread ^ 2)) fun s => ?_).trans
        ((early.spread_step good (by have := (hC k).size_le; omega) c).trans ?_)
      · rw [Timed.energy]
        split_ifs
        exacts [le_rfl, sq_nonneg _]
      · rw [Timed.energy, ite_eq_left good]
        exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (ha (ε := (C.state k).view.ε) (rms_nonneg _ _)))
          (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith [C.le_ε early good]) Γ.L_pos.le)) 2
    · exact Law.ex_le_const_support _ fun s h => (ite_eq_right (mt ((hC k).good_of_next h) good)).trans_le (sq_nonneg _)
  have ha := ha (C.ε_nonneg P)
  generalize 64 * P.σ / Γ.L ^ 2 = b at hb one
  generalize (1.6 * C.ε P + 2 * P.δ) / Γ.L = a at ha one
  have expand {y : ℝ} (hy : 0 ≤ y) : (√(y + b) + a) ^ 2 = y + (b + 2 * √(y + b) * a + a ^ 2) := by
    rw [add_sq, Real.sq_sqrt (add_nonneg hy hb)]
    ring
  simp only [spread_sq, expand (C.total_nonneg (Timed.energy_nonneg P))]
  refine C.ex_step_total_le (by positivity) fun k c => (one k c).trans ?_
  rw [expand (Timed.energy_nonneg P _)]
  gcongr
  exact C.le_total (Timed.energy_nonneg P) k

end Position

namespace Distinguisher
variable [DecidableEq K] [Nonempty K] (D : Distinguisher Γ K)

theorem rms_spread_succ_le (hj : j + 1 < P.q) : rms (D.stage (j + 1)) (·.spread P) ≤
    √(rms (D.stage j) (·.spread P) ^ 2 + 64 * P.σ / Γ.L ^ 2) + (1.6 * P.ε + 2 * P.δ) / Γ.L := by
  have hL := Γ.L_pos
  have hσ := P.σ_pos
  have hδ := P.δ_pos
  refine (Real.sqrt_le_sqrt ((D.stage j).ex_mono_support fun C hC =>
    C.ex_step_spread_sq_le (reached (P := P) hC (by omega)) hj)).trans ((rms_add_le _ _ _).trans (add_le_add ?_ ?_))
  · rw [rms_sq, ← (D.stage j).ex_const (64 * P.σ / Γ.L ^ 2), ← Law.ex_add, Law.ex_const]
    exact Real.sqrt_le_sqrt (Law.ex_mono _ fun C => (Real.sq_sqrt (by positivity)).le)
  · refine (rms_le_mul_add (g := (·.ε P)) (a := 1.6 / Γ.L) (c := 2 * P.δ / Γ.L) (by positivity) (by positivity)
      fun C _ => ?_).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (D.rms_ε_le (by omega)) (by positivity)) le_rfl).trans_eq (by ring))
    have := C.ε_nonneg P
    rw [abs_of_nonneg this, abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)

theorem rms_spread_le_sqrt (hj : j < P.q) :
    rms (D.stage j) (·.spread P) ≤ √(j * (64 * P.σ / Γ.L ^ 2)) + j * ((1.6 * P.ε + 2 * P.δ) / Γ.L) := by
  induction j with
  | zero =>
    simp [rms, Position.spread_sq, D.ex_total_zero (φ := Timed.energy P) (by simp [Timed.energy, Timed.spread_empty P])]
  | succ j ih =>
    have hb : 0 ≤ 64 * P.σ / Γ.L ^ 2 := div_nonneg (by linarith [P.σ_pos]) (sq_nonneg _)
    have ha : 0 ≤ (1.6 * P.ε + 2 * P.δ) / Γ.L :=
      div_nonneg (by linarith [P.δ_pos, (rms_nonneg _ _).trans (D.rms_ε_le hj)]) Γ.L_pos.le
    have old := pow_le_pow_left₀ (rms_nonneg _ _) (ih (by omega)) 2
    refine (D.rms_spread_succ_le hj).trans ?_
    generalize 64 * P.σ / Γ.L ^ 2 = b at hb old
    generalize (1.6 * P.ε + 2 * P.δ) / Γ.L = a at ha old
    rw [Nat.cast_succ, add_one_mul _ a, ← add_assoc]
    refine add_le_add (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) le_rfl
    rw [add_sq, Real.sq_sqrt (by positivity)] at old ⊢
    linarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith : j * b ≤ (j + 1) * b))
      (mul_nonneg j.cast_nonneg ha)]

/-- **Proposition 12.5,** with `Position.κ_le`. -/
theorem rms_spread_le (hj : j < P.q) : rms (D.stage j) (·.spread P) ≤ 0.75 * P.ε := by
  have hL := Γ.L_pos
  have hσ := P.σ_pos
  have hδ := P.δ_pos
  have main : 0 ≤ P.σ * √(Γ.n / Γ.L) := by positivity
  have few : j / Γ.L ≤ P.σ := div_le_div_of_nonneg_right (Nat.cast_le.2 hj.le) hL.le
  have fluctuation : √(j * (64 * P.σ / Γ.L ^ 2)) ≤ 1.42 * (P.σ * √(Γ.n / Γ.L)) := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith [P.n_ge]) hL.le)]
    calc j * (64 * P.σ / Γ.L ^ 2)
      _ = j / Γ.L * 64 * (P.σ / Γ.L) := by ring
      _ ≤ P.σ * (1.42 ^ 2 * Γ.n) * (P.σ / Γ.L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul few (by linarith [P.n_ge]) (by norm_num) hσ.le) (by positivity)
      _ = _ := by ring
  have drift : j * ((1.6 * P.ε + 2 * P.δ) / Γ.L) ≤ (1.6 * P.ε + 2 * P.δ) * (1 / 128) :=
    (mul_div_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (few.trans P.σ_le) (by rw [Params.ε]; linarith))
  refine (D.rms_spread_le_sqrt hj).trans ((add_le_add fluctuation drift).trans ?_)
  rw [Params.ε]
  linarith

end Distinguisher
end SumOfPermutations
