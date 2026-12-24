import Mathlib

/-!
# Choosing the intervals

We work backwards from the output, and make each interval as long as its stage can afford. Gates still to come make a stage
richer, because their wires have not crossed the cut. That fails for a gate that reads a new input; but then the input
itself is hidden from the stages before the previous one. So an input counts too, one stage later.
-/

namespace ConcreteGap

/-- What is still to come at the time `τ`: the gates `m τ` and the inputs `u τ`, both with a surcharge for their
fluctuations, and half the number `y τ` of links. -/
structure Remaining (m u y : ℕ → ℝ) : Prop where
  m_nonneg : ∀ τ, 0 ≤ m τ
  u_nonneg : ∀ τ, 0 ≤ u τ
  m_antitone : Antitone m
  u_antitone : Antitone u
  y_antitone : Antitone y
  m_step : ∀ τ, m τ ≤ m (τ + 1) + 54
  m_le : ∀ τ, m τ ≤ y τ + u τ

/-- Going back from `τ`, we can stop close to any given amount of work, unless we are past it or reach the start. -/
theorem exists_time_near {m : ℕ → ℝ} (step : ∀ τ, m τ ≤ m (τ + 1) + 54) (target : ℝ) (τ : ℕ) :
    ∃ σ ≤ τ, (σ = 0 ∨ target ≤ m σ) ∧ (σ = τ ∨ m σ ≤ target + 54) := by
  induction τ with
  | zero => exact ⟨0, le_rfl, .inl rfl, .inl rfl⟩
  | succ τ ih =>
    by_cases past : target ≤ m (τ + 1)
    · exact ⟨τ + 1, le_rfl, .inr past, .inl rfl⟩
    · obtain ⟨σ, le, reached, close⟩ := ih
      refine ⟨σ, by omega, reached, .inr ?_⟩
      rcases close with rfl | close
      · linarith [step σ]
      · exact close

/-- **The intervals.** If the numbers `Y i` grow as the margins allow and end above the size of the circuit, then there are
times `T 0 ≥ T 1 ≥ … ≥ T K = 0` such that each stage can afford its interval. -/
theorem Remaining.exists_times {m u y : ℕ → ℝ} (h : Remaining m u y) (last K : ℕ) {Y margin gain price : ℕ → ℝ}
    {S : ℝ} (hS : S ≤ m 0) (ranges : ∀ i < K, 0 ≤ gain i ∧ gain i ≤ 0.18 ∧ 0.667 ≤ price i ∧ price i ≤ 0.7)
    (start : Y 0 = 0) (grows : ∀ i < K, price i * Y (i + 1) = margin i + (price i + gain i) * Y i)
    (empty : ∀ i < K, 0 ≤ margin i + gain i * min (Y (i - 1)) S) (covers : m 0 + 0.27 * u 0 < Y K) :
    ∃ T : ℕ → ℕ, Antitone T ∧ T 0 = last ∧ T K = 0 ∧ (∀ i, min (Y i) S ≤ y (T i) + 1.27 * u (T i)) ∧ ∀ i < K,
      price i * (m (T (i + 1)) - m (T i)) ≤ margin i + gain i * y (T i) + 0.24 * u (T (i - 1)) + 54 := by
  choose back back_le reached close using exists_time_near h.m_step
  obtain ⟨T, T_zero, T_succ⟩ : ∃ T : ℕ → ℕ, T 0 = last ∧ ∀ i, T (i + 1) = back (Y (i + 1) - 0.27 * u (T i)) (T i) :=
    ⟨fun i => Nat.rec last (fun i τ => back (Y (i + 1) - 0.27 * u τ) τ) i, rfl, fun _ => rfl⟩
  have antitone : Antitone T := antitone_nat_of_succ_le fun i => T_succ i ▸ back_le _ _
  -- Until the start is reached, the intervals keep up with the plan.
  have ahead (i : ℕ) : T i = 0 ∨ Y i ≤ m (T i) + 0.27 * u (T (i - 1)) := by
    rcases i with _ | i
    · exact .inr (by linarith [h.m_nonneg (T 0), h.u_nonneg (T (0 - 1))])
    · rw [Nat.add_sub_cancel, T_succ i]
      exact (reached _ _).imp_right fun _ => by linarith
  have wires (i : ℕ) : min (Y i) S ≤ y (T i) + 1.27 * u (T i) := by
    rcases ahead i with zero | le
    · exact (min_le_right _ _).trans (by rw [zero]; linarith [h.m_le 0, h.u_nonneg 0])
    · exact (min_le_left _ _).trans (by linarith [h.m_le (T i), h.u_antitone (antitone (Nat.sub_le i 1))])
  refine ⟨T, antitone, T_zero, (ahead K).resolve_right fun _ => ?_, wires, fun i hi => ?_⟩
  · linarith [h.m_antitone (Nat.zero_le (T K)), h.u_antitone (Nat.zero_le (T (K - 1)))]
  obtain ⟨gain_nonneg, gain_le, le_price, price_le⟩ := ranges i hi
  have unread := h.u_nonneg (T (i - 1))
  have gain_unread := mul_le_mul_of_nonneg_right gain_le unread
  by_cases same : T (i + 1) = T i
  · -- An empty interval relies on the wires after the next one.
    have : min (Y (i - 1)) S ≤ y (T i) + 1.27 * u (T (i - 1)) := by
      linarith [wires (i - 1), h.y_antitone (antitone (Nat.sub_le i 1))]
    rw [same]
    linarith [mul_le_mul_of_nonneg_left this gain_nonneg, empty i hi]
  · have short := (close (Y (i + 1) - 0.27 * u (T i)) (T i)).resolve_left (T_succ i ▸ same)
    rw [← T_succ i] at short
    have plan := (ahead i).resolve_left (by have := antitone (Nat.le_add_right i 1); omega)
    linarith [grows i hi, h.u_nonneg (T i), mul_le_mul_of_nonneg_left short (by linarith : 0 ≤ price i),
      mul_le_mul_of_nonneg_left plan (by linarith : 0 ≤ price i + gain i),
      mul_le_mul_of_nonneg_left (h.m_le (T i)) gain_nonneg, mul_le_mul_of_nonneg_right price_le unread,
      mul_le_mul_of_nonneg_right gain_le (h.u_nonneg (T i)), mul_le_mul_of_nonneg_right le_price (h.u_nonneg (T i))]

end ConcreteGap
