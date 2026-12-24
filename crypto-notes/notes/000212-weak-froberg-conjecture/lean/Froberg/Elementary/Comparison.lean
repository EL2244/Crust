import Froberg.Background.Series
/-!
# Comparing the best system with its own transform (Lemma 5.4)

This is the argument of Section 2.1, with nothing left of the systems but their Hilbert series.

Suppose that every system, with series H, gives another whose series is at most T H, where the operator T takes
a weighted average and fixes the prediction K. The infimum h of all the series then satisfies h ≤ T h. If the
ratios hₑ / Kₑ ever dropped, their average would lie below the peak just before the first drop, and so the
best system could be improved. Hence they never drop, and they begin at 1.
-/
namespace Froberg
open PowerSeries

/-- The coefficient of z^e in `T H` is a combination of H₀, …, Hₑ₊₁ with nonnegative weights, the last of
which is positive. We ask only for the consequence that is used. -/
def IsAveraging (T : PowerSeries ℝ →ₗ[ℝ] PowerSeries ℝ) : Prop :=
  ∀ (H : PowerSeries ℝ) (e : ℕ), (∀ i ≤ e, 0 ≤ coeff i H) → 0 < coeff (e + 1) H → 0 < coeff e (T H)

variable {T : PowerSeries ℝ →ₗ[ℝ] PowerSeries ℝ} {h K : PowerSeries ℝ} {c : ℝ}

theorem IsAveraging.lt (hT : IsAveraging T) {H H' : PowerSeries ℝ} {e : ℕ} (le : ∀ i ≤ e, coeff i H ≤ coeff i H')
    (lt : coeff (e + 1) H < coeff (e + 1) H') : coeff e (T H) < coeff e (T H') := by
  simpa using hT (H' - H) e (by simpa using le) (by simpa using lt)

/-- **The ratios never drop.** In degree `e` the ratio ρ = hₑ / Kₑ is at least 1, and is the largest so far. -/
theorem ratios_never_drop (hT : IsAveraging T) (equation : T K = c • K) (inequality : c • h ≼ T h)
    (start : coeff 0 K ≤ coeff 0 h) (e : ℕ) (pos : ∀ i ≤ e, 0 < coeff i K) :
    ∃ ρ ≥ 1, coeff e h = ρ * coeff e K ∧ ∀ i ≤ e, coeff i h ≤ ρ * coeff i K := by
  induction e with
  | zero =>
    have ratio := (div_mul_cancel₀ (coeff 0 h) (pos 0 le_rfl).ne').symm
    exact ⟨_, (one_le_div (pos 0 le_rfl)).2 start, ratio, fun i hi => Nat.le_zero.1 hi ▸ ratio.le⟩
  | succ e ih =>
    obtain ⟨ρ, one_le, peak, below⟩ := ih fun i hi => pos i (by omega)
    have no_drop : ρ ≤ coeff (e + 1) h / coeff (e + 1) K := (le_div_iff₀ (pos _ le_rfl)).2 <| not_lt.1 fun drop =>
      lt_irrefl (c * coeff e h) <| calc
        c * coeff e h ≤ coeff e (T h) := by simpa using inequality e
        _ < coeff e (T (ρ • K)) := hT.lt (by simpa using below) (by simpa using drop)
        _ = c * coeff e h := by simp [equation, peak, mul_left_comm]
    have ratio := (div_mul_cancel₀ (coeff (e + 1) h) (pos _ le_rfl).ne').symm
    refine ⟨_, one_le.trans no_drop, ratio, fun i hi => ?_⟩
    obtain rfl | lt := hi.eq_or_lt
    · exact ratio.le
    · exact (below i (by omega)).trans (mul_le_mul_of_nonneg_right no_drop (pos i hi).le)

/-- **Lemma 5.4.** A series that satisfies the equation of K as an inequality is at least [K]₊. -/
theorem comparison (hT : IsAveraging T) (equation : T K = c • K) (inequality : c • h ≼ T h)
    (start : coeff 0 K ≤ coeff 0 h) (nonneg : 0 ≼ h) : truncation K ≼ h :=
  truncation_le nonneg fun e pos => by
    obtain ⟨ρ, one_le, ratio, -⟩ := ratios_never_drop hT equation inequality start e pos
    exact ratio ▸ le_mul_of_one_le_left (pos e le_rfl).le one_le

/-! ## The best system -/

variable {System : Type*} {H : System → PowerSeries ℝ}

/-- The series of the "best system": the coefficientwise infimum. -/
noncomputable def best (H : System → PowerSeries ℝ) : PowerSeries ℝ := mk fun e => ⨅ A, coeff e (H A)

theorem best_le (nonneg : ∀ A, 0 ≼ H A) (A : System) : best H ≼ H A := fun e => by
  rw [best, coeff_mk]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun B => nonneg_iff.1 (nonneg B) e⟩ A

theorem le_coeff_best [Nonempty System] {a : ℝ} {e : ℕ} (h : ∀ A, a ≤ coeff e (H A)) : a ≤ coeff e (best H) := by
  rw [best, coeff_mk]
  exact le_ciInf h

/-- **Corollary 6.4.** If systems can be mixed, one of them is close to the best in all degrees below `D`. -/
theorem exists_close_to_best [Nonempty System] (mixing : ∀ A B, ∃ C, H C ≼ H A ∧ H C ≼ H B) {ε : ℝ} (hε : 0 < ε)
    (D : ℕ) : ∃ A, ∀ e < D, coeff e (H A) < coeff e (best H) + ε := by
  induction D with
  | zero => exact ⟨Classical.arbitrary _, nofun⟩
  | succ D ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ : ∃ B, coeff D (H B) < coeff D (best H) + ε :=
      exists_lt_of_ciInf_lt (by rw [best, coeff_mk]; linarith)
    obtain ⟨C, leA, leB⟩ := mixing A B
    refine ⟨C, fun e he => ?_⟩
    obtain rfl | lt := (Nat.le_of_lt_succ he).eq_or_lt
    exacts [(leB e).trans_lt hB, (leA e).trans_lt (hA e lt)]

/-- **The method.** Let systems be closed under mixing, and under a construction that imitates an averaging
operator T with T K = c K. Then every system has a series of at least [K]₊. -/
theorem truncation_le_of_averaging (nonneg : ∀ A, 0 ≼ H A) (start : ∀ A, coeff 0 K ≤ coeff 0 (H A))
    (mixing : ∀ A B, ∃ C, H C ≼ H A ∧ H C ≼ H B) (hT : IsAveraging T) (hc : 0 ≤ c) (equation : T K = c • K)
    (imitate : ∀ A, ∃ B, c • H B ≼ T (H A)) (A : System) : truncation K ≼ H A := by
  have : Nonempty System := ⟨A⟩
  have inequality : c • best H ≼ T (best H) := fun e => le_of_forall_pos_le_add fun δ hδ => by
    have weight : 0 < coeff e (T (mk 1)) := hT _ e (by simp) (by simp)
    obtain ⟨A, close⟩ := exists_close_to_best mixing (div_pos hδ weight) (e + 2)
    obtain ⟨B, hB⟩ := imitate A
    calc coeff e (c • best H) ≤ coeff e (T (H A)) := ((best_le nonneg B).smul hc).trans hB e
      _ ≤ coeff e (T (best H + (δ / coeff e (T (mk 1))) • mk 1)) :=
        (hT.lt (fun i hi => by simpa using (close i (by omega)).le) (by simpa using close _ (by omega))).le
      _ = coeff e (T (best H)) + δ := by simp [weight.ne']
  exact (comparison hT equation inequality (le_coeff_best start) fun e => le_coeff_best fun B => nonneg B e).trans
    (best_le nonneg A)

end Froberg
