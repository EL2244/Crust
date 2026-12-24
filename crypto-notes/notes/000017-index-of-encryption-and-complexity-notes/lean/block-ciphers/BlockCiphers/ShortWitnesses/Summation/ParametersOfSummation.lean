import Mathlib
import BlockCiphers.ShortWitnesses.Summation.CiphertextsSharesAndSummation
import Foundations.Math.Log2

/-! The quantity Δ (`sumCost`) bounds the cost of one summation step up to a constant factor. When the number v of
variables exceeds log s and vΔ is small compared with (log s)^2, `exists_rho` chooses the number ρ of variables that
one step removes. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

/-- The quantity Δ that bounds the cost of a step up to a constant factor, with u = log s. -/
def sumCost (l E D u : ℕ) : ℕ := l.log2 * (l * E).log2 * (2 + u / l.log2 ^ 2).log2 + D.log2 ^ 2

section cost
variable {l E D u ρ : ℕ} (hl : 2 ≤ l) (hE : 1 ≤ E)
include hl hE

/-- Bounds on the three factors in the first term of Δ. -/
theorem log2_factors : 1 ≤ l.log2 ∧ l.log2 ≤ (l * E).log2 ∧ 1 ≤ (2 + u / l.log2 ^ 2).log2 :=
  ⟨log2_mono hl, log2_mono (Nat.le_mul_of_pos_right l hE), log2_mono (Nat.le_add_right 2 _)⟩

theorem log2_le_sumCost : 1 ≤ l.log2 ∧ l.log2 ≤ (l * E).log2 ∧ (l * E).log2 ≤ sumCost l E D u := by
  obtain ⟨ha, hb, hw⟩ := log2_factors (u := u) hl hE
  refine ⟨ha, hb, le_trans ?_ (Nat.le_add_right _ _)⟩
  exact (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_right _ hw)

omit hl hE in
theorem clog_three_mul (l : ℕ) : l.log2 ≤ Nat.clog 2 (3 * l) ∧ Nat.clog 2 (3 * l) ≤ l.log2 + 3 := by
  constructor
  · rw [Nat.log2_eq_log_two]
    exact (Nat.log_le_clog 2 l).trans (Nat.clog_mono_right 2 (by omega))
  · have := @Nat.lt_log2_self l
    exact Nat.clog_le_of_le_pow (by rw [pow_add]; omega)

omit hl hE in
theorem delta_le_aux {a b w g m r e : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) (hw : 1 ≤ w) (hm : m ≤ a + 3) (hr : r ≤ w + 1)
    (he : e ≤ b + 1) : m * r * e + m ^ 2 + (g + 1) * m + (g + 1) ^ 2 ≤ 50 * (a * b * w + g ^ 2) := by
  have first : m * r * e ≤ 4 * a * (2 * w) * (2 * b) := by gcongr <;> omega
  have square : m ^ 2 ≤ (4 * a) ^ 2 := by gcongr; omega
  have : a * a * 1 ≤ a * b * w := by gcongr
  have : 1 * 1 ≤ a * a := by gcongr
  nlinarith [sq_nonneg ((g : ℤ) - 1), sq_nonneg ((g : ℤ) + 1 - m)]

/-- The cost of a step is at most a constant times Δ. -/
theorem delta_le_sumCost (hρ : ρ ≤ u) : delta l E (D.log2 + 1) ρ ≤ 50 * sumCost l E D u := by
  obtain ⟨ha, hb, hw⟩ := log2_factors (u := u) hl hE
  obtain ⟨hm, hm'⟩ := clog_three_mul l
  refine delta_le_aux ha hb hw hm' ((clog_le_log2_succ _).trans (Nat.succ_le_succ (log2_mono ?_)))
    (clog_le_log2_succ _)
  have := Nat.div_le_div hρ (Nat.pow_le_pow_left hm 2) (by positivity)
  omega

end cost

/-- The largest multiple of m that does not exceed N / (c + 1). -/
theorem exists_multiple (c N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ ρ, m ∣ ρ ∧ (c + 1) * ρ ≤ N ∧ N + 1 ≤ (c + 1) * (ρ + m) := by
  refine ⟨m * (N / (c + 1) / m), dvd_mul_right _ _, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ m)).trans (Nat.mul_div_le _ _)
  · exact (Nat.lt_mul_div_succ N c.succ_pos).trans_le (Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ hm))

section rho
variable {c K C u v Δ ρ : ℕ} (hK : 1 ≤ K) (hC : 50 * (c + 1) * K ^ 2 ≤ C) (hΔ : C * v * Δ ≤ u ^ 2)
include hK hC

theorem mul_le_of_mul_sq_le : 50 * K ≤ C :=
  calc 50 * K = 50 * 1 * K ^ 1 := by ring
    _ ≤ 50 * (c + 1) * K ^ 2 := by gcongr <;> omega
    _ ≤ C := hC

include hΔ

/-- If the number of variables exceeds u, then Δ is small compared with u. -/
theorem mul_delta_le_of_lt (hv : u < v) : 50 * K * Δ ≤ u := by
  refine (Nat.mul_le_mul_right Δ (mul_le_of_mul_sq_le hK hC)).trans (le_of_not_gt fun h => ?_)
  nlinarith [Nat.mul_le_mul hv h]

/-- The bound that keeps the number of queries below 2 ^ ρ. -/
theorem mul_le_sq {δ : ℕ} (hδ : δ ≤ 50 * Δ) (hu : u ≤ K * ρ) : c * v * δ ≤ ρ ^ 2 := by
  refine Nat.le_of_mul_le_mul_left (c := K ^ 2) ?_ (by positivity)
  calc K ^ 2 * (c * v * δ) ≤ K ^ 2 * ((c + 1) * v * (50 * Δ)) := by gcongr; omega
    _ = 50 * (c + 1) * K ^ 2 * v * Δ := by ring
    _ ≤ C * v * Δ := by gcongr
    _ ≤ (K * ρ) ^ 2 := hΔ.trans (Nat.pow_le_pow_left hu 2)
    _ = K ^ 2 * ρ ^ 2 := by ring

end rho

theorem le_two_pow_pred {K C ρ s x : ℕ} (hK : 1 ≤ K) (hC : 50 * K ≤ C) (hρ : 2 ≤ ρ) (hu : s.log2 ≤ K * ρ)
    (hx : x ^ C ≤ s) : x ≤ 2 ^ (ρ - 1) := by
  refine (Nat.pow_le_pow_iff_left (n := C) (by omega)).1 (hx.trans (Nat.lt_log2_self.le.trans ?_))
  obtain ⟨τ, rfl⟩ : ∃ τ, ρ = τ + 1 := ⟨ρ - 1, by omega⟩
  rw [← pow_mul, Nat.add_sub_cancel]
  refine Nat.pow_le_pow_right two_pos ?_
  have : K * 1 ≤ K * τ := by gcongr; omega
  nlinarith [Nat.mul_le_mul_left τ hC]

/-- The choice of ρ, the number of variables that one step removes. -/
theorem exists_rho {c d K C n s l E v D : ℕ} (hK : 2 * (d + 1) * (c + 1) ≤ K) (hC : 50 * (c + 1) * K ^ 2 ≤ C)
    (hn : 1 ≤ n) (hs : n ≤ s) (hs' : s ≤ n ^ d) (hl : 2 ≤ l) (hE : 1 ≤ E) (hv : s.log2 < v)
    (hΔ : C * v * sumCost l E D s.log2 ≤ s.log2 ^ 2) :
    ∃ ρ, 2 ^ (c * ρ) ≤ n ∧ Nat.clog 2 (3 * l) ∣ ρ ∧ c * v * delta l E (D.log2 + 1) ρ ≤ ρ ^ 2 ∧ 1 ≤ ρ ∧ ρ ≤ s.log2 ∧
      (l * E) ^ 8 ≤ 2 ^ ρ ∧ ∀ x, x ^ C ≤ s → x ≤ 2 ^ (ρ - 1) := by
  obtain ⟨ha, hb, hb'⟩ := log2_le_sumCost (D := D) (u := s.log2) hl hE
  obtain ⟨hm, hm'⟩ := clog_three_mul l
  obtain ⟨ρ, dvd, upper, lower⟩ := exists_multiple c n.log2 (ha.trans hm)
  have hρ : ρ ≤ s.log2 := ((Nat.le_mul_of_pos_left ρ c.succ_pos).trans upper).trans (log2_mono hs)
  have hK1 : 1 ≤ K := le_trans (Nat.succ_le_of_lt (by positivity)) hK
  have few := mul_delta_le_of_lt hK1 hC hΔ hv
  have hu : s.log2 ≤ d * (n.log2 + 1) := mul_comm d _ ▸ log2_le_of_le_pow hs'
  -- at most half is lost by rounding to a multiple
  have huρ : s.log2 ≤ K * ρ := by
    have h₁ : 2 * s.log2 ≤ K * (ρ + Nat.clog 2 (3 * l)) :=
      calc 2 * s.log2 ≤ 2 * ((d + 1) * ((c + 1) * (ρ + Nat.clog 2 (3 * l)))) :=
            Nat.mul_le_mul_left 2 (hu.trans (Nat.mul_le_mul d.le_succ lower))
        _ = 2 * (d + 1) * (c + 1) * (ρ + Nat.clog 2 (3 * l)) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hK
    have h₂ : K * Nat.clog 2 (3 * l) ≤ K * (4 * sumCost l E D s.log2) := Nat.mul_le_mul_left K (by omega)
    linarith [Nat.zero_le (K * sumCost l E D s.log2)]
  have hΔρ : 50 * sumCost l E D s.log2 ≤ ρ := Nat.le_of_mul_le_mul_left (by linarith) hK1
  refine ⟨ρ, ?_, dvd, mul_le_sq hK1 hC hΔ (delta_le_sumCost hl hE hρ) huρ, by omega, hρ, ?_,
    fun x => le_two_pow_pred hK1 (mul_le_of_mul_sq_le hK1 hC) (by omega) huρ⟩
  · exact (Nat.le_log2 (by omega)).1 ((Nat.mul_le_mul_right ρ c.le_succ).trans upper)
  · exact (pow_le_two_pow_log2 _ 8).trans (Nat.pow_le_pow_right two_pos (by omega))

end Pke.Kdm
