import AlekhnovichSize.Background.Prange
import Shared.LinearAlgebra.GrowthTactic

/-! # Security forces large weights (Lemma A.3) -/

noncomputable section
namespace AlekhnovichSize
open Filter Real

/-- `λ - lg² λ`. For large `λ`, this many bits of security survive any polynomial loss. -/
def nearly (lam : ℕ) : ℝ := lam - logb 2 lam ^ 2

theorem eventually_le_nearly {ε : ℝ} (pos : 0 < ε) : ∀ᶠ lam : ℕ in atTop, (1 - ε) * lam ≤ nearly lam := by
  filter_upwards [show ∀ᶠ lam : ℕ in atTop, logb 2 lam ^ 2 ≤ ε * lam by growth] with lam h
  unfold nearly
  linarith

section
variable {n m r t : ℕ} {s : ℝ} (h : ResistsPrange n r t s) (split : n = r + m) (pos : 0 < s) (checks : s ≤ r)
include h split pos checks

/-- A cruder form of (A.3), which holds for every weight. -/
theorem ResistsPrange.le_weight_mul_log : s / 3 ≤ t * logb 2 (1 + 2 * m / r) := by
  have hm : s ≤ m := by simpa [split] using h.dimension
  have r0 : (0 : ℝ) < r := pos.trans_le checks
  have m0 : (0 : ℝ) < m := pos.trans_le hm
  rcases le_total (2 * t : ℝ) r with light | heavy
  · refine le_trans (by linarith) ((h.weight (by exact_mod_cast show (t : ℝ) < r by linarith)).trans ?_)
    refine mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two ?_ ?_) t.cast_nonneg
    · exact div_pos (by push_cast [split]; linarith) (by linarith)
    · rw [one_add_div r0.ne', div_le_div_iff₀ (by linarith) r0]
      push_cast [split]
      nlinarith
  · have one : (1 : ℝ) ≤ 1 + 2 * m / r := le_add_of_nonneg_right (by positivity)
    have log_ge : 2 * m / (r + 2 * m) ≤ logb 2 (1 + 2 * m / r) :=
      le_trans (le_of_eq (by field_simp; ring)) ((one_sub_inv_le_log_of_pos (by positivity)).trans (log_le_logb_two one))
    refine le_trans ?_ (mul_le_mul (show (r / 2 : ℝ) ≤ t by linarith) log_ge (by positivity) t.cast_nonneg)
    rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith

/-- On average, `Ω(s / lg n)` of the errors fall in any given `m = n - r` positions. -/
theorem ResistsPrange.le_spread : s ≤ 24 * logb 2 n * (t * m / n) := by
  have hm : s ≤ m := by simpa [split] using h.dimension
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast show 0 < r by exact_mod_cast pos.trans_le checks
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast show 0 < m by exact_mod_cast pos.trans_le hm
  have hn : (n : ℝ) = r + m := by exact_mod_cast split
  have n0 : (0 : ℝ) < n := by linarith
  have lg : 1 ≤ logb 2 n := (le_logb_iff_rpow_le one_lt_two n0).2 (by rw [rpow_one]; linarith)
  suffices logb 2 (1 + 2 * m / r) ≤ 8 * logb 2 n * (m / n) by
    have := (h.le_weight_mul_log split pos checks).trans (mul_le_mul_of_nonneg_left this t.cast_nonneg)
    rw [mul_div_assoc]
    linarith
  rcases le_total (m : ℝ) r with le | le
  · have h₁ : logb 2 (1 + 2 * m / r) ≤ 2 * (2 * m / r) := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * m / r by positivity)
      have : (0 : ℝ) ≤ 2 * m / r := by positivity
      rw [logb, div_le_iff₀ (log_pos one_lt_two)]
      nlinarith [log_two_gt_d9]
    have h₂ : (2 * m / r : ℝ) ≤ 4 * (m / n) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) n0]
      nlinarith
    nlinarith [show (0 : ℝ) ≤ m / n by positivity]
  · have h₁ : logb 2 (1 + 2 * m / r) ≤ logb 2 ((n : ℝ) ^ 2) := logb_le_logb_of_le one_lt_two (by positivity)
      (by nlinarith [div_le_self (show (0 : ℝ) ≤ 2 * m by positivity) r1])
    have h₂ : (1 / 2 : ℝ) ≤ m / n := (le_div_iff₀ n0).2 (by linarith)
    rw [logb_pow] at h₁
    push_cast at h₁
    nlinarith

end

/-- What the hypotheses of the size bound say about the parameters alone. -/
structure Exchange.Sound (P : Exchange) (lam c : ℕ) : Prop extends P.Admissible where
  length : P.n ≤ lam ^ c
  recipient : ResistsPrange P.n P.kA P.tA (nearly lam)
  sender : ResistsPrange P.n P.kB P.tB (nearly lam)

theorem Exchange.Admissible.n_pos {P : Exchange} (h : P.Admissible) : 0 < P.n := by
  have := h.positive
  have := h.weights
  omega

/-- **Lemma A.3,** inequality (A.3). -/
theorem eventually_sound (c : ℕ) :
    ∀ᶠ lam : ℕ in atTop, ∀ (P : Exchange) (K : AlekhnovichKEM P), K.Achieves lam c → P.Sound lam c := by
  filter_upwards [show ∀ᶠ lam : ℕ in atTop, logb 2 (120 * ((lam : ℝ) ^ c) ^ 5) ≤ logb 2 lam ^ 2 by growth] with lam loss P K h
  have pos := h.admissible.n_pos
  have pos' : (0 : ℝ) < P.n := by exact_mod_cast pos
  have length : (P.n : ℝ) ≤ (lam : ℝ) ^ c := by exact_mod_cast h.length
  have le : nearly lam ≤ lam - logb 2 (120 * (P.n : ℝ) ^ 5) :=
    sub_le_sub_left ((logb_le_logb_of_le one_lt_two (by positivity) (by gcongr)).trans loss) _
  exact ⟨h.admissible, h.length, (resistsPrange h.recipientHard pos (Nat.le_add_right ..)).mono le,
    (resistsPrange h.senderHard pos (Nat.le_add_left ..)).mono le⟩

namespace Exchange.Sound
variable {P : Exchange} {lam c : ℕ} (h : P.Sound lam c)
include h

theorem le_kA : nearly lam ≤ P.kA := by simpa using h.sender.dimension

theorem le_kB : nearly lam ≤ P.kB := by simpa using h.recipient.dimension

end Exchange.Sound

/-- **Lemma A.3.** The halves `vᵢ` and `wⱼ` of the error vectors, which meet the matrix, have far more than `λ / lg² λ` ones on
average. -/
theorem eventually_spread (c : ℕ) (M : ℝ) : ∀ᶠ lam : ℕ in atTop, ∀ P : Exchange, P.Sound lam c →
    M * (lam / logb 2 lam ^ 2) ≤ P.tA * P.kB / P.n ∧ M * (lam / logb 2 lam ^ 2) ≤ P.tB * P.kA / P.n := by
  filter_upwards [eventually_le_nearly one_half_pos, eventually_gt_atTop 1,
    show ∀ᶠ lam : ℕ in atTop, 24 * ((c + 1) * logb 2 lam) * (M * (lam / logb 2 lam ^ 2)) ≤ lam / 2 by growth]
    with lam half one small P h
  have one' : (1 : ℝ) < lam := by exact_mod_cast one
  have lg := logb_pos one_lt_two one'
  have pos : 0 < nearly lam := by linarith
  have length : logb 2 P.n ≤ (c + 1) * logb 2 lam := by
    have := logb_le_logb_of_le one_lt_two (x := P.n) (y := (lam : ℝ) ^ c) (by exact_mod_cast h.n_pos) (by exact_mod_cast h.length)
    rw [logb_pow] at this
    linarith
  have key {x : ℝ} (hx : nearly lam ≤ 24 * logb 2 P.n * x) (x0 : 0 ≤ x) : M * (lam / logb 2 lam ^ 2) ≤ x :=
    le_of_mul_le_mul_left (a := 24 * ((c + 1) * logb 2 lam)) (by linarith [mul_le_mul_of_nonneg_right length x0]) (by positivity)
  exact ⟨key (h.recipient.le_spread rfl pos h.le_kA) (by positivity),
    key (h.sender.le_spread (add_comm ..) pos h.le_kB) (by positivity)⟩

end AlekhnovichSize
