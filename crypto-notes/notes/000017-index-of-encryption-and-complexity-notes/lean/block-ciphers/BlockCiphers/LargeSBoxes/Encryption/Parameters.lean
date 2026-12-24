import BlockCiphers.LargeSBoxes.Notions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! The choice of the number of segments and of the number of examples. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Pke.WeakPrfs.Lin Filter Goldreich

theorem exists_near_sqrt (R : ℕ) : ∃ K, 0 < K ∧ R ≤ K * K ∧ K * K ≤ 4 * (R + 1) := by
  induction R with
  | zero => exact ⟨1, by decide, by decide, by decide⟩
  | succ R ih =>
    obtain ⟨K, a, b, c⟩ := ih
    rcases b.lt_or_eq with lt | e
    · exact ⟨K, a, lt, by omega⟩
    · have e' : (K + 1) * (K + 1) = K * K + 2 * K + 1 := by ring
      have : K ≤ K * K := Nat.le_mul_of_pos_left _ a
      exact ⟨K + 1, by omega, by omega, by omega⟩

theorem choose_segments (C d : ℕ) : ∃ r₀, ∀ r ≥ r₀, ∀ ρ, r ^ (d + 1) ≤ ρ ^ (2 * d) → 0 < d →
    ∃ R K, r = R + 1 ∧ 0 < K ∧ R ≤ K * K ∧ 0 < ρ ∧ C * K * K ^ (2 * d) ≤ ρ ^ (2 * d) := by
  refine ⟨(4 ^ (d + 1) * C) ^ 2 + 1, fun R hR ρ hρ hd => ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  obtain ⟨K, K0, lo, hi⟩ := exists_near_sqrt R
  have CK : 4 ^ (d + 1) * C ≤ K := (Nat.pow_le_pow_iff_left (n := 2) (by omega)).1 (by rw [sq K]; omega)
  have ρ0 : 0 < ρ := Nat.pos_of_ne_zero fun e => by
    have := Nat.pow_pos (n := d + 1) (Nat.succ_pos R)
    rw [e, Nat.zero_pow (by omega)] at hρ
    exact absurd hρ (not_le.2 this)
  have fit : 4 ^ (d + 1) * (C * K * K ^ (2 * d)) ≤ 4 ^ (d + 1) * ρ ^ (2 * d) :=
    calc _ = 4 ^ (d + 1) * C * (K * K ^ (2 * d)) := by rw [mul_assoc, mul_assoc]
      _ ≤ K * (K * K ^ (2 * d)) := Nat.mul_le_mul_right _ CK
      _ = (K * K) ^ (d + 1) := by rw [pow_succ, pow_mul, sq, ← mul_assoc, mul_comm]
      _ ≤ (4 * (R + 1)) ^ (d + 1) := Nat.pow_le_pow_left hi _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hρ
  exact ⟨R, K, rfl, K0, lo, ρ0, Nat.le_of_mul_le_mul_left fit (Nat.pow_pos (by omega))⟩

theorem choose_examples (C ρ₀ : ℕ) {d : ℕ} (hd : 0 < d) : ∃ C', ∀ K t ρ, 0 < K → 0 < t → C' * K * t ^ d ≤ ρ ^ d →
    ∃ ρ', ρ₀ ≤ ρ ∧ 4 * t * ρ' + 3 ≤ ρ ∧ C * K ≤ ρ' ^ d := by
  refine ⟨16 ^ d * (C + 1) + ρ₀ ^ d, fun K t ρ K0 t0 le => ?_⟩
  have td : 0 < t ^ d := Nat.pow_pos t0
  have root {a b : ℕ} (h : a ^ d ≤ b ^ d) : a ≤ b := (Nat.pow_le_pow_iff_left (by omega)).1 h
  have r0 : ρ₀ ≤ ρ := root (le_trans ((Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_right _ K0).trans (Nat.le_mul_of_pos_right _ td))) le)
  have l1 : (16 * t) ^ d * ((C + 1) * K) ≤ ρ ^ d :=
    le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K (Nat.le_add_right _ _))).trans le)
  have r1 : 16 * t ≤ ρ := root ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) K0)).trans l1)
  have hi := LongLabels.div_hi (y := ρ) (F := 8 * t) (by omega) (by omega)
  have lo : 8 * t * (ρ / (8 * t)) ≤ ρ := Nat.mul_div_le _ _
  generalize ρ / (8 * t) = ρ' at *
  have l2 := l1.trans (Nat.pow_le_pow_left hi d)
  rw [show 2 * (8 * t) = 16 * t by omega, mul_pow (16 * t)] at l2
  exact ⟨ρ', r0, by rw [mul_assoc] at lo ⊢; omega,
    (Nat.mul_le_mul_right K (Nat.le_succ C)).trans (Nat.le_of_mul_le_mul_left l2 (Nat.pow_pos (by omega)))⟩

theorem choose_parameters (C ρ₀ : ℕ) {d : ℕ} (hd : 0 < d) : ∃ r₀, ∀ r ≥ r₀, ∀ ρ, r ^ (d + 1) ≤ ρ ^ (2 * d) →
    ∃ R K ρ', r = R + 1 ∧ 0 < K ∧ R ≤ K * K ∧ 0 < ρ ∧ ρ₀ ≤ ρ ∧ 4 * K * ρ' + 3 ≤ ρ ∧ C * K ≤ ρ' ^ (2 * d) := by
  obtain ⟨C', examples⟩ := choose_examples C ρ₀ (d := 2 * d) (by omega)
  obtain ⟨r₀, segments⟩ := choose_segments C' d
  refine ⟨r₀, fun r hr ρ hρ => ?_⟩
  obtain ⟨R, K, e, K0, lo, ρ0, fit⟩ := segments r hr ρ hρ hd
  obtain ⟨ρ', h⟩ := examples K K ρ K0 K0 fit
  exact ⟨R, K, ρ', e, K0, lo, ρ0, h⟩

end BlockCiphers.LargeSBoxes
