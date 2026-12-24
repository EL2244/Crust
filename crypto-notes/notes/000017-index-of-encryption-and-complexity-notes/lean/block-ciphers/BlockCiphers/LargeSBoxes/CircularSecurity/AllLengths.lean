import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! Hard equations make the hint problem hard, at all large lengths, for polynomial and for subexponential size. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Pke.WeakPrfs.Lin Filter Goldreich

theorem hardHints_allLengths (H : HardHintsStep) (c : ℕ) : ∃ ρ₀, ∀ K t ρ, ρ₀ ≤ ρ →
    ((∀ j, HardEquations K t ρ c (ThreeXors.polynomialSize j)) → ThreeXors.HintHardPolynomially) ∧ ∀ s, 0 < s → HardEquations K t ρ c (ThreeXors.subexponentialSize s) → ∃ r, 0 < r ∧ ThreeXors.HintHardSubexponentially r := by
  obtain ⟨F, F0, H⟩ := H c
  refine ⟨2 * F + 3, fun K t ρ hρ => ?_⟩
  have fit {y z : ℕ} (hi : y ≤ 2 * F * z) : y + 3 * z ≤ ρ * z := le_trans (by rw [Nat.add_mul]; omega) (Nat.mul_le_mul_right z hρ)
  refine ⟨fun T j => ?_, fun s s0 T => ?_⟩
  · obtain ⟨N, T⟩ := T (F * (j * (2 * F) + ρ))
    have ev : ∀ᶠ z : ℕ in atTop, F * (j * (2 * F) + ρ) * z ≤ 2 ^ z := by growth
    obtain ⟨N₁, ev⟩ := eventually_atTop.1 ev
    refine ⟨(N + N₁ + F + 1) * F, fun y hy => ?_⟩
    have z1 : N + N₁ + F + 1 ≤ y / F := (Nat.le_div_iff_mul_le F0).2 hy
    have hi := LongLabels.div_hi F0 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hy)
    have lo : F * (y / F) ≤ y := Nat.mul_div_le _ _
    generalize y / F = z at *
    have a' : F * (j * y + ρ * z) ≤ F * (j * (2 * F) + ρ) * z := by
      rw [mul_assoc, Nat.add_mul, mul_assoc j]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
    exact H z K _ y _ _ (by omega) lo (fit hi) (a'.trans (ev z (by omega))) (T z (by omega) _ a')
  · obtain ⟨N, T⟩ := T
    obtain ⟨N₁, ev⟩ := LongLabels.grow F ρ s s0
    refine ⟨F * s * 2, by positivity, (N + N₁ + F + 1) * F, fun y hy => ?_⟩
    have z1 : N + N₁ + F + 1 ≤ y / F := (Nat.le_div_iff_mul_le F0).2 hy
    have hi := LongLabels.div_hi F0 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hy)
    have lo : F * (y / F) ≤ y := Nat.mul_div_le _ _
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    generalize y / F = z at *
    have a' := ev z (by omega)
    exact H z K _ y _ _ (by omega) lo (fit hi) (a'.trans (pw (Nat.div_le_self _ _))) (T z (by omega) _ a')

end BlockCiphers.LargeSBoxes
