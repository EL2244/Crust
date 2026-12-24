import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Pads.TwoPartDecomposition.LowDegreeModuloProducts
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PolynomialAndSubexponentialHardness

/-! Hard equations give sums of products that are hard to predict, at all large lengths, for polynomial and for
subexponential size. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Pke.WeakPrfs.Lin Filter Goldreich

theorem unpredictableSums_allLengths (W : UnpredictableSumStep) {K t ρ ρ' c : ℕ} (t0 : 0 < t) (hρ : 4 * t * ρ' + 3 ≤ ρ) :
    ((∀ j, HardEquations K t ρ c (ThreeXors.polynomialSize j)) → ∀ j, UnpredictableSums K ρ' c (ThreeXors.polynomialSize j)) ∧ ∀ s, 0 < s → HardEquations K t ρ c (ThreeXors.subexponentialSize s) → UnpredictableSums K ρ' c (ThreeXors.subexponentialSize (2 * t * (2 * s))) := by
  obtain ⟨cW, W⟩ := W
  have ev : ∀ᶠ u : ℕ in atTop, ρ * u ≤ 2 ^ u := by growth
  obtain ⟨N₀, ev⟩ := eventually_atTop.1 ev
  have step {L L' : ℕ → ℕ → Prop} {N₁ : ℕ} (T : HardEquations K t ρ c L)
      (h : ∀ z j, N₁ ≤ z / (2 * t) → z ≤ 2 * (2 * t) * (z / (2 * t)) → L' z j → L (z / (2 * t)) (j + cW * (ρ + c) * (z / (2 * t)))) : UnpredictableSums K ρ' c L' := by
    obtain ⟨N, T⟩ := T
    refine ⟨(N + N₀ + N₁ + cW + 1) * (2 * t), fun z hz j hj => ?_⟩
    have z1 : N + N₀ + N₁ + cW + 1 ≤ z / (2 * t) := (Nat.le_div_iff_mul_le (by omega)).2 hz
    have hi := LongLabels.div_hi (F := 2 * t) (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hz)
    have lo : 2 * t * (z / (2 * t)) ≤ z := Nat.mul_div_le _ _
    have h := h z j (by omega) hi hj
    generalize z / (2 * t) = u at *
    have tu : u ≤ t * u := Nat.le_mul_of_pos_left _ t0
    rw [mul_assoc] at lo
    have fit : ρ' * z + 3 * u ≤ ρ * u :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _).trans (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right u hρ))
    exact (W u K z _ _ _ j _ (by omega) (by omega) fit (ev u (by omega)) (le_of_eq (by ring))
      ((T u (by omega) _ h).mono (by omega) le_rfl le_rfl)).mono le_rfl (pw (Nat.mul_le_mul_left _ (by omega)))
  refine ⟨fun T q => step (N₁ := 0) (T (q * (2 * (2 * t)) + cW * (ρ + c))) fun z j _ hi hj => ?_, fun s hs T => ?_⟩
  · show _ ≤ _
    rw [Nat.add_mul, mul_assoc q]
    exact Nat.add_le_add_right (le_trans hj (Nat.mul_le_mul_left _ hi)) _
  · obtain ⟨N₁, h⟩ := AnyPredicate.en_sub (cW * (ρ + c)) s hs
    exact step (N₁ := N₁) T fun z j lo _ hj => h _ lo j (by rw [Nat.div_div_eq_div_mul]; exact hj)

end BlockCiphers.LargeSBoxes
