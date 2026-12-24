import BlockCiphers.LargeSBoxes.Notions
import ThreeXors.Pads.TwoPartDecomposition.LowDegreeModuloProducts
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PolynomialAndSubexponentialHardness

/-! Hardness of key recovery gives hard equations, at all large lengths, for polynomial and for subexponential size. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Pke.LookupMatrices Goldreich

theorem hardEquations_allLengths (I : AssumptionStep) (Ma : CircuitSizeStep) (Tu : BackwardStep) (Fo : CutChainStep) : ∃ c, ∀ R K ρ, 0 < K → R ≤ K * K → 0 < ρ →
    ((∀ j, KeyRecoveryIsHard (R + 1) ρ (ThreeXors.polynomialSize j)) → ∀ j, HardEquations K K ρ c (ThreeXors.polynomialSize j)) ∧ ∀ s, 0 < s → KeyRecoveryIsHard (R + 1) ρ (ThreeXors.subexponentialSize s) → HardEquations K K ρ c (ThreeXors.subexponentialSize (2 * s)) := by
  obtain ⟨cM, Ma⟩ := Ma
  obtain ⟨cT, Tu⟩ := Tu
  refine ⟨2 * cM + 2, fun R K ρ K0 hK ρ0 => ?_⟩
  have step {L L' : ℕ → ℕ → Prop} {N₁ : ℕ} (T : KeyRecoveryIsHard (R + 1) ρ L) (h : ∀ u ≥ N₁, ∀ j, L' u j → L u (j + (cT * ρ + cT + 1) * u)) :
      HardEquations K K ρ (2 * cM + 2) L' := by
    obtain ⟨N, T⟩ := I _ _ _ T
    refine ⟨N + N₁ + R + 1, fun u hu j hj => ?_⟩
    have ow := T u (by omega) _ (h u (by omega) j hj)
    have uu : u ≤ 2 ^ u := Nat.lt_two_pow_self.le
    have uρ : u ≤ ρ * u := Nat.le_mul_of_pos_left _ ρ0
    have b1 : cM ≤ cM * u := Nat.le_mul_of_pos_right _ (by omega)
    have b2 : cT ≤ cT * u := Nat.le_mul_of_pos_right _ (by omega)
    have e1 : (2 * cM + 2) * u = 2 * (cM * u) + 2 * u := by ring
    have e2 : (cT * ρ + cT + 1) * u = cT * (ρ * u) + cT * u + u := by ring
    refine ⟨Fin R → V u, inferInstance, inferInstance, inferInstance, backwardChain u R, ?_, (Ma u R u le_rfl (by omega)).2.2.mono (pw (by omega)),
      fun b => ((Fo u R K b K0 hK).key inverseTable).mono le_rfl (Nat.zero_le _),
      Tu u R _ _ (ρ * u) uρ (le_trans (by omega) (pw uρ)) le_rfl fun C hC => ow C (hC.mono ?_)⟩
    · simp only [len_fun, len_F2, Fintype.card_fin, mul_one]
      exact (Nat.mul_le_mul (show R ≤ 2 ^ u by omega) uu).trans (by rw [← pow_add]; exact pw (by omega))
    · have a1 := pw (show j ≤ j + cT * (ρ * u) + cT by omega)
      have a2 := pw (show cT * (ρ * u) + cT ≤ j + cT * (ρ * u) + cT by omega)
      exact (Nat.add_le_add a1 a2).trans (le_trans (le_of_eq (by ring)) (pw (show j + cT * (ρ * u) + cT + 1 ≤ _ by omega)))
  refine ⟨fun T q => step (N₁ := 0) (T (q + (cT * ρ + cT + 1))) fun u _ j hj => ?_, fun s hs T => ?_⟩
  · show _ ≤ _
    rw [Nat.add_mul q]
    exact Nat.add_le_add_right hj _
  · obtain ⟨N₁, h⟩ := AnyPredicate.en_sub (cT * ρ + cT + 1) s hs
    exact step T h

end BlockCiphers.LargeSBoxes
