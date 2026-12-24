import TowerBytes.QuantumFunctionSteps
/-! The bounds of the classical and quantum end theorems in numbers, at margins 4, 8, 8; c = the exponent of the child (140 or more). Arithmetic only. -/
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher (ρ)
noncomputable def cG (x : ℕ) (Q : ℝ) : ℝ := Q * (1 / 2 ^ (128 + x)) + Q ^ 2 / 2 ^ 257
noncomputable def cH (x : ℕ) (Q : ℝ) : ℝ := ρ ^ 2 * (Q * (1 / 2 ^ (128 + x) + 1 / 2 ^ 215) + 5 / 6 * Q ^ 2 / 2 ^ 256)
noncomputable def cK (x : ℕ) (Q : ℝ) : ℝ := ρ ^ 2 * (Q * (1 / 2 ^ (128 + x)) + 5 / 6 * Q ^ 2 / 2 ^ 256)
noncomputable def cC (c : ℕ) (Q : ℝ) : ℝ := ρ * (Q * (1 / 2 ^ c) + 1 / 2 * Q ^ 2 / 2 ^ 256)
/-- one step alone is below 1 at 2^128.43, 2^128.12, 2^128.12, 2^128.49 calls; with one number of calls at every level three steps at 2^127.40, four at 2^127.26, four and two collision terms Q^2/2^257 at 2^127.03 -/
theorem bitsGraded : cG 4 (1.353 * 2 ^ 128) < 1 ∧ cH 8 (1.093 * 2 ^ 128) < 1 ∧ cK 8 (1.093 * 2 ^ 128) < 1 ∧ cC 140 (1.413 * 2 ^ 128) < 1 ∧
    (let Q := 1.326 * 2 ^ 127; cG 4 Q + (cH 8 Q + cK 8 Q) < 1) ∧ (let Q := 1.198 * 2 ^ 127; cG 4 Q + (cH 8 Q + cK 8 Q) + cC 140 Q < 1) ∧
    let Q := 1.025 * 2 ^ 127; cG 4 Q + (cH 8 Q + cK 8 Q) + cC 140 Q + 2 * (Q ^ 2 / 2 ^ 257) < 1 := by
  simp only [cG, cH, cK, cC, ρ]; set_option exponentiation.threshold 300 in norm_num
/-- quantum programs, one step alone: 4 T^2 (e + 2 n) is below 1 at 2^64.99 (G), 2^66.98 (H), 2^66.99 (K), 2^68.99 (child 140), 2^78.99 (child 160) queries -/
theorem bitsGradedQ : (let T : ℝ := 1.999 * 2 ^ 64; 4 * T ^ 2 * (1 / 2 ^ (128 + 4) + 2 * (T / 2 ^ 256)) < 1) ∧ (let T : ℝ := 1.984 * 2 ^ 66; 4 * T ^ 2 * ((1 + 1 / 2 ^ 6) * (1 / 2 ^ (128 + 8) + 1 / 2 ^ 215) + 2 * ((2 + 3 * T) / 2 ^ 256)) < 1) ∧
    (let T : ℝ := 1.998 * 2 ^ 66; 4 * T ^ 2 * ((1 + 1 / 2 ^ 10) * (1 / 2 ^ (128 + 8)) + 2 * (2 * T / 2 ^ 256)) < 1) ∧ (let T : ℝ := 1.999 * 2 ^ 68; 4 * T ^ 2 * (1 / 2 ^ 140 + 2 * (T / 2 ^ 256)) < 1) ∧
    let T : ℝ := 1.999 * 2 ^ 78; 4 * T ^ 2 * (1 / 2 ^ 160 + 2 * (T / 2 ^ 256)) < 1 := by norm_num
#print axioms bitsGraded
#print axioms bitsGradedQ
end TowerProofs.ByteImages.FTwoLanes
