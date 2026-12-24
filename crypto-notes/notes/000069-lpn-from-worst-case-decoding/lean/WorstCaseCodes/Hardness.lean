import Shared.Cryptography.Noise.LPN
import Shared.LinearAlgebra.GrowthTactic
import WorstCaseCodes.Background.OracleCircuits
import WorstCaseCodes.Statements

/-!
# Theorem 1.2 from Theorem 3.1

A small circuit that solves LPN with `k` unknowns, put in place of the decoder's oracle, gives a small circuit that decodes
every good self-orthogonal code of length `2k`. So the assumption makes the search problem hard, and search reduces to
decision. Theorem 3.1 is proved here for real `w` and `τ`, so nothing has to be rounded.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter LinearCode Real

/-- For `n = 2k`, `w = n ^ a` and `τ = k ^ (-φ)`, the conditions of Theorem 3.1 hold for all large `k`. -/
private theorem eventually_conditions {a φ γ d₀ : ℝ} (ha : 0 < a) (hφ : 0 < φ) (hγ : 0 < γ) (hd : 0 < d₀)
    (room : a * (2 + γ) < 1 - φ) (C : ℝ) (c : ℕ) : ∀ᶠ k : ℕ in atTop,
      let n : ℝ := (2 * k : ℕ)
      let m : ℝ := (k ^ c : ℕ)
      C ≤ n ^ a ∧ (k : ℝ) ^ (-φ) ≤ 1 / 2 ∧ C * (n ^ a) ^ (2 + γ) * log (4 * m * n / (1 / m)) ≤ (k : ℝ) ^ (-φ) * n ∧
        n * (n ^ a) ^ (-γ / 3) ≤ d₀ * n := by
  have shrinks : a * (-γ / 3) < 0 := by linarith [mul_pos ha hγ]
  simp only [← rpow_mul (Nat.cast_nonneg _), div_div_eq_mul_div, div_one]
  generalize a * (2 + γ) = x at room
  generalize a * (-γ / 3) = y at shrinks
  growth

/-- The assumption rules out one decoder for all good codes. -/
theorem DecodingHard.not_easy {a : ℝ} (hard : DecodingHard a) : ¬DecodingEasy a := by
  rintro ⟨c, easy⟩
  obtain ⟨d₀, hd, κ, hκ, hard⟩ := hard
  obtain ⟨n, ⟨even, circuit, small, decodes⟩, fails⟩ := ((easy d₀ hd κ hκ).and_eventually (hard c)).exists
  obtain ⟨C, orthogonal, far, fails⟩ := fails even circuit small
  exact fails.not_ge (decodes C orthogonal far)

/-- Unless one decoder handles all good codes, circuits of polynomial size find the secret of LPN with negligible
probability. -/
theorem searchLPN_of_not_easy (reduction : DecoderFromSolver) {a φ : ℝ} (ha : 0 < a) (hφ : 0 < φ) (lt : φ < 1 - 2 * a)
    (hard : ¬DecodingEasy a) : SearchLPN Polynomially fun k => (k : ℝ) ^ (-φ) := by
  simp only [DecodingEasy, not_exists, not_and, not_forall, not_frequently, not_le, exists_prop] at hard
  obtain ⟨γ, hγ, γ_le, room⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ a * (2 + γ) < 1 - φ :=
    ⟨1 - 2 * a - φ, by linarith, by linarith, by linarith [mul_pos (sub_pos.2 lt) (by linarith : 0 < 1 - a)]⟩
  obtain ⟨M, fast, decodes⟩ := reduction γ hγ γ_le
  obtain ⟨d, circuit⟩ := hasRandomCirc_run fast
  intro c
  obtain ⟨c', small⟩ := Shared.polyBounded_iff_eventually.1
    (by fun_prop : Shared.PolyBounded fun k => (2 * (2 * k + k ^ c + k ^ c) + 6) ^ d)
  obtain ⟨d₀, hd, κ, hκ, hard⟩ := hard c'
  obtain ⟨C, decodes⟩ := decodes κ hκ
  filter_upwards [(by growth : Tendsto (fun k : ℕ => 2 * k) atTop atTop).eventually hard, small, eventually_gt_atTop 0,
    eventually_conditions ha hφ hγ hd room C c] with k hard small pos ⟨many, half, condition, distance⟩ m hm
  suffices full : (lpn (2 * k / 2) (k ^ c) ((k : ℝ) ^ (-φ))).SearchHard (k ^ c) (1 / (k ^ c : ℕ)) by
    rw [Nat.mul_div_cancel_left k two_pos] at full
    exact NoisyEquations.SearchHard.fewer (χ := bernoulliBit _) full (by simpa using hm)
  refine fun solver size => le_of_not_ge fun solves => ?_
  -- There is a code on which the decoder with this solver fails, and Theorem 3.1 says that it does not.
  obtain ⟨code, orthogonal, far, fails⟩ := hard (even_two_mul k) _ ((circuit _ _ _ solver size).mono
    (small.trans (Nat.pow_le_pow_left (by omega) c')))
  have succeeds := decodes (2 * k) (k ^ c) _ _ _ (by omega) (pow_pos pos c) many half
    (one_div_pos.2 (Nat.cast_pos.2 (pow_pos pos c))) condition (fun q => .pure (solver q)) solves (echelon code)
  rw [show ofGenerator (echelon code) = code from span_echelon code, one_div_one_div, Nat.ceil_natCast] at succeeds
  exact fails.not_ge (succeeds orthogonal fun x mem ne => distance.trans (far x mem ne))

theorem breaking_lpn_decodes_of : DecoderFromSolver → BreakingLPNDecodes :=
  fun reduction _ _ ha hφ lt broken => by_contra fun hard => broken (searchLPN_of_not_easy reduction ha hφ lt hard).decision

/-- **Theorem 1.2** follows from Theorem 3.1. -/
theorem lpn_from_decoding_of : DecoderFromSolver → LPNFromDecoding :=
  fun reduction _ _ ha hφ lt hard => (searchLPN_of_not_easy reduction ha hφ lt hard.not_easy).decision

end WorstCaseCodes
