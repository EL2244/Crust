import ShannonKEM.Bridge.Security
import ShannonKEM.Statements.ManyKeys
/-!
# From weights to square roots

The general form bounds the advantage by `A / x + B / y + C / z`, for all rational weights with
`x + y + z = 1`. The infimum of these bounds is (√A + √B + √C)².
-/
noncomputable section
namespace ShannonKEM.KEM.ManyKeys
open Bridge
open Scheme (Weights)

theorem exists_weights {A B c V N t : ℝ} (hc : 0 < c)
    (above : (√A + √B + √(c * (V + 2 * √N + 2))) ^ 2 < t) :
    ∃ p : Weights, A / p.x + B / p.y + c * (V + N / p.σ + p.σ + 2) / p.z ≤ t := by
  have rational (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ x : ℚ, 0 < x ∧ a < (x : ℝ) ^ 2 ∧ x < √a + ε := by
    obtain ⟨x, low, high⟩ := exists_rat_btwn (lt_add_of_pos_right √a hε)
    exact ⟨x, Rat.cast_pos.1 ((Real.sqrt_nonneg a).trans_lt low), Real.lt_sq_of_sqrt_lt low, high⟩
  have room := div_pos (sub_pos.2 (Real.lt_sqrt_of_sq_lt above)) three_pos
  obtain ⟨α, α_pos, hA, hα⟩ := rational A room
  obtain ⟨β, β_pos, hB, hβ⟩ := rational B room
  obtain ⟨γ, γ_pos, hC, hγ⟩ := rational (c * (V + 2 * √N + 2)) room
  obtain ⟨σ, σ_pos, hN, hσ⟩ := rational N (half_pos (sub_pos.2 ((lt_div_iff₀' hc).2 hC)))
  have guessing : c * (V + N / σ + σ + 2) ≤ (γ : ℝ) ^ 2 := by
    have : N / σ ≤ σ := div_le_of_le_mul₀ (by positivity) (by positivity) (sq (σ : ℝ) ▸ hN.le)
    exact (le_div_iff₀' hc).1 (by linarith)
  refine ⟨⟨α / (α + β + γ), β / (α + β + γ), γ / (α + β + γ), σ,
    by positivity, by positivity, by positivity, by field_simp, σ_pos⟩, ?_⟩
  push_cast
  calc _ ≤ (α : ℝ) ^ 2 / (α / (α + β + γ)) + (β : ℝ) ^ 2 / (β / (α + β + γ)) +
        (γ : ℝ) ^ 2 / (γ / (α + β + γ)) := by gcongr
    _ = (α + β + γ) ^ 2 := by field_simp
    _ ≤ t := (Real.le_sqrt' (by positivity)).1 (by linarith)

/-- The numbers of the statement are at least those that are proved in the general form. -/
abbrev SameNumbers (L : ManyKeyLevel) (Y : ParameterSet) : Prop :=
  ((8 ≤ L.params.t ∧ L.params.ℓA ≤ 128) ∧ 256 ≤ L.params.keyLength ∧ L.params.keyLength ≤ 384) ∧
  (0 < L.params.κ ∧ Y.constants.ΦA ≤ L.ΦA ∧ Y.constants.ΦB ≤ L.ΦB) ∧
  (L.Wmax ≤ 2 ^ Y.constants.lgWmax ∧
    2 ^ Y.constants.lgG ≤ L.G ∧ 2 ^ Y.constants.s ≤ L.GS ∧ 2 ^ Y.constants.u ≤ L.GU) ∧
  Y.encryptionGates = 2 ^ 30 * L.c₁ ∧ Y.encryptionQueries = 2 ^ 16 * L.c₂

/-- The general theorems have been proved for the parameter set `L`, with the constants `Y`. -/
structure Proved (L : ManyKeyLevel) (Y : ParameterSet) : Prop where
  theorems : (withParams Y L.params).Theorems
  fits : Correctness.Fits L.params
  problem : L.problem = ⟨Y.n, Y.r, L.params.t⟩
  failures : Y.constants.f = L.f₁ ∧ Y.constants.f' = L.f₃₂ ∧ Y.constants.f'' = L.fAll
  numbers : SameNumbers L Y

variable {L : ManyKeyLevel} {Y : ParameterSet}

theorem perStep_nonneg (L : ManyKeyLevel) (WA WB U V N h) : 0 ≤ L.perStep WA WB U V N h := by
  unfold ManyKeyLevel.perStep ManyKeyLevel.δ
  positivity

theorem Proved.hard (proved : Proved L Y) {W : ℕ} (range : W ∈ Finset.Ioc 0 L.Wmax)
    (hard : L.problem.IsHard W) :
    (0 < W ∧ W ≤ 2 ^ Y.constants.lgWmax) ∧ DecodingIsHard W Y.n Y.r L.params.t :=
  ⟨(Finset.mem_Ioc.1 range).imp_right (·.trans proved.numbers.2.2.1.1),
    decodingIsHard (p := ⟨Y.n, Y.r, L.params.t⟩) (proved.problem ▸ hard) le_rfl⟩

theorem Proved.le_perStep (proved : Proved L Y) {WA WB U V N h : ℕ} {a T rest : ℝ} (hh : 0 < h)
    (hT : 0 < T)
    (bound : ∀ p, a ≤ T * (dimensions L.params).advantagePerStep Y.constants p WA WB U V N h + rest) :
    a ≤ T * L.perStep WA WB U V N h + rest := by
  obtain ⟨chain, lossA, lossB⟩ := proved.numbers.2.1
  obtain ⟨one, many, all⟩ := proved.failures
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hT, ManyKeyLevel.perStep, ← sub_le_iff_le_add,
    ← sub_le_iff_le_add]
  refine le_of_forall_gt_imp_ge_of_dense fun t above => ?_
  rw [mul_div_right_comm (1.02 : ℝ)] at above
  obtain ⟨p, le⟩ := exists_weights (by positivity) above
  obtain ⟨x, y, -⟩ := p.ok
  refine le_trans ?_ le
  rw [sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀' hT, sub_le_iff_le_add]
  refine (bound p).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hT.le) le_rfl)
  simp only [Scheme.Parameters.advantagePerStep, Scheme.Constants.worstFailure, ManyKeyLevel.δ, one,
    many, all, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]
  rw [mul_div_right_comm (102 / 100 : ℝ), show (102 / 100 : ℝ) = 1.02 by norm_num,
    show (1004 / 1000 : ℝ) = 1.004 by norm_num]
  gcongr

end ShannonKEM.KEM.ManyKeys
