import LayoutProtocol.RowInequalityChecker
import LayoutProtocol.CertifiedRowKnowledge
import LayoutProtocol.WideRowDefs
/-! Rows over F_(2^32). -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
set_option maxRecDepth 100000
noncomputable section
def check32 (r : Row) : Bool :=
  force (r.μ * r.k₀ + 32 * 4 * r.μ) fun d => force (r.ρ - 1) fun mm =>
  decide (1 ≤ r.μ ∧ d + mm + 8 ≤ r.As ∧ r.μ * r.k₀ + 29 ≤ r.As ∧ 0 < r.ρ ∧ 0 < r.ep ∧ 0 < r.s ∧
    2 * r.s + r.t ≤ r.μ * r.k₀ ∧ 3 * (d + mm) ≤ r.ℓ ∧ r.ℓ ≤ 2 ^ 17) &&
  force (ch r.ℓ (d + mm)) fun n0 => force (ch r.ℓ (d + (mm + 1))) fun n1 =>
  force (ch (r.As - mm) d) fun d0 => force (ch (r.As - (mm + 1)) d) fun d1 =>
  below ((r.dd ^ r.s + ch (r.μ * r.k₀ + 2 * (32 * 4 * r.μ) + 2 * mm + r.s - 1) r.s) *
      (2 ^ 32 * (2 * n0 * d1 + n1 * d0) * 2 ^ 140) ^ 2)
    ((2 ^ 128) ^ r.s * ((2 ^ 32 - 1) * r.ep * (d0 * d1)) ^ 2) r.b1 &&
  below (n1 * (2 ^ 140 * 2 ^ 128 * (2 ^ 128 - 2 ^ 64)) + d1 * (2 ^ 32) ^ (mm + 1) *
      (r.ep * 2 ^ 128 * (2 ^ 128 - 2 ^ 64) + 2 ^ 140 * (2 ^ 128 - 2 ^ 64) + 2 ^ 140 * 2 ^ 128 *
        max (r.k₀ + 32 * (2 * 4 - 1) + 2) (32 * 4 * badCls d (32 * 4 * r.μ) r.As mm 4)))
    (d1 * (2 ^ 32) ^ (mm + 1) * (2 ^ 140 * 2 ^ 128 * (2 ^ 128 - 2 ^ 64))) r.b6 &&
  below ((2 ^ r.fb + 1) * (r.As - 1) ^ r.t) (2 ^ r.fb * r.ℓ ^ r.t) r.b7

lemma sets8 : (2 ^ 17).choose 8 * 2 ^ 128 ≤ 2 * (2 ^ 32) ^ 8 := by
  rw [← ch_eq]; decide +kernel

theorem check32_sound {r : Row} (h : check32 r) : r.Holds32 := by
  simp only [check32, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b6⟩, b7⟩ := h
  have c1 : (2 : ℝ) ^ 140 = (2 ^ 140 : ℕ) := by norm_num
  have c2 : (2 : ℝ) ^ 128 - 2 ^ 64 = (2 ^ 128 - 2 ^ 64 : ℕ) := by norm_num
  have c3 : (2 : ℝ) ^ r.fb = (2 ^ r.fb : ℕ) := by norm_num
  refine ⟨⟨by norm_num, a1, a2, by unfold Delta; omega,
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ a9)).trans sets8⟩, ⟨a4, a5, a6⟩, a7, ?_, ?_, ?_⟩
  · rw [c1]
    exact (epsLong_le (by norm_num) (by norm_num) (by norm_num) a5 a8 (by omega)).trans (below_sound b1)
  · rw [c1, c2, eps6_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)]
    exact below_sound b6
  · rw [c3, eps7_eq (by positivity)]
    exact below_sound b7
end

theorem rows32_hold : ∀ r ∈ rowsWide, r.Holds32 := fun r hr =>
  check32_sound (List.all_eq_true.1 (by decide +kernel : rowsWide.all check32) r hr)

variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
theorem modulus_row_knowledge_b32 (r : Row) (hr : r.Holds32) (hF : Fintype.card F = 2) (hB : Fintype.card B = 2 ^ 32)
    (hK : Fintype.card K = 2 ^ 128) (x : First B K W L G V r.s r.dd) (y : Layout F B J r.μ r.k₀)
    (n : Inner F K W J I V' 8) {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B)
    (hℓ : Fintype.card (St × Pt) = r.ℓ) (draw : Ω → Coin7 St Pt r.t) (hd : Near draw (1 + 1 / 2 ^ r.fb)) :
    Knows x y n τ 𝓘 iM pt draw r.As 7 8 (r.errs n.dg fun i => #(n.D i)) := by
  have r1 : finrank F B = 32 := rank_of_card (by rw [hF, hB])
  have r2 : finrank B K = 4 := rank_of_card (by rw [hK, hB, ← pow_mul])
  have r3 : finrank F K = 2 ^ (6 + 1) := rank_of_card (by rw [hF, hK]; norm_num)
  have hθ : (2 ^ 128 - 2 ^ 64 : ℝ) ≤ Fintype.card (Theta F K) := by
    have := theta_card r3
    rw [hF, hK] at this
    rw [sub_le_iff_le_add]
    exact_mod_cast this
  have hp : (0 : ℝ) < r.ep := by exact_mod_cast hr.pos.2.1
  have := modulus_row_knowledge x y n hτ 𝓘 iM pt draw (As := r.As) (mm := r.ρ - 1) (e := 8) (ε' := r.ep / 2 ^ 140)
    (by positivity) (by norm_num) hθ (by positivity) hd (by rw [r1, r2, hB, hK, hℓ]; exact hr.sizes)
  rw [r1, r2, hB, hK, hℓ] at this
  refine knows_mono this hr.e1 ?_ ?_ ?_ ?_ hr.e6 hr.e7 <;> simp only [errs, Row.errs] <;> norm_num
end ClaimLayer.LayerProofs
