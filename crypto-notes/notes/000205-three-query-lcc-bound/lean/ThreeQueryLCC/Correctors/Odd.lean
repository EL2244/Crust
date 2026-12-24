import ThreeQueryLCC.Correctors.Majorant
import ThreeQueryLCC.Correctors.SmoothBound

/-!
# An odd number of queries (Section 8.3)

Choose a small `Z` on which the corrector makes the same error as on the vector `F` of the codeword, so that
`F - Z = λ (T (F, …, F) - T (Z, …, Z))`. Just as `a³ - b³ = (a² + a b + b²) (a - b)`, the right side is a matrix applied
to `F - Z`. With `q = 2 r + 1` queries the entries of this matrix have degree `2 r`, so they split into two equal
halves.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Matrix
open Real (exp add_one_le_exp)
open Finset hiding card
open Fintype (card)

variable {X ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A] {q r : ℕ} {δ ε B u : ℝ}
  {F Z : ι × A → ℝ}

/-- The arguments `Z, …, Z, F, …, F`, with the first `F` in the place `h`. -/
abbrev between {α : Type} (Z F : α) (h : Fin q) : Fin q → α := hybrid (fun _ => Z) (fun _ => F) h

omit [Fintype ι] [DecidableEq ι] [DecidableEq A] in
theorem abs_between_le (hF : SizeLE F 1) (hZ : SizeLE Z (1 / 2)) (h k : Fin q) (v : ι × A) :
    |between Z F h k v| ≤ 2 := by
  unfold between hybrid
  split_ifs <;> linarith [hF.abs_le v, hZ.abs_le v]

namespace SmoothMap

/-- The difference quotient of `T` between `Z` and `F`. The paper's `R x` is `λ` times this matrix. -/
def secant (T : SmoothMap q δ ι A) (Z F : ι × A → ℝ) : Matrix (ι × A) (ι × A) ℝ := ∑ h, T.slot h (between Z F h)

theorem secant_mulVec (T : SmoothMap q δ ι A) : T.secant Z F *ᵥ (F - Z) = (T.eval fun _ => F) - T.eval fun _ => Z := by
  rw [T.eval_sub_eval, secant, sum_mulVec]

theorem isTame_secant [Nonempty ι] (T : SmoothMap q δ ι A) (hδ : 0 < δ) (hε : ε ≤ 1 / 4) (hF : SizeLE F 1)
    (hZ : SizeLE Z (2 * ε)) : IsTame δ (exp (8 * ε)) ((1 - ε)⁻¹ • T.secant Z F) := by
  have pos : 0 < 1 - ε := by linarith
  have nonneg := hZ.nonneg
  refine ((IsTame.sum fun h => T.isTame_slot h (sizeLE_hybrid (fun _ => hZ) (fun _ => hF) h)).smul
    (inv_pos.2 pos).le).mono hδ (le_trans ?_ (add_one_le_exp _))
  have geometric := prod_sub_prod (q := q) univ (fun _ => 2 * ε) fun _ => 1
  rw [← Finset.mul_sum, prod_const_one] at geometric
  rw [inv_mul_le_iff₀ pos]
  refine le_of_mul_le_mul_left (geometric.ge.trans ((sub_le_self _ (prod_nonneg fun _ _ => nonneg)).trans ?_))
    (by linarith)
  nlinarith [mul_nonneg nonneg (mul_nonneg (sub_nonneg.2 hε) pos.le), mul_nonneg nonneg (sub_nonneg.2 hε)]

/-- Two halves of `r` variables have overlap at most about `u ^ (2 r) = n`, and by smoothness they have a variable in
common with probability only about `1 / n`. -/
theorem Scales.isQuadratic_slot {T : SmoothMap (2 * r + 1) δ ι A} (S : T.Scales B u) (h : Fin (2 * r + 1))
    {Y : X → Fin (2 * r + 1) → ι × A → ℝ} (hY : ∀ x k v, |Y x k v| ≤ 2) :
    IsQuadraticUpTo B 6 (cost B u (card ι)) fun x => T.slot h (Y x) := by
  have hB := S.two_le
  have hn := S.length_pos
  obtain ⟨e, e', split⟩ := exists_halves ι A (S := univ.erase h) (r := r) (by simp; omega)
  have degrees (e : Fin r → Fin (2 * r + 1)) (i ξ) : ∑ π, T.weight i π * (B * (u ^ 2) ^ common ξ (half e π)) ≤ B ^ 4 :=
    calc _ ≤ ∑ π, T.weight i π * (B * (1 + card ι * common ξ (half e π))) := by
          gcongr with π
          exacts [T.nonneg i π, pow_le_one_add (one_le_pow₀ S.one_le) (common_le _ _) (pow_mul u 2 r ▸ S.root.le)]
      _ = B * (∑ π, T.weight i π + card ι * ∑ π, T.weight i π * common ξ (half e π)) := by
          simp only [Finset.mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ B * (B + card ι * (B ^ 2 / card ι)) := by grw [S.row, S.sum_common (by omega)]
      _ ≤ _ := by
          rw [mul_div_cancel₀ _ hn.ne']
          nlinarith [mul_nonneg (sq_nonneg B) (show 0 ≤ B ^ 2 - B - 1 by nlinarith)]
  simp only [slot, split]
  refine ((S.readable (by omega) hY).isQuadratic (half e) (half e') T.nonneg (by positivity) (S.columns h) (degrees e)
    (degrees e')).mono ?_ (le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by norm_num)) S.cost_nonneg

end SmoothMap

/-- **Theorem 8.3** for an odd number of queries. -/
theorem smoothBound_odd (hr : 1 ≤ r) : SmoothBound (2 * r + 1) (1 / 4) := by
  refine .of_fixedVectors (by omega) le_rfl 17 fun {ι A _ _ _ _ _ δ ε B u T C} hδ hε hε4 S corrects => ?_
  -- This is condition (3.2), which is why the success probability must be `3 / 4`.
  have small : ∏ _k : Fin (2 * r + 1), 2 * ε ≤ ε - 2 * ε ^ 2 :=
    calc _ ≤ (2 * ε) ^ 3 := by
          rw [prod_const]
          exact pow_le_pow_of_le_one (by positivity) (by linarith) (by simp; omega)
      _ ≤ _ := by nlinarith [mul_nonneg hε (mul_nonneg (sub_nonneg.2 hε4) (show 0 ≤ 1 + 2 * ε by positivity))]
  choose Z size fixed using fun x : C =>
    (Majorizes.eval T fun _ => .id).exists_same_error (corrects x x.2) hε (by linarith) small
  have half (x) : SizeLE (Z x) (1 / 2) := (size x).mono (by linarith)
  refine ⟨fun x => (1 - ε)⁻¹ • T.secant (Z x) (indicator x.1), Z, ?_, fun x =>
    ⟨T.isTame_secant hδ hε4 (sizeLE_indicator _) (size x), half x, by rw [smul_mulVec, T.secant_mulVec, fixed]⟩⟩
  exact S.isQuadratic (a := 8) (S.isQuadratic_smul hε4 (S.isQuadratic_sum fun h _ =>
    S.isQuadratic_slot h fun x => abs_between_le (sizeLE_indicator _) (half x) h))

end ThreeQueryLCC.Correctors
