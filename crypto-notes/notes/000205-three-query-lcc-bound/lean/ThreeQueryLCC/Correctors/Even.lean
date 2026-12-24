import ThreeQueryLCC.Correctors.Odd
import ThreeQueryLCC.Correctors.TwoTrees

/-!
# An even number of queries (Section 13)

Now choose `Z` so that `f = F - Z` is `λ` times the part of `T (F, …, F)` that has degree at least two in `f`. Every
term of the matrix that fixes `f` then contains a coordinate of `f`. Replacing that coordinate by its own correction
gives the terms even degree.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Matrix
open Real (exp add_one_le_exp exp_nat_mul)
open Finset hiding card
open Fintype (card)
open Function (update)

variable {X ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A] {q r : ℕ} {δ ε B u : ℝ}
  {F Z : ι × A → ℝ}

/-- Expand a product around `a`, and group the terms of degree at least two by their first two factors `b - a`. -/
theorem prod_sub_tangent (a b : Fin q → ℝ) :
    ∏ k, b k - (∏ k, a k + ∑ g, (b g - a g) * ∏ k ∈ univ.erase g, a k) =
      ∑ g, ∑ h with g < h, (b g - a g) * ((b h - a h) * ∏ k ∈ (univ.erase g).erase h, hybrid a b h k) := by
  rw [← sub_sub, prod_sub_prod, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sub, prod_sub_prod, ← Finset.mul_sum, ← sum_subset (s₁ := univ.filter (g < ·))]
  · refine congrArg _ (sum_congr rfl fun h hh => ?_)
    have lt := (mem_filter.1 hh).2
    rw [hybrid, ite_eq_right lt.not_gt]
    exact congrArg _ (prod_congr rfl fun k _ => by grind [hybrid])
  · exact fun h hh => mem_erase.2 ⟨(mem_filter.1 hh).2.ne', mem_univ _⟩
  · intro h ne le
    rw [hybrid, ite_eq_left (lt_of_le_of_ne (by simpa using le) (ne_of_mem_erase ne)), sub_self, zero_mul]

namespace SmoothMap

variable (T : SmoothMap q δ ι A)

/-- The paper's `Γ Z`: the part of `T (F, …, F)` that has degree at most one in `F - Z`. -/
def tangent (Z F : ι × A → ℝ) : ι × A → ℝ := (T.eval fun _ => Z) + ∑ g, T.eval (update (fun _ => Z) g (F - Z))

/-- The other part, as a matrix applied to `F - Z`. The paper's `R x` is `λ` times this matrix. -/
def remainder (Z F : ι × A → ℝ) : Matrix (ι × A) (ι × A) ℝ := ∑ g, ∑ h with g < h, T.slot₂ g h (between Z F h) (F - Z)

theorem remainder_eq :
    T.remainder Z F = ∑ g, ∑ h with g < h, T.slot g (update (between Z F h) h (F - Z)) :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ hh => T.slot₂_eq (mem_filter.1 hh).2.ne' _ _

theorem remainder_mulVec : T.remainder Z F *ᵥ (F - Z) = (T.eval fun _ => F) - T.tangent Z F := by
  funext i
  calc _ = ∑ g, ∑ π, ∑ h with g < h, T.weight i π * ((F (π g) - Z (π g)) * ((F (π h) - Z (π h)) *
          ∏ k ∈ (univ.erase g).erase h, hybrid (fun k => Z (π k)) (fun k => F (π k)) h k)) := by
        simp only [remainder_eq, sum_mulVec, Finset.sum_apply, slot_mulVec_apply]
        refine sum_congr rfl fun g _ => sum_comm.trans (sum_congr rfl fun π _ => sum_congr rfl fun h hh => ?_)
        rw [prod_comp_update (h := h) (by grind) fun k (Y : ι × A → ℝ) => Y (π k)]
        simp only [hybrid_apply, Pi.sub_apply]
    _ = _ := by
        rw [sum_comm]
        simp only [← Finset.mul_sum _ _ (T.weight i _), ← prod_sub_tangent, tangent, ← slot_mulVec]
        simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, slot_mulVec_apply, eval, mul_sub (T.weight i _),
          mul_add, sum_sub_distrib, sum_add_distrib, Finset.mul_sum]
        rw [sum_comm]

theorem majorizes_tangent (hF : SizeLE F 1) :
    Majorizes (fun a => a ^ q + q * ((1 + a) * a ^ (q - 1))) fun Z => T.tangent Z F := by
  have arguments (g k : Fin q) :
      Majorizes (fun a => update (fun _ => a) g (1 + a) k) fun Z => update (fun _ => Z) g (F - Z) k := by
    by_cases e : k = g
    · simpa [e] using (Majorizes.const hF).sub .id
    · simpa [e] using Majorizes.id
  simpa [prod_comp_update (mem_univ _) fun _ y => y, tangent] using
    (Majorizes.eval T fun _ => .id).add (.sum (fun g => .eval T (arguments g)) univ)

theorem isTame_remainder [Nonempty ι] (hδ : 0 < δ) (hε : ε ≤ 1 / 8) (hF : SizeLE F 1) (hZ : SizeLE Z (2 * ε)) :
    IsTame δ (exp (8 * ε)) ((1 - ε)⁻¹ • T.remainder Z F) := by
  have pos : 0 < 1 - ε := by linarith
  have nonneg : 0 ≤ ε := by linarith [hZ.nonneg]
  rw [remainder_eq]
  refine ((IsTame.sum fun g => .sum fun h => T.isTame_slot g
    (sizeLE_update (sizeLE_hybrid (fun _ => hZ) (fun _ => hF) h) (hF.sub hZ) h)).smul (inv_pos.2 pos).le).mono hδ ?_
  rw [sum_congr rfl fun g _ => sum_congr rfl fun h hh =>
    prod_comp_update (s := univ.erase g) (by grind) (fun _ y => y) _ _]
  have geometric := (prod_sub_tangent (q := q) (fun _ => 2 * ε) fun _ => 1).ge.trans (sub_le_self _
    (by have : 0 ≤ 1 - 2 * ε := by linarith
        simp only [prod_const]
        exact add_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)))
  simp only [← Finset.mul_sum, prod_const_one] at geometric ⊢
  have exponential : (ε + 1) ^ 8 ≤ exp (8 * ε) :=
    (pow_le_pow_left₀ (by positivity) (add_one_le_exp ε) 8).trans_eq (by rw [← exp_nat_mul]; norm_num)
  have numeric : 1 + 2 * ε ≤ (1 - 2 * ε) ^ 2 * ((1 - ε) * exp (8 * ε)) := by
    grw [← exponential, ← show 1 + 8 * ε + 28 * ε ^ 2 + 56 * ε ^ 3 ≤ (ε + 1) ^ 8 by
      linarith [show 0 ≤ ε ^ 4 * (70 + 56 * ε + 28 * ε ^ 2 + 8 * ε ^ 3 + ε ^ 4) by positivity]]
    have term (j k : ℕ) := mul_nonneg (pow_nonneg nonneg j) (pow_nonneg (sub_nonneg.2 hε) k)
    linarith [term 1 1, term 2 1, term 3 1, term 3 2, term 5 1]
  rw [inv_mul_le_iff₀ pos]
  refine le_of_mul_le_mul_left (le_trans ?_ numeric) (pow_pos (by linarith) 2)
  linarith [mul_le_mul_of_nonneg_left geometric (show 0 ≤ 1 + 2 * ε by positivity)]

end SmoothMap

/-- The majorant of the tangent is small enough if `ε ≤ 1 / 8`. -/
theorem tangent_small (hq : 4 ≤ q) (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) :
    (2 * ε) ^ q + q * ((1 + 2 * ε) * (2 * ε) ^ (q - 1)) ≤ ε - 2 * ε ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have linear : (j + 1 : ℝ) ≤ 4 ^ j := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 4)
  calc _ = (2 * ε + (j + 4) * (1 + 2 * ε)) * (2 * ε) ^ j * (2 * ε) ^ 3 := by
        rw [show j + 4 - 1 = j + 3 from rfl]; push_cast; ring
    _ ≤ 6 * 4 ^ j * (1 / 4) ^ j * (2 * ε) ^ 3 := by gcongr <;> nlinarith [j.cast_nonneg (α := ℝ)]
    _ = 6 * (2 * ε) ^ 3 := by rw [mul_assoc 6, ← mul_pow]; norm_num
    _ ≤ _ := by linarith [mul_nonneg hε (mul_nonneg (sub_nonneg.2 hε8) (show 0 ≤ 1 + 6 * ε by positivity))]

/-- **Theorem 8.3** for an even number of queries. -/
theorem smoothBound_even (hr : 1 ≤ r) : SmoothBound (2 * r + 2) (1 / 8) := by
  refine .of_fixedVectors (by omega) (by norm_num) 47 fun {ι A _ _ _ _ _ δ ε B u T C} hδ hε hε8 S corrects => ?_
  have hε4 : ε ≤ 1 / 4 := by linarith
  have hF (x : C) := sizeLE_indicator x.1
  choose Z size solves using fun x : C =>
    (T.majorizes_tangent (hF x)).exists_same_error (corrects x x.2) hε (by linarith) (tangent_small (by omega) hε hε8)
  have half (x) : SizeLE (Z x) (1 / 2) := (size x).mono (by linarith)
  let f (x : C) := indicator x.1 - Z x
  have fixed (x) : ((1 - ε)⁻¹ • T.remainder (Z x) (indicator x.1)) *ᵥ f x = f x := by
    rw [smul_mulVec, T.remainder_mulVec, solves]
  refine ⟨_, Z, ?_, fun x => ⟨T.isTame_remainder hδ hε8 (hF x) (size x), half x, fixed x⟩⟩
  refine S.isQuadratic (a := 23)
    (S.isQuadratic_smul hε4 (S.isQuadratic_sum fun g _ => S.isQuadratic_sum fun h hh => ?_))
  -- Replace `f` by its own correction.
  have correction (x) (L : (ι × A → ℝ) →ₗ[ℝ] Matrix (ι × A) (ι × A) ℝ) : L (indicator x.1 - Z x) = (1 - ε)⁻¹ •
      ∑ g, ∑ h with g < h, L (T.eval (update (update (between (Z x) (indicator x.1) h) h (f x)) g (f x))) := by
    refine (congrArg L (fixed x)).symm.trans ?_
    simp only [smul_mulVec, T.remainder_eq, sum_mulVec, T.slot_mulVec, _root_.map_smul, map_sum, f]
  have bounded (x) {Y : Fin (2 * r + 2) → ι × A → ℝ} (hY : ∀ k v, |Y k v| ≤ 2) (g k v) :
      |update Y g (f x) k v| ≤ 2 := by
    obtain rfl | ne := eq_or_ne k g
    · exact (Function.update_self k (f x) Y).symm ▸ (((hF x).sub (half x)).abs_le v).trans (by norm_num)
    · simpa [ne] using hY k v
  have hY (h : Fin (2 * r + 2)) (x) := abs_between_le (hF x) (half x) h
  simp only [correction]
  exact S.isQuadratic_smul hε4 (S.isQuadratic_sum fun g' _ => S.isQuadratic_sum fun h' _ =>
    S.isQuadratic_slot₂ (mem_filter.1 hh).2.ne' (hY h) fun x => bounded x (bounded x (hY h' x) h') g')

end ThreeQueryLCC.Correctors
