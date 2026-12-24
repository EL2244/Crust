import ThreeQueryLCC.Correctors.Multilinear
import Shared.LinearAlgebra.Frobenius

/-!
# The matrices that come from a smooth corrector (Section 8.2)

The paper's class `𝓜(θ)` consists of sums of the matrices `v ↦ T (Y, …, v, …, Y')`. Only two inequalities about them are
used, and we call a matrix tame if it satisfies these. A tame matrix has a bounded sum of squares, and its powers grow
by at most the factor `θ` at each step.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Matrix
open Finset hiding card
open Fintype (card)

variable {ι A : Type} [Fintype ι] [Fintype A] {q : ℕ} {δ θ θ' y : ℝ} {R R' : Matrix (ι × A) (ι × A) ℝ} {v : ι × A → ℝ}

/-- The rows at any one position give little weight to each column, and enlarge sizes by at most the factor `θ`. -/
structure IsTame (δ θ : ℝ) (R : Matrix (ι × A) (ι × A) ℝ) : Prop where
  column : ∀ i j, ∑ a, |R (i, a) j| ≤ θ / (δ * card ι)
  rows : ∀ {v y}, SizeLE v y → ∀ i, ∑ a, ∑ j, |R (i, a) j| * |v j| ≤ θ * y

theorem SmoothMap.isTame_slot [DecidableEq ι] [DecidableEq A] (T : SmoothMap q δ ι A) (h : Fin q)
    {Y : Fin q → ι × A → ℝ} {y : Fin q → ℝ} (hY : ∀ k, SizeLE (Y k) (y k)) :
    IsTame δ (∏ k ∈ univ.erase h, y k) (T.slot h Y) := by
  have paths (v : ι × A → ℝ) (i) :
      ∑ j, |T.slot h Y i j| * |v j| ≤ ∑ π, T.weight i π * ∏ k, |Function.update Y h v k (π k)| :=
    calc _ ≤ (T.slot h (fun k j => |Y k j|) *ᵥ fun j => |v j|) i := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun π _ => by
            rw [apply_ite abs, abs_mul, abs_prod, abs_of_nonneg (T.nonneg _ _), abs_zero])) (abs_nonneg _)
      _ = _ := (T.slot_mulVec_apply _ _ _ _).trans
          (sum_congr rfl fun π _ => by rw [prod_comp_update (mem_univ h) fun k (Y : ι × A → ℝ) => |Y (π k)|])
  refine ⟨fun i j => ?_, fun hv i => ?_⟩
  · have := (sum_le_sum fun a _ => paths _ (i, a)).trans (T.smooth (sizeLE_update hY (sizeLE_single j) h) h j.1
      (fun v ne => by simp [Prod.ext_iff, ne]) i)
    simpa [prod_update_of_mem, erase_eq, Pi.single_apply, apply_ite (abs : ℝ → ℝ)] using this
  · exact ((sum_le_sum fun a _ => paths _ (i, a)).trans (T.total (sizeLE_update hY hv h) i)).trans_eq
      ((prod_comp_update (mem_univ h) (fun _ y => y) _ _).trans (mul_comm _ _))

theorem SizeLE.l2Norm_le [Nonempty ι] (h : SizeLE v y) : l2Norm v ≤ √(card ι) * y := by
  rw [l2Norm_le_iff (mul_nonneg (Real.sqrt_nonneg _) h.nonneg), ← l2Norm_sq, l2Norm_sq_prod]
  calc _ ≤ ∑ _p : ι, y ^ 2 :=
        sum_le_sum fun p _ => pow_le_pow_left₀ (l2Norm_nonneg _) ((l2Norm_le_sum_norm _).trans (h p)) 2
    _ = _ := by simp [mul_pow]

namespace IsTame

theorem mono [Nonempty ι] (h : IsTame δ θ R) (hδ : 0 < δ) (le : θ ≤ θ') : IsTame δ θ' R :=
  ⟨fun i j => (h.column i j).trans (by gcongr), fun hv i => (h.rows hv i).trans (by have := hv.nonneg; gcongr)⟩

theorem smul (h : IsTame δ θ R) {c : ℝ} (hc : 0 ≤ c) : IsTame δ (c * θ) (c • R) where
  column i j := by
    simpa [abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, mul_div_assoc] using mul_le_mul_of_nonneg_left (h.column i j) hc
  rows hv i := by
    simpa [abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (h.rows hv i) hc

theorem add (h : IsTame δ θ R) (h' : IsTame δ θ' R') : IsTame δ (θ + θ') (R + R') where
  column i j := (sum_le_sum fun _ _ => abs_add_le _ _).trans
    (by simpa only [sum_add_distrib, add_div] using add_le_add (h.column i j) (h'.column i j))
  rows hv i :=
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)).trans
      (by simpa only [add_mul, sum_add_distrib] using add_le_add (h.rows hv i) (h'.rows hv i))

theorem sum {κ : Type} [DecidableEq κ] {s : Finset κ} {θ : κ → ℝ} {R : κ → Matrix (ι × A) (ι × A) ℝ}
    (h : ∀ k, IsTame δ (θ k) (R k)) : IsTame δ (∑ k ∈ s, θ k) (∑ k ∈ s, R k) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert k s new ih => simpa only [sum_insert new] using (h k).add ih

theorem frobeniusNorm_sq_le [Nonempty ι] (h : IsTame δ θ R) (hδ : 0 < δ) (hθ : 0 ≤ θ) :
    R.frobeniusNorm ^ 2 ≤ θ ^ 2 * (card A / δ) := by
  have hn : (0 : ℝ) < card ι := Nat.cast_pos.2 Fintype.card_pos
  have entry (i a j) : ‖R (i, a) j‖ ^ 2 ≤ θ / (δ * card ι) * (|R (i, a) j| * |1|) := by
    rw [abs_one, mul_one, sq]
    exact mul_le_mul_of_nonneg_right (SizeLE.abs_le (Y := fun v => R v j) (h.column · j) (i, a)) (abs_nonneg _)
  rw [frobeniusNorm_sq, Fintype.sum_prod_type]
  calc _ ≤ ∑ _i : ι, θ / (δ * card ι) * (θ * card A) := sum_le_sum fun i _ => by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.rows SizeLE.one i) (by positivity))
        simp only [Finset.mul_sum]
        exact sum_le_sum fun a _ => sum_le_sum fun j _ => entry i a j
    _ = _ := by simp; field_simp

theorem abs_mulVec_le (R : Matrix (ι × A) (ι × A) ℝ) (v : ι × A → ℝ) (i : ι × A) :
    |(R *ᵥ v) i| ≤ ∑ j, |R i j| * |v j| := (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])

/-- The first factor turns a short vector into one of small size, and the others enlarge the size by at most `θ`. -/
theorem opNorm_pow_le [Nonempty ι] [Nonempty A] [DecidableEq ι] [DecidableEq A] (h : IsTame δ θ R) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hθ : 0 ≤ θ) (j : ℕ) : (R ^ j).opNorm ≤ θ ^ j * (card A / δ) := by
  have hn : (0 : ℝ) < card ι := Nat.cast_pos.2 Fintype.card_pos
  have hA : (1 : ℝ) ≤ card A := Nat.one_le_cast.2 Fintype.card_pos
  refine opNorm_le_bound (by positivity) fun v => ?_
  obtain _ | j := j
  · simpa using le_mul_of_one_le_left (l2Norm_nonneg v) ((one_le_div hδ).2 (hδ1.trans hA))
  have size : SizeLE (R ^ (j + 1) *ᵥ v) (θ ^ (j + 1) / (δ * card ι) * ∑ k, |v k|) := by
    induction j with
    | zero =>
      rw [pow_one, pow_one, Finset.mul_sum]
      exact fun i => (sum_le_sum fun a _ => abs_mulVec_le R v _).trans (sum_comm.trans_le (sum_le_sum fun k _ =>
        (Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right (h.column i k) (abs_nonneg _))))
    | succ j ih =>
      rw [pow_succ' R, ← mulVec_mulVec]
      exact fun i => ((sum_le_sum fun a _ => abs_mulVec_le R _ _).trans (h.rows ih i)).trans_eq (by ring)
  have short : ∑ k, |v k| ≤ √(card ι) * card A * l2Norm v := by
    simpa using (sum_norm_mul_norm_le_l2Norm (fun _ => (1 : ℝ)) v).trans
      (mul_le_mul_of_nonneg_right SizeLE.one.l2Norm_le (l2Norm_nonneg v))
  calc _ ≤ √(card ι) * (θ ^ (j + 1) / (δ * card ι) * (√(card ι) * card A * l2Norm v)) :=
        size.l2Norm_le.trans (by gcongr)
    _ = √(card ι) ^ 2 / card ι * (θ ^ (j + 1) * (card A / δ) * l2Norm v) := by field_simp
    _ = _ := by rw [Real.sq_sqrt hn.le, div_self hn.ne', one_mul]

end IsTame

end ThreeQueryLCC.Correctors
