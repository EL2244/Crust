import LatticeGap.LatticeAlgorithms.Cells
import LatticeGap.LatticeAlgorithms.WideGaussian
import LatticeGap.Sampling.Gaussian
import LatticeGap.Sampling.Width
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Estimates
/-!
# Sampling a wide Gaussian from the dual lattice (Section 7.3)

This is Klein's sampler in a simple form. After LLL reduction the Gaussian is exponentially wider than a cell in every
Gram–Schmidt direction. So it is enough to choose a cell, with an independent centred Gaussian for each direction, and
to return the point of the coset that lies in it.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter Matrix Real LLL

variable {n : ℕ}

theorem Gram.cast_normSq (G : Gram n) (x : Fin n → ℚ) : (LLL.normSq G.rat x : ℝ) = quad G.real fun i => x i := by
  simp [LLL.normSq, quad, Gram.real, mulVec, dotProduct]

theorem Gram.isGram (G : Gram n) : IsGram G.rat := by
  refine .of_dotProduct_mulVec_pos (Matrix.ext fun i j => Rat.cast_injective (α := ℝ) (congrFun₂ G.posDef.1 i j))
    fun x ne => show 0 < normSq G.rat x from ?_
  rw [← Rat.cast_pos (K := ℝ), G.cast_normSq]
  exact G.posDef.dotProduct_mulVec_pos (x := fun i => (x i : ℝ)) fun zero =>
    ne (funext fun i => Rat.cast_eq_zero.1 (congrFun zero i))

/-- The sampler for a Gaussian of width `s` on the coset `L* + c`. It returns the coordinates of `v - c`. -/
def dualGaussian (G : Gram n) (s : ℝ) (c : Fin n → ℚ) : Law (Fin n → ℤ) :=
  (Law.pi fun j => wideGaussian n (s * √(sqLength (rebase G.rat (reduce G.rat)) j : ℝ))).map
    (cellPoint G.rat (reduce G.rat) c)

/-- After LLL reduction, the standard deviation in each direction is exponentially large. -/
theorem LLL.large_deviation (G : Gram n) {s : ℝ} (hs : 0 < s)
    (long : ∀ y : Fin n → ℤ, y ≠ 0 → 2 ^ n ≤ s ^ 2 * quad G.real (ofInt y)) (j : Fin n) :
    2 ^ (n / 5 : ℝ) / √(2 * π) ≤ s * √(sqLength (rebase G.rat (reduce G.rat)) j : ℝ) / √(2 * π) := by
  obtain ⟨y, ne, le⟩ := G.isGram.le_sqLength_reduce j
  generalize sqLength (rebase G.rat (reduce G.rat)) j = d at *
  have le : (2 / 3) ^ n * quad G.real (ofInt y) ≤ d := by
    have h := (Rat.cast_le (K := ℝ)).2 le
    rw [Rat.cast_mul, G.cast_normSq] at h
    simp only [ofInt_apply] at h
    push_cast at h
    exact h
  have base : (2 : ℝ) ^ (2 / 5 : ℝ) ≤ 2 / 3 * 2 := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) <| by
    rw [← rpow_natCast, ← rpow_mul two_pos.le]
    norm_num
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  rw [← sqrt_sq hs.le, ← sqrt_mul (sq_nonneg s)]
  refine le_sqrt_of_sq_le ?_
  calc ((2 : ℝ) ^ (n / 5 : ℝ)) ^ 2 = (2 ^ (2 / 5 : ℝ)) ^ n := by
        rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul two_pos.le, ← rpow_mul two_pos.le]
        congr 1
        push_cast
        ring
    _ ≤ (2 / 3) ^ n * 2 ^ n := (pow_le_pow_left₀ (by positivity) base n).trans_eq (mul_pow ..)
    _ ≤ (2 / 3) ^ n * (s ^ 2 * quad G.real (ofInt y)) := mul_le_mul_of_nonneg_left (long y ne) (by positivity)
    _ ≤ s ^ 2 * d := (mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left le (sq_nonneg s))

/-- From the width `2 ^ (n / 2) / λ₁` on, no vector is noticeably more likely than it should be. -/
theorem mass_dualGaussian_le : ∀ᶠ n : ℕ in atTop, ∀ (G : Gram n) (s : ℝ), 0 < s →
    (∀ y : Fin n → ℤ, y ≠ 0 → 2 ^ n ≤ s ^ 2 * quad G.real (ofInt y)) → ∀ (c : Fin n → ℚ) (u : Fin n → ℤ),
      (dualGaussian G s c).mass u ≤
        (1 + 2 ^ (-n / 10 : ℝ)) * density (s ^ 2 • G.real) (ofInt u + fun i => (c i : ℝ)) := by
  have large (r : ℝ) (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n ∧ 1 ≤ (2 : ℝ) ^ (n / 5 : ℝ) / r ∧
      (2 : ℝ) ^ (-n / 10 : ℝ) ≤ 1 ∧
      2 * (n * ((n + 2) / (2 ^ (n / 5 : ℝ) / r) + 2 * exp (-n ^ 2 / 2))) ≤ (2 : ℝ) ^ (-n / 10 : ℝ) := by growth
  filter_upwards [large _ sqrt_two_pi_pos] with n ⟨hn, one, below, small⟩ G s hs long c u
  have each (j : Fin n) := mass_wideGaussian_le n one (large_deviation G hs long j)
    ((frame G.rat (reduce G.rat) *ᵥ (ofInt u + c)) j)
  have nonneg : 0 ≤ (n + 2) / ((2 : ℝ) ^ (n / 5 : ℝ) / √(2 * π)) + 2 * exp (-n ^ 2 / 2) := by positivity
  generalize (n + 2) / ((2 : ℝ) ^ (n / 5 : ℝ) / √(2 * π)) + 2 * exp (-n ^ 2 / 2) = ε at each nonneg small
  generalize (2 : ℝ) ^ (-n / 10 : ℝ) = δ at *
  have hε : ε ≤ n * ε := le_mul_of_one_le_left nonneg hn
  have cell : (dualGaussian G s c).mass u ≤
      ∏ j, (wideGaussian n (s * √(sqLength (rebase G.rat (reduce G.rat)) j : ℝ))).mass
        ⌊((frame G.rat (reduce G.rat) *ᵥ (ofInt u + c)) j : ℝ)⌋ := by
    rw [← Law.mass_pi, dualGaussian, Law.mass, Law.pr_map]
    refine Law.pr_mono _ fun r eq => funext fun j => ?_
    rw [Rat.floor_cast, ← eq, floor_cellPoint G.isGram G.isGram.isUnit_det_reduce]
  have product : (1 - n * ε) * (dualGaussian G s c).mass u ≤
      density (s ^ 2 • G.real) (ofInt u + fun i => (c i : ℝ)) := by
    rw [show (ofInt u + fun i => (c i : ℝ)) = fun i => (((ofInt u + c : Fin n → ℚ) i : ℚ) : ℝ) from
      funext fun i => by simp, Gram.real, density_frame G.isGram G.isGram.isUnit_det_reduce hs]
    refine le_trans ?_
      (Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by linarith) (Law.mass_nonneg _ _)) fun j _ => each j)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    exact mul_le_mul (one_sub_mul_le_one_sub_pow (by linarith) n) cell (Law.mass_nonneg _ _)
      (pow_nonneg (by linarith) n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left product (by linarith))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (Law.mass_nonneg _ _) (by linarith [mul_le_mul_of_nonneg_left below (nonneg.trans hε)])

theorem papprox_dualGaussian {α : Type} {e : α → Tree} {n : α → ℕ} {G : ∀ a, Gram (n a)} {s : α → ℝ}
    {c : ∀ a, Fin (n a) → ℚ} (hn : PTime e n) (hG : PTime e G) (hs : PWidth e s)
    (hc : BTime (ext e fun a => Fin (n a)) fun p => c p.1 p.2) :
    PApprox e fun a => (dualGaussian (G a) (s a) (c a)).map fun u i => Binary.mk (u i) := by
  obtain ⟨U, hU, eq⟩ : ∃ U : ∀ a, Fin (n a) → Fin (n a) → Binary ℤ,
      PTime e U ∧ ∀ a, reduce (G a).rat = .of fun i j => (U a i j).val :=
    ⟨_, ptime_reduce (G := fun a => (G a).rat) hn (by polytime) fun a => (G a).isGram, fun _ => rfl⟩
  simp only [dualGaussian, eq]
  have draw : PApprox (ext e fun a => Fin (n a)) fun p => (wideGaussian (n p.1)
      (s p.1 * √(sqLength (rebase (G p.1).rat (.of fun i j => (U p.1 i j).val)) p.2 : ℝ))).map Binary.mk :=
    papprox_truncatedGaussian ((hs.pull _ ptree_ext).mul_sqrt (by polytime)).floor hn.weaken
  refine ((PApprox.pi (Z := fun _ _ => Binary ℤ) (f := fun a j => (wideGaussian (n a)
      (s a * √(sqLength (rebase (G a).rat (.of fun i j => (U a i j).val)) j : ℝ))).map Binary.mk) (.fin hn) draw).map
    (f := fun a r i => Binary.mk (cellPoint (G a).rat (.of fun i j => (U a i j).val) (c a) (fun j => (r j).val) i))
    (by polytime)).congr fun a => ?_
  rw [Law.pi_map]
  rfl

attribute [irreducible] dualGaussian

end LatticeGap
