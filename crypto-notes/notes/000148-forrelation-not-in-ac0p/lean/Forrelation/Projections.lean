import Forrelation.Projections.Scales
import Forrelation.Statements
import Shared.LinearAlgebra.Logb

/-!
# The level-two sum of a Boolean function (Part II)

A polynomial with the values 0 and 1 satisfies `P² = P`, so multiplication by it is a projection. Nothing more is used, and
so the proof works for matrices of polynomials. It has three ideas.

1. **Use only a corner of the matrix** (`GradedPieces`, `Effects`). The generating function of a graded piece has level-two
   sum `O(d³)`, on average over `q` near 1. One of these functions is a score `ψ(q)` for which `ψ(1)` is exactly the mean.
2. **Compare `q` with `q²` by cutting the matrix** (`Cutting`, `Images`, `Scales`). We have `ψ(q) - ψ(q²) = (1 - q) J`, where
   `J` is a signed sum of `O(d log d)` generating functions of graded pieces.
3. **Write one value as an average** (`Frullani`). Hence `ψ(1)` is an average of `ψ` plus `O(1 / d)` times an average of `J`.
-/

namespace Forrelation
open Finset Projections

/-- Theorem 8.2 over an infinite field, for the rank before it is normalized. -/
theorem Projections.LowDegreeProjection.levelL1_le {K ι κ : Type} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : (ι → Bool) → Matrix κ κ K} {d : ℕ} [NeZero d] (hP : LowDegreeProjection P d) :
    Cube.levelL1 (fun x => ((P x).rank : ℝ)) 2 ≤ Fintype.card κ * Ξ d := by
  have at_one (a : ℝ) : ∑ s ∈ univ.powersetCard 2, |ψ P a 1 s| =
      2 ^ Fintype.card ι / 4 * Cube.levelL1 (fun x => ((P x).rank : ℝ)) 2 := by
    rw [Cube.levelL1, mul_sum]
    exact sum_congr rfl fun s mem => by rw [hP.ψ_one a (mem_powersetCard.1 mem).2, abs_mul, abs_of_pos (by positivity)]
  have scales (t : Params) (central : Central d t) :
      ∑ s ∈ univ.powersetCard 2, |ψ P (t 2 - t 1) t.q s| - ∑ s ∈ univ.powersetCard 2, |ψ P (t 2 - 2 * t 1) (t.q ^ 2) s| ≤
        (t.q - 1) * ∑ s ∈ univ.powersetCard 2, |J P d t s| := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun s _ => (abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [hP.ψ_sub_ψ, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 central.one_le_q)]
  have average := value_le_average (ψ := fun a q => ∑ s ∈ univ.powersetCard 2, |ψ P a q s|)
    (fun a => continuous_finsetSum _ fun s _ => (continuous_ψ P a s).abs) at_one hP.levelTwoLE_ψ hP.levelTwoLE_J scales
  -- What remains is arithmetic with the constants.
  have pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have constant : 30720000 * (8 + 5 * steps d : ℝ) ≤ 2 * 10 ^ 8 * (4 + Real.logb 2 d) := by
    rw [steps]
    push_cast
    linarith [Real.natLog_two_le_logb d, (Nat.log 2 d).cast_nonneg (α := ℝ)]
  calc _ ≤ Fintype.card κ * d ^ 3 * (30720000 * (8 + 5 * steps d : ℝ)) :=
        le_of_mul_le_mul_left (average.trans_eq (by rw [radius, Ξ₀]; field_simp; ring)) (by positivity)
    _ ≤ Fintype.card κ * d ^ 3 * (2 * 10 ^ 8 * (4 + Real.logb 2 d)) := by gcongr _ * ?_
    _ = _ := by rw [Ξ]; ring

/-- **Theorem 8.2.** Extending the field changes no rank. -/
theorem level_two_bound_for_projections : LevelTwoBoundForProjections := by
  intro K _ n R d P pos low idempotent
  have : NeZero d := ⟨by omega⟩
  let embed := algebraMap K (AlgebraicClosure K)
  have bound := LowDegreeProjection.levelL1_le (P := fun x => (P x).map embed) (d := d)
    ⟨fun e' e => (low e' e).map embed, fun x => by rw [← Matrix.map_mul, idempotent]⟩
  simp only [Matrix.rank_map, Fintype.card_fin] at bound
  have nonneg : 0 ≤ Ξ d := mul_nonneg (by positivity)
    (add_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 pos)))
  refine le_trans (le_of_eq ?_) (div_le_of_le_mul₀ R.cast_nonneg nonneg (bound.trans_eq (mul_comm _ _)))
  simp only [Cube.levelL1, div_eq_inv_mul, Cube.coeff_const_mul, abs_mul, abs_inv, Nat.abs_cast, mul_sum]

/-- **Theorem 1.4** is the case of a matrix with one entry. -/
theorem level_two_bound : LevelTwoBound := by
  intro K _ n d f pos low
  have rank (x : Fin n → Bool) : ((if f x then 1 else 0 : Matrix (Fin 1) (Fin 1) K).rank : ℝ) = (f x).toNat := by
    cases f x <;> simp
  simpa only [rank, Nat.cast_one, div_one] using level_two_bound_for_projections K n 1 d (fun x => if f x then 1 else 0) pos
    (fun 0 0 => low.congr fun x => by cases f x <;> simp) fun x => by cases f x <;> simp

end Forrelation
