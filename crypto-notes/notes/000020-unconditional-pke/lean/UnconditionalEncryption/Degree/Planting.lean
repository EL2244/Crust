import UnconditionalEncryption.GoodSystems.Solutions
import UnconditionalEncryption.Degree.Slope
import Shared.Probability.Fourier.Binary

/-!
# One planted solution (Section 12.1)

Once the solution `v` of a secret puzzle is known, the string is no longer uniform. Low degrees hardly notice this. Planting
`v` at one random puzzle is, up to the factor `1/μ`, the slope at `ρ = 0` of planting it at every puzzle with probability `ρ`.
To low degrees the latter looks like a bounded polynomial in `ρ` of degree `H`, and such a polynomial cannot be steep.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Cube

/-- Below the degree of 1/16 of the string, `Q` has the Fourier coefficients of the uniform density. -/
def LooksUniform {ι : Type} [Fintype ι] (Q : (ι → F2) → ℝ) : Prop :=
  ∀ ξ, 16 * hammingNorm ξ < Fintype.card ι → coeffAt Q ξ = coeffAt (fun _ => 1) ξ

/-- A probability density with respect to the uniform distribution. -/
structure IsDensity {ι : Type} [Fintype ι] (P : (ι → F2) → ℝ) : Prop where
  nonneg : ∀ b, 0 ≤ P b
  mean : (unif (ι → F2)).ex P = 1

theorem IsDensity.ex_abs_sub_one {ι : Type} [Fintype ι] {P : (ι → F2) → ℝ}
    (density : IsDensity P) : ((unif (ι → F2)).ex fun b => |P b - 1|) ≤ 2 :=
  calc ((unif (ι → F2)).ex fun b => |P b - 1|) ≤ (unif (ι → F2)).ex fun b => P b + 1 :=
        Law.ex_mono _ fun b => abs_le.2 ⟨by linarith [density.nonneg b], by linarith⟩
    _ = 2 := by rw [Law.ex_add, density.mean, Law.ex_const]; norm_num

namespace PuzzleSystem
variable {H L : ℕ} (S : PuzzleSystem H L) (v : Str (L + 1))

/-- The density of a string on which the puzzle `a` has the solution `v`. -/
def plantedAt (a : S.Puzzle) (b : S.Place → F2) : ℝ := if S.solution b a = v then 2 ^ (L + 1) else 0

/-- The paper's `Pᵛ`: the density of a string in which `v` is planted at one random puzzle. -/
def planted (b : S.Place → F2) : ℝ := (unif S.Puzzle).ex fun a => S.plantedAt v a b

/-- The paper's `P_ρ`: the density of a string in which `v` is planted at every puzzle with probability `ρ`. -/
def plantedAtRate (ρ : ℝ) (b : S.Place → F2) : ℝ := ∏ a, (1 + ρ * (S.plantedAt v a b - 1))

/-- The part of these densities that involves exactly the puzzles in `T`. It is the sum of the paper's `φ_λ` with support `T`. -/
def part (T : Finset S.Puzzle) (b : S.Place → F2) : ℝ := ∏ a ∈ T, (S.plantedAt v a b - 1)

theorem plantedAtRate_sub_one (ρ : ℝ) (b : S.Place → F2) :
    S.plantedAtRate v ρ b - 1 = ∑ T ∈ univ.erase ∅, ρ ^ #T * S.part v T b := by
  rw [sum_erase_eq_sub (mem_univ _), plantedAtRate, prod_one_add, powerset_univ]
  simp only [part, prod_mul_distrib, prod_const, card_empty, pow_zero, prod_empty, mul_one]

theorem planted_sub_one (b : S.Place → F2) :
    S.planted v b - 1 = (∑ T ∈ univ.erase ∅, (if #T = 1 then 1 else 0) * S.part v T b) / 2 ^ S.m := by
  have singletons : ∑ T ∈ univ.erase ∅, (if #T = 1 then 1 else 0) * S.part v T b = ∑ a, (S.plantedAt v a b - 1) := by
    rw [sum_erase _ (by simp)]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, univ_filter_card_eq, powersetCard_one, sum_map]
    exact sum_congr rfl fun a _ => prod_singleton _ _
  rw [singletons, sum_eq_card_mul_ex_unif, Law.ex_sub, Law.ex_const]
  simp [planted]

/-- Expanding each indicator in characters writes a part as a sum of characters `ξ(λ)`. -/
theorem part_eq_sum (T : Finset S.Puzzle) (b : S.Place → F2) :
    S.part v T b = ∑ l ∈ Fintype.piFinset fun a => ({x | x ≠ 0 ↔ a ∈ T} : Finset (Str (L + 1))),
      bitSign (∑ a, l a ⬝ᵥ v) * bitSign (S.stringParity l ⬝ᵥ b) := by
  have indicator (a : S.Puzzle) : S.plantedAt v a b = ∑ x : Str (L + 1), bitSign ((v - S.solution b a) ⬝ᵥ x) := by
    rw [sum_bitSign_dotProduct, Fintype.card_fin]
    exact if_congr (by rw [sub_eq_zero, eq_comm]) rfl rfl
  have factor (a : S.Puzzle) : (if a ∈ T then S.plantedAt v a b - 1 else 1) =
      ∑ x : Str (L + 1) with (x ≠ 0 ↔ a ∈ T), bitSign ((v - S.solution b a) ⬝ᵥ x) := by
    split_ifs with mem
    · rw [show ({x | x ≠ 0 ↔ a ∈ T} : Finset (Str (L + 1))) = univ.erase 0 by ext x; simp [mem],
        sum_erase_eq_sub (mem_univ _), indicator, dotProduct_zero, bitSign_zero]
    · rw [show ({x | x ≠ 0 ↔ a ∈ T} : Finset (Str (L + 1))) = {0} by ext x; simp [mem],
        sum_singleton, dotProduct_zero, bitSign_zero]
  rw [part, ← Fintype.prod_ite_mem, prod_congr rfl fun a _ => factor a, prod_univ_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [stringParity_dotProduct, bitSign_sum, bitSign_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun a _ => by rw [dotProduct_comm, dotProduct_sub, bitSign_sub]

/-- So it has no Fourier coefficients but those. -/
theorem coeffAt_part {T : Finset S.Puzzle} {ξ : S.Place → F2}
    (absent : ∀ l : S.Puzzle → Str (L + 1), hammingNorm l = #T → S.stringParity l ≠ ξ) : coeffAt (S.part v T) ξ = 0 := by
  rw [funext (S.part_eq_sum v T), coeffAt_sum]
  refine sum_eq_zero fun l mem => ?_
  have support : hammingNorm l = #T := congrArg card (by ext a; simpa using Fintype.mem_piFinset.1 mem a)
  rw [coeffAt_const_mul, coeffAt]
  simp only [← bitSign_sub, ← sub_dotProduct]
  rw [ex_bitSign_dotProduct, ite_eq_right (sub_ne_zero.2 (absent l support)), mul_zero]

variable {S}

/-- By (Independence), every combination of parts that involve some puzzle has mean 0. -/
theorem Good.ex_sum_part (good : S.Good) (c : Finset S.Puzzle → ℝ) :
    ((unif (S.Place → F2)).ex fun b => ∑ T ∈ univ.erase ∅, c T * S.part v T b) = 0 := by
  rw [Law.ex_sum]
  refine sum_eq_zero fun T mem => ?_
  rw [Law.ex_const_mul, ← coeffAt_zero, S.coeffAt_part v fun l support => good.independence l ?_, mul_zero]
  rw [← hammingNorm_ne_zero_iff, support]
  exact mt card_eq_zero.1 (ne_of_mem_erase mem)

theorem plantedAt_nonneg (a : S.Puzzle) (b : S.Place → F2) : 0 ≤ S.plantedAt v a b := by
  unfold plantedAt
  split_ifs <;> positivity

theorem Good.isDensity_planted (good : S.Good) : IsDensity (S.planted v) := by
  refine ⟨fun b => Law.ex_nonneg _ _ fun a => plantedAt_nonneg v a b, ?_⟩
  have mean := (unif (S.Place → F2)).ex_congr (S.planted_sub_one v)
  rwa [Law.ex_div_const, good.ex_sum_part, zero_div, Law.ex_sub, Law.ex_const, sub_eq_zero] at mean

theorem Good.isDensity_plantedAtRate (good : S.Good) {ρ : ℝ} (nonneg : 0 ≤ ρ) (le_one : ρ ≤ 1) :
    IsDensity (S.plantedAtRate v ρ) := by
  refine ⟨fun b => prod_nonneg fun a _ => by nlinarith [mul_nonneg nonneg (plantedAt_nonneg v a b)], ?_⟩
  have mean := (unif (S.Place → F2)).ex_congr (S.plantedAtRate_sub_one v ρ)
  rwa [good.ex_sum_part, Law.ex_sub, Law.ex_const, sub_eq_zero] at mean

/-- **Lemma 12.3.** The density of a string with one planted solution is within `24 H³ / μ` of a function that looks
uniform to low degrees. -/
theorem Good.planted_looksUniform (good : S.Good) (pos : 0 < H) :
    ∃ Q, LooksUniform Q ∧ ((unif (S.Place → F2)).ex fun b => |S.planted v b - Q b|) ≤ 24 * H ^ 3 / 2 ^ S.m := by
  obtain ⟨s, ω, ρ, points, weights, slope⟩ := exists_slope_formula pos
  let correction (b : S.Place → F2) : ℝ := ∑ j ∈ s, ω j * (S.plantedAtRate v (ρ j) b - 1)
  refine ⟨fun b => S.planted v b - correction b / 2 ^ S.m, fun ξ low => ?uniform, ?close⟩
  case uniform =>
    let c (T : Finset S.Puzzle) : ℝ := ((if #T = 1 then 1 else 0) - ∑ j ∈ s, ω j * ρ j ^ #T) / 2 ^ S.m
    have expansion (b : S.Place → F2) :
        S.planted v b - correction b / 2 ^ S.m = 1 + ∑ T ∈ univ.erase ∅, c T * S.part v T b := by
      have : correction b = ∑ T ∈ univ.erase ∅, (∑ j ∈ s, ω j * ρ j ^ #T) * S.part v T b := by
        simp only [correction, plantedAtRate_sub_one, mul_sum, sum_mul, mul_assoc]
        exact sum_comm
      rw [eq_add_of_sub_eq' (S.planted_sub_one v b), this, add_sub_assoc, ← sub_div, ← sum_sub_distrib, sum_div]
      exact congrArg _ (sum_congr rfl fun T _ => by simp only [c]; ring)
    rw [funext expansion, coeffAt_add, coeffAt_sum, sum_eq_zero fun T mem => ?_, add_zero]
    rw [coeffAt_const_mul]
    rcases le_total #T H with few | many
    · -- The parts that involve few puzzles cancel.
      simp only [c, slope #T (card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase mem))) few, sub_self, zero_div, zero_mul]
    · -- By (Weight), the others have high degree.
      rw [S.coeffAt_part v fun l support same => ?_, mul_zero]
      have heavy := good.weight l (support ▸ many)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← same] at low
      exact absurd heavy (not_le.2 low)
  case close =>
    have small : ((unif (S.Place → F2)).ex fun b => |correction b|) ≤ 24 * H ^ 3 :=
      calc ((unif (S.Place → F2)).ex fun b => |correction b|)
          ≤ (unif (S.Place → F2)).ex fun b => ∑ j ∈ s, |ω j * (S.plantedAtRate v (ρ j) b - 1)| :=
            Law.ex_mono _ fun b => abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ s, |ω j| * 2 := by
            simp only [Law.ex_sum, abs_mul, Law.ex_const_mul]
            exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
              (good.isDensity_plantedAtRate v (points j hj).1 (points j hj).2).ex_abs_sub_one (abs_nonneg _)
        _ ≤ 24 * H ^ 3 := by rw [← sum_mul]; linarith
    simp only [sub_sub_cancel, abs_div, Law.ex_div_const]
    rw [abs_of_pos (by positivity)]
    gcongr

end PuzzleSystem
end UnconditionalEncryption
