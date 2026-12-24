import PartitionRank.Halving
import PartitionRank.Finish.Extension

/-! # From halving to the theorem, for multilinear maps (Section 7) -/

namespace PartitionRank.Map

open Fintype

variable {K : Type} [Field K] [Fintype K] {d : ℕ} [NeZero d]
  {V : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Finite (V i)]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]

variable (K V W) in
/-- There are finitely many maps between given spaces, so one of them has the worst ratio `C` of the two ranks. -/
theorem exists_worst :
    ∃ G : MultilinearMap K V W, ∀ H : MultilinearMap K V W, prank H ≤ prank G / arank G * arank H := by
  have : Finite (MultilinearMap K V W) := Module.finite_of_finite K
  obtain ⟨G, worst⟩ := Finite.exists_max fun G : MultilinearMap K V W => prank G / arank G
  refine ⟨G, fun H => ?_⟩
  obtain rfl | ne := eq_or_ne H 0
  · rw [prank_zero, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (arank_nonneg G)) (arank_nonneg _)
  · exact (div_le_iff₀ (arank_pos ne)).1 (worst H)

/-- **Proposition 7.1.** Repeated halving gives a geometric series. The quickest way to sum it is to apply one round to
a worst map. -/
theorem prank_le_of_large (large : 4 ^ (d + 1) ^ 2 ≤ card K) (F : MultilinearMap K V W) :
    (prank F : ℝ) ≤ d * 2 ^ (d + 2) * arank F := by
  obtain ⟨G, worst⟩ := exists_worst K V W
  set C := prank G / arank G
  have C_nonneg : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (arank_nonneg G)
  have tight : C * arank G ≤ prank G := mul_le_of_le_div₀ (Nat.cast_nonneg _) (arank_nonneg G) le_rfl
  have round (D : Splitting G) : (prank G : ℝ) ≤ prank D.main + C * arank D.rem := by
    have subadditive := prank_add_le D.main D.rem
    rw [← D.eq_add, ← Nat.cast_le (α := ℝ), Nat.cast_add] at subadditive
    linarith [worst D.rem]
  obtain ⟨μ, main, rem⟩ := halving large G
  have series : (prank G : ℝ) ≤ d * 2 ^ (d + 1) * arank G + C * (arank G / 2) := by
    refine (μ.const_le_ex round).trans ?_
    rw [Law.ex_add, Law.ex_const_mul]
    gcongr
  have C_le : C ≤ d * 2 ^ (d + 2) :=
    div_le_of_le_mul₀ (arank_nonneg G) (by positivity) (by linear_combination 2 * series + tight)
  exact (worst F).trans (mul_le_mul_of_nonneg_right C_le (arank_nonneg F))

/-- **Theorem 1.1 for maps.** The extension of degree `2k²` is large enough, whatever the field and the rank. -/
theorem prank_le_mul_arank (F : MultilinearMap K V W) : (prank F : ℝ) ≤ (2 * (d + 1)) ^ (2 * (d + 1)) * arank F := by
  obtain ⟨n, G, padded, recovered⟩ := exists_tensor F
  let c := 2 * (d + 1) ^ 2
  obtain ⟨L, _, _, _, degree⟩ := exists_extension K c
  have large : 4 ^ (d + 1) ^ 2 ≤ card L := large_of_finrank_eq degree
  have constant : (c ^ (d - 1) * c * (d * 2 ^ (d + 2)) : ℝ) ≤ (2 * (d + 1)) ^ (2 * (d + 1)) :=
    calc _ = (2 * c : ℝ) ^ d * (4 * d) := by rw [pow_sub_one_mul (NeZero.ne d), mul_pow]; ring
      _ ≤ (2 * c : ℝ) ^ d * (2 * c) := mul_le_mul_of_nonneg_left (mod_cast by grind) (by positivity)
      _ = _ := by rw [← pow_succ, pow_mul]; congr 1; push_cast [c]; ring
  have up := G.arank_baseChange_le L
  have down := G.prank_le_baseChange L
  rw [degree] at up down
  calc (prank F : ℝ) ≤ c * prank (G.baseChange L) := mod_cast recovered.prank_le.trans down
    _ ≤ c * (d * 2 ^ (d + 2) * arank (G.baseChange L)) := by grw [prank_le_of_large large (G.baseChange L)]
    _ ≤ c * (d * 2 ^ (d + 2) * (c ^ (d - 1) * arank F)) := by grw [up, padded.arank_le]
    _ = c ^ (d - 1) * c * (d * 2 ^ (d + 2)) * arank F := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right constant (arank_nonneg F)

end PartitionRank.Map
