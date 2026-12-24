import PartitionRank.Statements
import PartitionRank.Background.Uniform
import Shared.Algebra.MvPolynomial.Differences
import Shared.Probability.Fourier.CharacterSums
import Shared.Probability.Concentration.Jensen

/-! # The Gowers norms -/

namespace PartitionRank

open Finset ComplexConjugate
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem gowersMean_one (f : G → ℂ) : gowersMean 1 f = (‖𝔼 x, f x‖ ^ 2 : ℝ) := by
  have shift (x : G) : 𝔼 y, f (x + y) = 𝔼 y, f y := Fintype.expect_equiv (.addLeft x) _ _ fun _ => rfl
  simp only [gowersMean]
  rw [expect_comm]
  simp only [← expect_mul, shift, ← mul_expect, ← map_expect, Complex.mul_conj, Complex.sq_norm]

/-- The mean that defines the `U^(k+1)` norm is real, and it is at least `|E f|^(2^(k+1))`. -/
theorem exists_gowersMean_eq (k : ℕ) (f : G → ℂ) :
    ∃ δ : ℝ, gowersMean (k + 1) f = δ ∧ ‖𝔼 x, f x‖ ^ 2 ^ (k + 1) ≤ δ := by
  induction k generalizing f with
  | zero => exact ⟨_, gowersMean_one f, le_rfl⟩
  | succ k ih =>
    choose δ eq le using fun y => ih fun x => f (x + y) * conj (f x)
    refine ⟨𝔼 y, δ y, (expect_congr rfl fun y _ => eq y).trans (Complex.ofReal_expect ..).symm, ?_⟩
    calc _ = ‖gowersMean 1 f‖ ^ 2 ^ (k + 1) := by
          rw [gowersMean_one, Complex.norm_of_nonneg (by positivity), ← pow_mul, ← pow_succ']
      _ ≤ (𝔼 y, ‖𝔼 x, f (x + y) * conj (f x)‖) ^ 2 ^ (k + 1) := by gcongr; exact RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 y, δ y := by
          simp only [expect_eq_ex_unif]
          exact (Law.jensen_pow _ (fun _ _ => norm_nonneg _) _).trans (Law.ex_mono _ le)

theorem gowersNorm_pow (k : ℕ) (f : G → ℂ) : gowersNorm k f ^ 2 ^ k = ‖gowersMean k f‖ := by
  rw [gowersNorm, ← Real.rpow_mul_natCast (norm_nonneg _)]
  simp

/-- The Gowers norm is at least the bias. -/
theorem norm_expect_pow_le (k : ℕ) (f : G → ℂ) : ‖𝔼 x, f x‖ ^ 2 ^ k ≤ gowersNorm k f ^ 2 ^ k := by
  rw [gowersNorm_pow]
  obtain _ | k := k
  · simp [gowersMean]
  · obtain ⟨δ, eq, le⟩ := exists_gowersMean_eq k f
    rwa [eq, Complex.norm_of_nonneg (le_trans (by positivity) le)]

/-- The paper's formula: for a phase `χ ∘ P`, multiplicative derivatives are differences of `P`. -/
theorem gowersMean_phase {A : Type} [AddCommGroup A] [Finite A] (χ : AddChar A ℂ) (k : ℕ) (P : G → A) :
    (gowersMean k fun x => χ (P x)) = 𝔼 y : Fin k → G, 𝔼 x, χ (iteratedDifference (List.ofFn y) P x) := by
  induction k generalizing P with
  | zero => simp [gowersMean, iteratedDifference]
  | succ k ih =>
    rw [← Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (k + 1) => G) _ _ fun _ => rfl, ← univ_product_univ,
      expect_product]
    simp only [gowersMean, ← AddChar.map_sub_eq_mul_conj, ih, List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ, iteratedDifference]

theorem gowersMean_conj (k : ℕ) (f : G → ℂ) : (gowersMean k fun x => conj (f x)) = conj (gowersMean k f) := by
  induction k generalizing f with
  | zero => simp only [gowersMean, map_expect]
  | succ k ih => simp only [gowersMean, map_expect, ← ih, map_mul]

/-- The usual definition: a mean over cubes, with the values at the odd vertices conjugated. -/
theorem expect_cube (k : ℕ) (f : G → ℂ) :
    𝔼 y : Fin k → G, 𝔼 x, ∏ ω : Fin k → Fin 2, conj^[∑ i, (ω i : ℕ)] (f (x + ∑ i, (ω i : ℕ) • y i)) =
      conj^[k] (gowersMean k f) := by
  have iterate_mul (j : ℕ) (a b : ℂ) : conj^[j] (a * b) = conj^[j] a * conj^[j] b := iterate_map_mul ..
  have iterate_expect (j : ℕ) (g : G → ℂ) : conj^[j] (𝔼 y, g y) = 𝔼 y, conj^[j] (g y) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih, map_expect]
  induction k generalizing f with
  | zero => simp [gowersMean]
  | succ k ih =>
    rw [← Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (k + 1) => G) _ _ fun _ => rfl, ← univ_product_univ,
      expect_product]
    simp only [gowersMean, iterate_expect, Function.iterate_succ_apply, ← gowersMean_conj, ← ih]
    refine expect_congr rfl fun h _ => expect_congr rfl fun y _ => expect_congr rfl fun x _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Fin 2).prod_comp, Fintype.prod_prod_type, Fin.prod_univ_two,
      ← prod_mul_distrib]
    refine prod_congr rfl fun ω _ => ?_
    simp [Fin.consEquiv_apply, Fin.sum_univ_succ, iterate_mul, add_comm 1, mul_comm, add_assoc, add_comm h]

theorem iteratedDifference_eq_foldr {A : Type} [AddCommGroup A] (ys : List G) (P : G → A) :
    iteratedDifference ys P = ys.foldr fwdDiff P := by
  have commute (h : G) (ys : List G) (P : G → A) : ys.foldr fwdDiff (fwdDiff h P) = fwdDiff h (ys.foldr fwdDiff P) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => exact funext fun x => by simp only [List.foldr_cons, ih, fwdDiff, add_right_comm x]; abel
  induction ys generalizing P with
  | nil => rfl
  | cons y ys ih => exact (ih _).trans (commute y ys P)

theorem gowers_formulas : GowersFormulas := by
  intro k hk G _ _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  have real (f : G → ℂ) : (gowersNorm (k + 1) f ^ 2 ^ (k + 1) : ℝ) = gowersMean (k + 1) f := by
    obtain ⟨δ, eq, le⟩ := exists_gowersMean_eq k f
    rw [gowersNorm_pow, eq, Complex.norm_of_nonneg (le_trans (by positivity) le)]
  refine ⟨fun f => ?_, fun K _ _ χ P => ?_⟩
  · rw [expect_comm, expect_cube, ← real, Function.iterate_fixed (Complex.conj_ofReal _)]
  · simp only [real, gowersMean_phase, iteratedDifference_eq_foldr]
    exact expect_comm ..

end PartitionRank
