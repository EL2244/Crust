import GowersFour.LinearityTest.Correction
import GowersFour.Background.PrimeField
/-!
# The linearity test in the rank metric (Theorem 1.3)

The paper repeats the correction until no defect is left, and sums a geometric series. Here we take the odd map that
minimizes the distance moved plus a large multiple of the defect, which comes to the same thing: one more round would
improve it, unless its defect is zero.
-/

noncomputable section

open BigOperators Finset Matrix

namespace GowersFour

section
variable {F G ι κ : Type} [Field F] [AddCommGroup G] [Fintype G] [Fintype κ]

theorem defect_eq (φ : G → Matrix ι κ F) : defect φ = 𝔼 a, 𝔼 b, ((φ a + φ b - φ (a + b)).rank : ℝ) :=
  (expect_comm _ _ _).trans <| expect_congr rfl fun a _ => (mean_add_left a _).symm.trans <| expect_congr rfl fun b _ => by
    rw [discrepancy, add_sub_cancel_left, sub_sub, rank_sub_comm]

variable [Module F G]

/-- Little is lost by passing to the odd part of a map. -/
theorem exists_odd_part (φ : G → Matrix ι κ F) :
    ∃ ψ : G → Matrix ι κ F, ψ.Odd ∧ defect ψ ≤ 2 * defect φ ∧ rankDist φ ψ ≤ 2 * defect φ := by
  by_cases two : (2 : F) = 0
  · have same {V : Type} [AddCommGroup V] [Module F V] (v : V) : -v = v :=
      neg_eq_iff_add_eq_zero.2 (by rw [← two_smul F, two, zero_smul])
    exact ⟨φ, fun a => by rw [same, same], by linarith [defect_nonneg φ], by simpa [rankDist] using defect_nonneg φ⟩
  have half (M N : Matrix ι κ F) : (((2⁻¹ : F) • (M - N)).rank : ℝ) ≤ M.rank + N.rank := by
    exact_mod_cast (rank_smul_le _ _).trans (rank_sub_le M N)
  let ψ (a : G) := (2⁻¹ : F) • (φ a - φ (-a))
  refine ⟨ψ, fun a => by simp only [ψ, neg_neg, ← smul_neg, neg_sub], ?_, ?_⟩
  · have reflect : 𝔼 a, 𝔼 b, ((discrepancy φ (-a) (-b)).rank : ℝ) = defect φ :=
      Fintype.expect_equiv (.neg G) _ _ fun _ => Fintype.expect_equiv (.neg G) _ _ fun _ => rfl
    calc _ ≤ 𝔼 a, 𝔼 b, ((discrepancy φ a b).rank + (discrepancy φ (-a) (-b)).rank : ℝ) :=
          expect_le_expect fun a _ => expect_le_expect fun b _ => by
            rw [show discrepancy ψ a b = (2⁻¹ : F) • (discrepancy φ a b - discrepancy φ (-a) (-b)) by
              simp only [discrepancy, ψ, neg_sub', smul_sub]; abel]
            exact half _ _
      _ = _ := by simp only [expect_add_distrib, reflect, two_mul]; rfl
  · calc _ ≤ 𝔼 a, 𝔼 b, ((discrepancy φ (b + a) b).rank + (discrepancy φ b (b + a)).rank : ℝ) :=
          expect_le_expect fun a _ => le_expect univ_nonempty fun b _ => by
            have : -discrepancy φ (b + a) b - discrepancy φ b (b + a) = (2 : F) • φ a - (φ a - φ (-a)) := by
              simp only [discrepancy, add_sub_cancel_left, sub_add_cancel_left, two_smul]; abel
            have le := half (-discrepancy φ (b + a) b) (discrepancy φ b (b + a))
            rwa [this, smul_sub, inv_smul_smul₀ two, rank_neg] at le
      _ = 𝔼 b, 𝔼 a, ((discrepancy φ a b).rank + (discrepancy φ b a).rank : ℝ) :=
          (expect_comm _ _ _).trans (expect_congr rfl fun b _ =>
            mean_add_left b fun a => ((discrepancy φ a b).rank + (discrepancy φ b a).rank : ℝ))
      _ = _ := by simp only [expect_add_distrib, two_mul]; rw [expect_comm]; rfl

/-- Repeated correction ends at an additive map. -/
theorem exists_additive [Finite F] [Fintype ι] {φ : G → Matrix ι κ F} (odd : φ.Odd) :
    ∃ L : G → Matrix ι κ F, (∀ a b, L (a + b) = L a + L b) ∧ rankDist φ L ≤ 4500000 * defect φ := by
  obtain ⟨L, oddL, best⟩ := Set.exists_min_image {ψ | Function.Odd ψ} (fun ψ => rankDist φ ψ + 4500000 * defect ψ)
    (Set.toFinite _) ⟨φ, odd⟩
  have perfect : defect L = 0 := by
    obtain ⟨L', oddL', better, near⟩ := exists_correction (φ := L) oddL
    linarith [best L' oddL', rankDist_triangle φ L L', defect_nonneg L]
  refine ⟨L, fun a b => ?_, by simpa [perfect, show rankDist φ φ = 0 by simp [rankDist]] using best φ odd⟩
  rw [defect_eq, expect_eq_zero_iff_of_nonneg fun _ _ => by positivity] at perfect
  have := (expect_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).1 (perfect a (mem_univ a)) b (mem_univ b)
  exact (sub_eq_zero.1 (rank_eq_zero_iff.1 (Nat.cast_eq_zero.1 this))).symm

end

variable {p : ℕ} [Fact p.Prime] {G ι κ : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [Fintype ι] [Fintype κ]

/-- **Theorem 1.3**, for maps on any finite vector space. -/
theorem linearity_test (φ : G → Matrix ι κ (ZMod p)) : ∃ L : G →ₗ[ZMod p] Matrix ι κ (ZMod p),
    𝔼 a, ((φ a - L a).rank : ℝ) ≤ 10 ^ 7 * 𝔼 a, 𝔼 b, ((φ a + φ b - φ (a + b)).rank : ℝ) := by
  obtain ⟨ψ, odd, small, near⟩ := exists_odd_part φ
  obtain ⟨L, add, near'⟩ := exists_additive odd
  refine ⟨linearOfAdd L add, (rankDist_triangle φ ψ L).trans ?_⟩
  linarith [defect_eq φ, defect_nonneg φ]

/-- **Corollary 7.5.** If all the discrepancies are small, then so are all the errors. -/
theorem linearity_test_worst_case (φ : G → Matrix ι κ (ZMod p)) {r : ℕ} (h : ∀ a b, (φ a + φ b - φ (a + b)).rank ≤ r) :
    ∃ L : G →ₗ[ZMod p] Matrix ι κ (ZMod p), ∀ a, (φ a - L a).rank ≤ (2 * 10 ^ 7 + 1) * r := by
  obtain ⟨L, near⟩ := linearity_test φ
  have small : 𝔼 a, 𝔼 b, ((φ a + φ b - φ (a + b)).rank : ℝ) ≤ r :=
    expect_le univ_nonempty fun a _ => expect_le univ_nonempty fun b _ => Nat.cast_le.2 (h a b)
  refine ⟨L, fun a => (Nat.cast_le (α := ℝ)).1 ?_⟩
  have each (b : G) : ((φ a - L a).rank : ℝ) ≤ r + (φ (a + b) - L (a + b)).rank + (φ b - L b).rank := by
    rw [show φ a - L a = φ a + φ b - φ (a + b) + (φ (a + b) - L (a + b)) - (φ b - L b) by rw [map_add]; abel]
    exact_mod_cast (rank_sub_le _ _).trans (add_le_add ((rank_add_le _ _).trans (add_le_add (h a b) le_rfl)) le_rfl)
  have := le_expect univ_nonempty fun b _ => each b
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, mean_add_left a fun b => ((φ b - L b).rank : ℝ)] at this
  push_cast
  linarith

/-- Theorem 1.3 without coordinates. -/
theorem linearity_test_hom {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Finite X] [AddCommGroup Y]
    [Module (ZMod p) Y] [Finite Y] (N : G → X →ₗ[ZMod p] Y) : ∃ Λ : G →ₗ[ZMod p] X →ₗ[ZMod p] Y,
    𝔼 a, rank (N a - Λ a) ≤ 10 ^ 7 * 𝔼 a, 𝔼 b, rank (N a + N b - N (a + b)) := by
  let e := LinearMap.toMatrix (Module.finBasis (ZMod p) X) (Module.finBasis (ZMod p) Y)
  have same (f : X →ₗ[ZMod p] Y) : rank f = (e f).rank := by
    rw [rank_eq_finrank_range_toLin _ (Module.finBasis _ Y) (Module.finBasis _ X), toLin_toMatrix, rank, dim]
  obtain ⟨L, near⟩ := linearity_test fun a => e (N a)
  refine ⟨e.symm.toLinearMap ∘ₗ L, ?_⟩
  simpa only [same, map_sub, map_add, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using near

end GowersFour
