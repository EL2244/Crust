import AlekhnovichSize.Definitions
import AlekhnovichSize.Background.Circuits
import AlekhnovichSize.Background.Sparse
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.Subspaces

/-!
# Parity checks for the dual code

A public key `z B + ξ` is a noisy word of the code that the rows of `B` generate, while a decoder expects parity checks and a
syndrome. Both directions of Theorem 4.3 pass from one to the other.

The paper takes a uniform basis of the kernel. Here a circuit takes `k` independent uniform words of the kernel, which are a basis
with probability at least `1/4`. When both matrices have full rank, it makes no difference which of them was drawn first.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Cryptography.Noise Matrix

variable {k : ℕ}

/-- The rows of `B` are linearly independent. -/
abbrev FullRank (B : Words k k) : Prop := LinearIndependent F2 B.row

theorem fullRank_iff {B : Words k k} : FullRank B ↔ ∀ z, z ᵥ* B = 0 → z = 0 :=
  vecMul_injective_iff.symm.trans (injective_iff_map_eq_zero B.vecMulLinear)

/-- The rows of `K`, projected to the kernel of `B`. If `K` is uniform, these are `k` independent uniform words of the kernel. -/
def dual (B K : Words k k) : Words k k := K * (1 + generalizedInverse B * B)ᵀ

theorem hasCirc_dual (K : Words k k) : HasCirc (fun B => dual B K) (30 * (2 * k) ^ 5) := by
  show HasCirc _ (30 * ((2 * k) ^ 5 + 0))
  unfold dual
  circuit

theorem dual_apply (B K : Words k k) (i : Fin k) : dual B K i = K i + generalizedInverse B *ᵥ B *ᵥ K i := by
  show K i ᵥ* (1 + generalizedInverse B * B)ᵀ = _
  rw [vecMul_transpose, add_mulVec, one_mulVec, mulVec_mulVec]

theorem mulVec_dual (B K : Words k k) (i : Fin k) : B *ᵥ dual B K i = 0 := by
  rw [dual_apply, mulVec_add, mulVec_mulVec, mulVec_mulVec, mul_generalizedInverse_mul, F2.module_add_self]

/-- The rows of `dual B K` are parity checks for the code that the rows of `B` generate. -/
theorem dual_mulVec_vecMul (B K : Words k k) (z : Str k) : dual B K *ᵥ (z ᵥ* B) = 0 := funext fun i => by
  show dual B K i ⬝ᵥ z ᵥ* B = 0
  rw [dotProduct_comm, ← dotProduct_mulVec, mulVec_dual, dotProduct_zero]

theorem pr_not_fullRank_le (k : ℕ) : (unif (Words k k)).pr (¬FullRank ·) ≤ 1 / 2 ^ k := by
  have := pr_dependent_rows (F := F2) (ι := Fin k) (κ := Fin (2 * k))
  simp only [mulVec_transpose, ← fullRank_iff, ZMod.card, Fintype.card_fin, Nat.cast_ofNat] at this
  exact this.trans_eq (by rw [two_mul, pow_add]; field_simp)

/-- The kernel of a matrix of full rank has a basis of `k` words. -/
theorem FullRank.exists_basis {B : Words k k} (full : FullRank B) :
    ∃ N : Words k k, FullRank N ∧ ∀ v, B *ᵥ v = 0 ↔ ∃ z, z ᵥ* N = v := by
  have onto : LinearMap.range B.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 fun b => (exists_mulVec_eq_iff B b).2 fun y hy => by simp [fullRank_iff.1 full y hy]
  have dim : Module.finrank F2 (LinearMap.ker B.mulVecLin) = k := by
    have := B.mulVecLin.finrank_range_add_finrank_ker
    rw [onto] at this
    simp at this
    omega
  let b := Module.finBasisOfFinrankEq F2 _ dim
  have word (z : Str k) : z ᵥ* of (fun i => (b i).val) = (b.equivFun.symm z).val := by
    ext c
    simp [vecMul, dotProduct, Finset.sum_apply]
  refine ⟨of fun i => (b i).val, fullRank_iff.2 fun z hz => ?_, fun v => ⟨fun hv => ⟨b.equivFun ⟨v, hv⟩, ?_⟩, ?_⟩⟩
  · exact b.equivFun.symm.injective (Subtype.ext (by rw [← word, hz, map_zero]; rfl))
  · rw [word, LinearEquiv.symm_apply_apply]
  · rintro ⟨z, rfl⟩
    exact word z ▸ (b.equivFun.symm z).2

section Basis
variable {B N : Words k k} (basis : ∀ v, B *ᵥ v = 0 ↔ ∃ z, z ᵥ* N = v)
include basis

private theorem exists_mul_basis_iff (H : Words k k) : (∃ S : Matrix (Fin k) (Fin k) F2, S * N = H) ↔ ∀ i, B *ᵥ H i = 0 := by
  simp only [basis, Classical.skolem]
  exact exists_congr fun S => funext_iff

private theorem law_dual : law (dual B) = law fun S : Matrix (Fin k) (Fin k) F2 => S * N := by
  refine law_eq_of_range_eq (.mk' (dual B) fun _ _ => Matrix.add_mul ..)
    (.mk' (fun S : Matrix (Fin k) (Fin k) F2 => S * N) fun _ _ => Matrix.add_mul ..) (AddSubgroup.ext fun H => ?_)
  refine Iff.trans ⟨?_, fun h => ⟨H, funext fun i => (dual_apply B H i).trans ?_⟩⟩ (exists_mul_basis_iff basis H).symm
  · rintro ⟨K, rfl⟩
    exact mulVec_dual B K
  · rw [h, mulVec_zero, add_zero]

end Basis

theorem quarter_le_pr_fullRank_dual {B : Words k k} (full : FullRank B) :
    1 / 4 ≤ (unif (Words k k)).pr fun K => FullRank (dual B K) := by
  obtain ⟨N, hN, basis⟩ := full.exists_basis
  rw [← pr_law (dual B) FullRank, law_dual basis, pr_law]
  refine quarter_lt_pr_isUnit.le.trans (Law.pr_mono _ fun S unit => vecMul_injective_iff.1 ?_)
  simpa [Function.comp_def] using (vecMul_injective_iff.2 hN).comp (vecMul_injective_of_isUnit unit)

/-- If the sampled words are independent, then they span the kernel. -/
theorem exists_vecMul_dual {B K : Words k k} (full : FullRank B) (full' : FullRank (dual B K)) {v : Str (2 * k)}
    (hv : B *ᵥ v = 0) : ∃ z, z ᵥ* dual B K = v := by
  obtain ⟨N, -, basis⟩ := full.exists_basis
  obtain ⟨S, hS⟩ := (exists_mul_basis_iff basis _).2 (mulVec_dual B K)
  obtain ⟨w, rfl⟩ := (basis v).1 hv
  simp only [← hS, ← vecMul_vecMul] at full' ⊢
  have : Function.Injective (· ᵥ* S) := fun x y (h : x ᵥ* S = y ᵥ* S) =>
    vecMul_injective_iff.2 full' (by simp only [← vecMul_vecMul, h])
  obtain ⟨z, rfl⟩ := Finite.injective_iff_surjective.1 this w
  exact ⟨z, rfl⟩

/-- The probability of `H` given `B` is symmetric in the two matrices. -/
private theorem mass_dual {B : Words k k} (full : FullRank B) (H : Words k k) :
    (law (dual B)).mass H = if ∀ i j, B j ⬝ᵥ H i = 0 then 1 / (Fintype.card (Matrix (Fin k) (Fin k) F2) : ℝ) else 0 := by
  obtain ⟨N, hN, basis⟩ := full.exists_basis
  have range := (exists_mul_basis_iff basis H).trans (forall_congr' fun _ => funext_iff)
  rw [law_dual basis]
  split_ifs with h
  · obtain ⟨S, rfl⟩ := range.2 h
    exact (Law.mass_map_of_injective _ (f := fun S : Matrix (Fin k) (Fin k) F2 => S * N)
      (fun _ _ h => funext fun i => vecMul_injective_iff.2 hN (congrFun h i)) S).trans (mass_unif S)
  · exact Law.mass_eq_zero fun mem => h (range.1 (mem_support_law.1 mem))

/-- Among pairs of full rank, it makes no difference which matrix is drawn first. -/
theorem ex_dual_symm (φ : Words k k → Words k k → ℝ) (full : ∀ B H, ¬(FullRank B ∧ FullRank H) → φ B H = 0) :
    ((unif _).ex fun B => (unif _).ex fun K => φ B (dual B K)) = (unif _).ex fun H => (unif _).ex fun K => φ (dual H K) H := by
  have sum (B : Words k k) (ψ : Words k k → ℝ) : ((unif _).ex fun K => ψ (dual B K)) = ∑ H, (law (dual B)).mass H * ψ H :=
    (law (dual B)).ex_eq_sum_mass ψ
  rw [Law.ex_congr _ fun B => sum B (φ B), Law.ex_congr _ fun H => sum H (φ · H), ex_unif, ex_unif, Finset.sum_comm]
  refine congrArg (· / _) (Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun B _ => ?_)
  by_cases h : FullRank B ∧ FullRank H
  · rw [mass_dual h.1, mass_dual h.2]
    exact congrArg (· * _) (if_congr (by rw [forall_comm]; simp only [dotProduct_comm]) rfl rfl)
  · simp [full B H h]

open Classical

/-- When both matrices have full rank, the dual of a uniform matrix is no more likely to be bad than a uniform matrix is. -/
theorem pr_dual_le (bad : Words k k → Prop) :
    ((unif (Words k k)).ex fun B => (unif (Words k k)).pr fun K => FullRank B ∧ FullRank (dual B K) ∧ bad (dual B K)) ≤
      (unif (Words k k)).pr bad := by
  simp only [Law.pr_eq]
  rw [ex_dual_symm (fun B H => if FullRank B ∧ FullRank H ∧ bad H then 1 else 0) fun B H h => ite_eq_right (by tauto)]
  exact Law.ex_mono _ fun H => Law.ex_le_const _ fun K => by split_ifs <;> simp_all

/-- Conversely, the duals of full rank account for a quarter of the uniform distribution. -/
theorem ex_le_ex_dual {g : Words k k → ℝ} (nonneg : ∀ B, 0 ≤ g B) (le_one : ∀ B, g B ≤ 1) :
    (unif _).ex g ≤
      4 * ((unif _).ex fun H => (unif _).ex fun K => if FullRank (dual H K) ∧ FullRank H then g (dual H K) else 0) +
        1 / 2 ^ k := by
  rw [← ex_dual_symm (fun B H => if FullRank B ∧ FullRank H then g B else 0) fun B H h => ite_eq_right h]
  refine le_trans ?_ (add_le_add le_rfl (pr_not_fullRank_le k))
  rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun B => ?_
  by_cases full : FullRank B
  · simp only [full, true_and, Law.ex_ite, not_true_eq_false, ite_false]
    nlinarith [quarter_le_pr_fullRank_dual full, nonneg B]
  · simpa [full] using le_one B

end AlekhnovichSize
