import NumberPartitioning.Background.Coefficients
import Shared.Probability.Basic

/-!
# Ways of being small

A seminorm on the residues is a notion of size that is symmetric and subadditive, so that a combination of small residues
with modest coefficients is still small. One example is the distance from zero on the circle. Step 1 finds another, which is
adapted to the given list.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Finset

section Group
variable {G : Type} [AddCommGroup G] (ℓ : AddGroupSeminorm G)

/-- The elements of size at most 1. -/
def unitBall [Fintype G] : Finset G := {y | ℓ y ≤ 1}

@[simp] theorem mem_unitBall [Fintype G] {y : G} : y ∈ unitBall ℓ ↔ ℓ y ≤ 1 := by simp [unitBall]

end Group

variable {q : ℕ}

theorem seminorm_combination_le {ι : Type} [Fintype ι] {K : ℕ} (ℓ : AddGroupSeminorm (ZMod q)) (x : ι → Coeff K)
    {a : ι → ZMod q} {ε : ℝ} (small : ∀ i, ℓ (a i) ≤ ε) : ℓ (combination x a) ≤ Fintype.card ι * (K * ε) := by
  let _ := ℓ.toSeminormedAddCommGroup
  have term (i : ι) : ‖(x i).val * a i‖ ≤ K * ε := by
    have modest : ‖(x i).val‖ ≤ K := by rw [Int.norm_eq_abs]; exact_mod_cast (x i).abs_val_le
    rw [← zsmul_eq_mul]
    exact (norm_zsmul_le _ (a i)).trans (mul_le_mul modest (small i) (norm_nonneg _) K.cast_nonneg)
  exact (norm_sum_le_of_le univ fun i _ => term i).trans (by simp)

/-- The distance of a residue from zero. -/
def distanceToZero : AddGroupSeminorm (ZMod q) where
  toFun y := y.valMinAbs.natAbs
  map_zero' := by simp
  add_le' y z := by exact_mod_cast (ZMod.natAbs_valMinAbs_add_le y z).trans (Int.natAbs_add_le _ _)
  neg' y := by rw [ZMod.natAbs_valMinAbs_neg]

theorem distanceToZero_le_iff {y : ZMod q} {V : ℕ} : distanceToZero y ≤ V ↔ y.valMinAbs.natAbs ≤ V := Nat.cast_le

theorem distanceToZero_natCast_le [NeZero q] {n V : ℕ} (le : n ≤ V) : distanceToZero (n : ZMod q) ≤ V := by
  rw [distanceToZero_le_iff, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
  exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans le)

theorem pr_distanceToZero_le [NeZero q] (V : ℕ) : ((unif (ZMod q)).pr fun y => distanceToZero y ≤ V) ≤ (2 * V + 1) / q := by
  have few : #{y : ZMod q | distanceToZero y ≤ V} ≤ 2 * V + 1 := by
    refine (card_le_card_of_injOn (t := Icc (-V : ℤ) V) ZMod.valMinAbs
      (fun y hy => ?_) ZMod.injective_valMinAbs.injOn).trans ?_
    · have := distanceToZero_le_iff.1 (mem_filter.1 (mem_coe.1 hy)).2
      exact mem_coe.2 (mem_Icc.2 (by omega))
    · rw [Int.card_Icc]; omega
  rw [pr_unif, ZMod.card]
  exact div_le_div_of_nonneg_right (by exact_mod_cast few) q.cast_nonneg

/-- **Small in two ways.** The size of `y` is at most 1 if `ℓ y ≤ 1` and `ρ y` is within `V` of zero. -/
def twoWays (ℓ : AddGroupSeminorm (ZMod q)) (ρ : ZMod q) (V : ℕ) : AddGroupSeminorm (ZMod q) :=
  ℓ ⊔ (V : NNReal)⁻¹ • distanceToZero.comp (.mulLeft ρ)

theorem twoWays_le_iff {ℓ : AddGroupSeminorm (ZMod q)} {ρ y : ZMod q} {V : ℕ} {ε : ℝ} (pos : 0 < V) :
    twoWays ℓ ρ V y ≤ ε ↔ ℓ y ≤ ε ∧ distanceToZero (ρ * y) ≤ ε * V := by
  simp [twoWays, NNReal.smul_def, inv_mul_le_iff₀' (Nat.cast_pos (α := ℝ) |>.2 pos)]

end NumberPartitioning.WorstCase
