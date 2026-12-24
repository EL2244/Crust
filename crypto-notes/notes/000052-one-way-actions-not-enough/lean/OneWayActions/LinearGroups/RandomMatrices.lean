import Shared.Probability.Basic
import Shared.Probability.RandomLinear
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.RankNormalForm

/-!
# Random matrices with a prescribed product

A random wide matrix almost always has full rank, and all matrices of full rank are alike up to a change of basis. So a
fixed configuration of such matrices, written in a random basis, consists of matrices that each look uniform.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix
open Fintype (card)

variable {E α β ν ι : Type}

/-- Matrices written one above the other. -/
def stack : (ι → Matrix α ν E) ≃ Matrix (ι × α) ν E where
  toFun A := of fun p => A p.1 p.2
  invFun A i := of fun a => A (i, a)

variable [Field E] [Fintype α] [Fintype ν]

/-- If there is room, any matrix is the table of inner products of the rows of two matrices of full rank. -/
theorem exists_product_eq [Fintype β] (Z : Matrix α β E) (room : card α + card β ≤ card ν) :
    ∃ (A : Matrix α ν E) (B : Matrix β ν E), A * Bᵀ = Z ∧ A.rank = card α ∧ B.rank = card β := by
  classical
  obtain ⟨f⟩ : Nonempty (α ⊕ β ↪ ν) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  let I : Matrix α ν E := of fun a j => if f (.inl a) = j then 1 else 0
  let J : Matrix β ν E := of fun b j => if f (.inr b) = j then 1 else 0
  have II : I * Iᵀ = 1 := by ext; simp [I, Matrix.mul_apply, Matrix.one_apply]
  have JJ : J * Jᵀ = 1 := by ext; simp [J, Matrix.mul_apply, Matrix.one_apply]
  have IJ : I * Jᵀ = 0 := by ext; simp [I, J, Matrix.mul_apply]
  have JI : J * Iᵀ = 0 := by ext; simp [I, J, Matrix.mul_apply]
  refine ⟨I + Z * J, J, ?_, rank_eq_card_height_iff_exists_right_inverse.2 ⟨Iᵀ, ?_⟩,
    rank_eq_card_height_iff_exists_right_inverse.2 ⟨Jᵀ, JJ⟩⟩
  · rw [Matrix.add_mul, Matrix.mul_assoc, IJ, JJ, Matrix.mul_one, zero_add]
  · rw [Matrix.add_mul, Matrix.mul_assoc, II, JI, Matrix.mul_zero, add_zero]

variable [Fintype E]

/-! ## Three unlikely events -/

/-- A random matrix tells two given matrices apart. -/
theorem pr_mul_eq_mul_le {X Y : Matrix ν β E} (ne : X ≠ Y) :
    ((unif (Matrix α ν E)).pr fun W => W * X = W * Y) ≤ 1 / card E ^ card α := by
  classical
  obtain ⟨b, column⟩ : ∃ b, Xᵀ b - Yᵀ b ≠ 0 := by
    by_contra! same
    exact ne (transpose_injective (funext fun b => sub_eq_zero.1 (same b)))
  calc ((unif (Matrix α ν E)).pr fun W => W * X = W * Y)
      ≤ (unif (Matrix α ν E)).pr fun W => W *ᵥ (Xᵀ b - Yᵀ b) = 0 := Law.pr_mono _ fun W eq => by
        rw [mulVec_sub, sub_eq_zero]
        exact funext fun a => congrFun (congrFun eq a) b
    _ = 1 / card E ^ card α := by rw [pr_eq_of_unif (law_mulVec column)]; simp

/-- The rows of a random matrix rarely have a nontrivial combination in a given small set. -/
theorem pr_exists_vecMul_mem_le (S : Set (ν → E)) :
    ((unif (Matrix α ν E)).pr fun A => ∃ y, y ≠ 0 ∧ y ᵥ* A ∈ S) ≤ card E ^ card α * (S.ncard / card E ^ card ν) := by
  classical
  have each (y : α → E) : ((unif (Matrix α ν E)).pr fun A => y ≠ 0 ∧ y ᵥ* A ∈ S) ≤ S.ncard / card E ^ card ν := by
    by_cases zero : y = 0
    · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
    · refine (Law.pr_mono _ fun _ => And.right).trans_eq ?_
      rw [pr_unif_comp (law_vecMul zero) (· ∈ S), pr_unif', ← Nat.card_coe_set_eq]
      simp
  simpa using Law.pr_exists_le_card_mul_const _ each

/-- A random matrix with `g` columns to spare has full rank, except with probability `2 ^ (-g)`. -/
theorem pr_rank_ne_le {g : ℕ} (wide : card α + g ≤ card ν) :
    ((unif (Matrix α ν E)).pr fun A => A.rank ≠ card α) ≤ 1 / 2 ^ g := by
  have two : (2 : ℝ) ≤ card E := by exact_mod_cast Fintype.one_lt_card
  refine pr_rank_ne_card_height_le.trans ?_
  generalize (card E : ℝ) = q at two
  have pos : 0 < q := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc q ^ card α * 2 ^ g ≤ q ^ card α * q ^ g := by gcongr
    _ ≤ q ^ card ν := pow_add q _ _ ▸ pow_le_pow_right₀ (by linarith) wide

/-! ## A random change of basis -/

variable [DecidableEq ν]

theorem law_mul_unit (g : GL ν E) : (law fun A : Matrix α ν E => A * g.val) = unif _ :=
  law_bijective <| Function.bijective_iff_has_inverse.2 ⟨fun A => A * g⁻¹.val,
    fun A => by simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one],
    fun A => by simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]⟩

/-- In a random basis, a wide matrix of full rank looks uniform. -/
theorem close_mul_unit {A : Matrix α ν E} (full : A.rank = card α) {g : ℕ} (wide : card α + g ≤ card ν) :
    Close (1 / 2 ^ g) (law fun b : GL ν E => A * b.val) (unif _) := by
  have alike (A' : Matrix α ν E) (full' : ¬A'.rank ≠ card α) :
      (law fun b : GL ν E => A * b.val) = law fun b : GL ν E => A' * b.val := by
    obtain ⟨c, rfl⟩ := exists_eq_mul_unit_of_rank_eq_height full (not_not.1 full')
    simpa only [Units.val_mul, Matrix.mul_assoc] using (law_comp (law_mul_left c) fun b => A * b.val).symm
  have uniform : ((unif (Matrix α ν E)).bind fun A' => law fun b : GL ν E => A' * b.val) = unif _ :=
    (Law.bind_comm _ _ _).trans ((Law.bind_congr _ law_mul_unit).trans (Law.bind_const _ _))
  have close := (Close.of_bad (unif (Matrix α ν E)) alike).mono (pr_rank_ne_le wide)
  rwa [uniform, Law.bind_const] at close

/-- The transpose of an invertible matrix. -/
def transposeUnit (b : GL ν E) : GL ν E := ((isUnit_transpose _).2 b.isUnit).unit

theorem close_mul_unit_transpose {A : Matrix α ν E} (full : A.rank = card α) {g : ℕ} (wide : card α + g ≤ card ν) :
    Close (1 / 2 ^ g) (law fun b : GL ν E => A * b.valᵀ) (unif _) := by
  have uniform : law (transposeUnit (E := E) (ν := ν)) = unif _ :=
    law_bijective (Function.Involutive.bijective fun _ => Units.ext rfl)
  have close := close_mul_unit full wide
  rwa [← law_comp uniform] at close

/-- **Two uniform wide matrices can be coupled so that their product is any given `Z`.** So the matrices `B` that have a
partner with the property `P` are almost as common as that property. -/
theorem pr_le_pr_exists_partner [Fintype β] (Z : Matrix α β E) (P : Matrix α ν E → Prop) {g : ℕ}
    (room : card α + card β ≤ card ν) (wide : card α + g ≤ card ν) (wide' : card β + g ≤ card ν) :
    (unif (Matrix α ν E)).pr P ≤
      ((unif (Matrix β ν E)).pr fun B => ∃ A, P A ∧ A * Bᵀ = Z ∧ A.rank = card α ∧ B.rank = card β) + 2 / 2 ^ g := by
  obtain ⟨A, B, product, fullA, fullB⟩ := exists_product_eq Z room
  set HasPartner := fun B : Matrix β ν E => ∃ A, P A ∧ A * Bᵀ = Z ∧ A.rank = card α ∧ B.rank = card β
  have partner (b : GL ν E) (h : P (A * b.val)) : HasPartner (B * b⁻¹.valᵀ) := by
    refine ⟨A * b.val, h, ?_, (rank_mul_unit A b).trans fullA, (rank_mul_unit B (transposeUnit b⁻¹)).trans fullB⟩
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc A, Units.mul_inv, Matrix.mul_one, product]
  calc (unif (Matrix α ν E)).pr P
      ≤ ((unif (GL ν E)).pr fun b => P (A * b.val)) + 1 / 2 ^ g := (close_mul_unit fullA wide).symm.pr_le P
    _ ≤ ((unif (GL ν E)).pr fun b => HasPartner (B * b.valᵀ)) + 1 / 2 ^ g :=
      add_le_add ((Law.pr_mono _ partner).trans_eq
        (pr_unif_comp law_inv fun b : GL ν E => HasPartner (B * b.valᵀ))) le_rfl
    _ ≤ (unif (Matrix β ν E)).pr HasPartner + 1 / 2 ^ g + 1 / 2 ^ g :=
      add_le_add ((close_mul_unit_transpose fullB wide').pr_le HasPartner) le_rfl
    _ = (unif (Matrix β ν E)).pr HasPartner + 2 / 2 ^ g := by ring

end OneWayActions.LinearGroups
