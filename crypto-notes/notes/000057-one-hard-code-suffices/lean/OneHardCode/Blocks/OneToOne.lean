import OneHardCode.Rules.Draws
import Shared.LinearAlgebra.Rank
import Shared.Algebra.Counting.RandomMatrix

/-! # Matrices with independent columns, and their products with uniform matrices -/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype

variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n] {g : ℕ}

/-- The columns of `M` are linearly independent. -/
def OneToOne {m : Type} (M : Matrix m n F2) : Prop := Function.Injective M.mulVec

theorem oneToOne_iff_rank {M : Matrix m n F2} : OneToOne M ↔ M.rank = card n := rank_eq_card_width_iff_injective.symm

theorem oneToOne_iff_inverse [DecidableEq n] {M : Matrix m n F2} : OneToOne M ↔ ∃ L : Matrix n m F2, L * M = 1 :=
  oneToOne_iff_rank.trans rank_eq_card_width_iff_exists_left_inverse

theorem OneToOne.mul {l : Type} {M : Matrix l m F2} {N : Matrix m n F2} (hM : OneToOne M) (hN : OneToOne N) : OneToOne (M * N) :=
  fun v w h => hN (hM (by rwa [mulVec_mulVec, mulVec_mulVec]))

theorem exists_oneToOne (le : card n ≤ card m) : ∃ M : Matrix m n F2, OneToOne M := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  exact ⟨.of fun i j => if i = e j then 1 else 0, fun v w h => funext fun j => by
    simpa [mulVec, dotProduct, e.injective.eq_iff] using congrFun h (e j)⟩

theorem OneToOne.onto {l : Type} {M : Matrix m n F2} (h : OneToOne M) : Function.Surjective fun A : Matrix l m F2 => A * M := by
  classical
  obtain ⟨L, h⟩ := oneToOne_iff_inverse.1 h
  exact fun B => ⟨B * L, by simp only [Matrix.mul_assoc, h, Matrix.mul_one]⟩

theorem OneToOne.law {M : Matrix m n F2} (h : OneToOne M) : (law fun A : Matrix l m F2 => A * M) = unif _ := law_onto h.onto

theorem OneToOne.onto_left {n : Type} {A : Matrix l m F2} (h : OneToOne Aᵀ) : Function.Surjective fun H : Matrix m n F2 => A * H :=
  fun B => let ⟨H, e⟩ := h.onto Bᵀ; ⟨Hᵀ, by simpa using congrArg transpose e⟩

/-- A uniform matrix with `g` spare rows has independent columns, except with probability `2 ^ (-g)`. -/
theorem pr_not_oneToOne (room : card n + g ≤ card m) : ((unif (Matrix m n F2)).pr fun M => ¬OneToOne M) ≤ 1 / 2 ^ g := by
  simp only [oneToOne_iff_rank]
  refine pr_rank_ne_card_width_le.trans ?_
  rw [ZMod.card, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two room

/-- The same for a product with a fixed matrix of large rank. -/
theorem pr_not_oneToOne_mul (T : Matrix l m F2) (room : card n + g ≤ T.rank) :
    ((unif (Matrix m n F2)).pr fun G => ¬OneToOne (T * G)) ≤ 1 / 2 ^ g := by
  obtain ⟨r, hr⟩ : ∃ r, T.rank = r := ⟨_, rfl⟩
  rw [hr] at room
  obtain ⟨B, C, rfl, hB, hC⟩ := exists_rank_factorization hr
  have onto : OneToOne Cᵀ := oneToOne_iff_rank.2 (by simpa using hC)
  have uniform : (law fun G : Matrix m n F2 => C * G) = unif _ := law_onto onto.onto_left
  refine le_trans ?_ (pr_not_oneToOne (m := Fin r) (n := n) (by simpa using room))
  rw [← pr_unif_comp uniform]
  exact Law.pr_mono _ fun G bad good => bad (Matrix.mul_assoc B C G ▸ (oneToOne_iff_rank.2 (by simpa using hB)).mul good)

theorem law_transpose : (law fun A : Matrix m n F2 => Aᵀ) = unif _ := law_onto fun A => ⟨Aᵀ, rfl⟩

theorem pr_not_onto (room : card m + g ≤ card n) : ((unif (Matrix m n F2)).pr fun A => ¬OneToOne Aᵀ) ≤ 1 / 2 ^ g :=
  (pr_unif_comp law_transpose fun M => ¬OneToOne M).trans_le (pr_not_oneToOne room)

end OneHardCode
