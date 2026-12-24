import Mathlib
import Shared.Complexity.Math.F2
import Shared.Probability.Basic
import Shared.LinearAlgebra.RankNormalForm
import Shared.LinearAlgebra.Blocks

/-!
# Few random columns span most of a matrix of low rank

Let the columns of `E` come in `Ω` copies, and let its rank be at most `r` for each copy. Form `4r` random combinations of
columns, the same ones in every copy. With high probability they span all columns of half of the copies, after a change of
basis among the copies. This is Lemma 10.7, with the paper's proof and other constants.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix Module
open scoped Kronecker

variable {m c n Ω : Type} [Fintype m] [Fintype c] [Fintype n] [Fintype Ω] [DecidableEq c] [DecidableEq Ω] {r : ℕ}

/-- Multiplication on the right. -/
abbrev times (x : Matrix Ω Ω F2) : Matrix m Ω F2 →ₗ[F2] Matrix m Ω F2 := mulRightLinearMap m F2 x

/-- Few matrices of the space `𝓖` have their rows in any one small subspace. -/
def Spread (r : ℕ) (𝓖 : Submodule F2 (Matrix m Ω F2)) : Prop :=
  ∀ k : Matrix Ω Ω F2, finrank F2 (𝓖 ⊓ LinearMap.ker (times k) : Submodule F2 (Matrix m Ω F2)) ≤ 2 * r * (card Ω - k.rank)

/-- Every space becomes spread when at most half of the columns are given up. -/
theorem exists_spread (𝓕 : Submodule F2 (Matrix m Ω F2)) (small : finrank F2 𝓕 ≤ r * card Ω) (pos : 0 < r) :
    ∃ x : Matrix Ω Ω F2, card Ω ≤ 2 * x.rank ∧ Spread r (𝓕.map (times x)) := by
  obtain ⟨x, best⟩ := Finite.exists_min fun x : Matrix Ω Ω F2 => finrank F2 (𝓕.map (times x)) + 2 * r * (card Ω - x.rank)
  refine ⟨x, ?_, fun k => ?_⟩
  · have all := best 1
    rw [rank_one, Nat.sub_self] at all
    have : 2 * (card Ω - x.rank) ≤ card Ω :=
      Nat.le_of_mul_le_mul_left
        (by linarith [Submodule.finrank_map_le (times 1) 𝓕, Nat.zero_le (finrank F2 (𝓕.map (times x)))]) pos
    omega
  · have split := Submodule.finrank_map_add_finrank_inf_ker (times k) (𝓕.map (times x))
    rw [← Submodule.map_comp, ← mulRightLinearMap_mul] at split
    have := rank_add_rank_le_rank_mul_add_card x k
    linarith [best (x * k),
      Nat.mul_le_mul_left (2 * r) (show card Ω - (x * k).rank ≤ card Ω - x.rank + (card Ω - k.rank) by omega)]

theorem card_matrices [Fintype (Matrix m n F2)] : card (Matrix m n F2) = 2 ^ (card n * card m) := by
  classical
  exact (card_congr Matrix.of.symm).trans (by simp [pow_mul])

omit [DecidableEq Ω] in
/-- Random combinations of rows rarely miss a matrix of high rank. -/
theorem pr_annihilates (G : Matrix (c ⊕ n) Ω F2) :
    ((unif (Matrix c n F2)).pr fun V => fromCols (1 : Matrix c c F2) V * G = 0) ≤ 1 / 2 ^ (G.rank * card c) := by
  obtain ⟨G₁, G₂, eq⟩ : ∃ G₁ G₂, G = fromRows G₁ G₂ := ⟨_, _, (fromRows_toRows G).symm⟩
  have event (V : Matrix c n F2) (h : fromCols (1 : Matrix c c F2) V * G = 0) : V * G₂ = G₁ := by
    rw [eq, fromCols_mul_fromRows, Matrix.one_mul] at h
    rw [← add_add_cancel_left G₁ (V * G₂), h, add_zero]
  by_cases possible : ∃ V : Matrix c n F2, fromCols (1 : Matrix c c F2) V * G = 0
  · obtain ⟨V₀, h⟩ := possible
    have le : G.rank ≤ G₂.rank := by
      simpa only [fromRows_mul, event V₀ h, Matrix.one_mul, ← eq] using
        open Classical in rank_mul_le_right (fromRows V₀ (1 : Matrix n n F2)) G₂
    obtain ⟨A, B, one⟩ := (card_le_rank_iff_exists_mul_mul_eq_one (ι := Fin G.rank)).1 ((card_fin _).trans_le le)
    have uniform : (law fun V : Matrix c n F2 => V * (G₂ * B)) = unif _ :=
      law_of_surjective (addMonoidHomMulRight (G₂ * B)) fun Y =>
        ⟨Y * A, show Y * A * (G₂ * B) = Y by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, one, Matrix.mul_one]⟩
    refine (Law.pr_mono _ (E' := fun V : Matrix c n F2 => V * (G₂ * B) = G₁ * B)
      fun V h => by rw [← Matrix.mul_assoc, event V h]).trans ?_
    rw [pr_unif_comp uniform (· = G₁ * B), pr_unif_eq, card_matrices]
    simp
  · exact (Law.pr_eq_zero _ (not_exists.1 possible)).trans_le (by positivity)

/-- Few random combinations of rows detect every non-zero matrix of a spread space. -/
theorem Spread.pr_missed {𝓖 : Submodule F2 (Matrix (c ⊕ n) Ω F2)} (spread : Spread r 𝓖) (few : card Ω ≤ r)
    (many : 4 * r ≤ card c) :
    ((unif (Matrix c n F2)).pr fun V => ∃ G ∈ 𝓖, G ≠ 0 ∧ fromCols (1 : Matrix c c F2) V * G = 0) ≤ card Ω * (1 / 2 ^ r) := by
  -- A union bound, first over the matrices with one row space and then over the row spaces.
  have one_space {i} (C : Matrix (Fin i) Ω F2) : ((unif (Matrix c n F2)).pr fun V => ∃ B : Matrix (c ⊕ n) (Fin i) F2,
      B * C ∈ 𝓖 ∧ (B * C).rank = i ∧ fromCols (1 : Matrix c c F2) V * (B * C) = 0) ≤
        2 ^ (2 * r * i) * (1 / 2 ^ (i * card c)) := by
    obtain ⟨C', inverse⟩ := exists_mul_mul_eq_self C
    have corank : card Ω - (1 - C' * C).rank ≤ i := by
      have := rank_add_le (1 - C' * C) (C' * C)
      rw [sub_add_cancel, rank_one] at this
      have := (rank_mul_le_left C' C).trans ((rank_le_card_width C').trans_eq (card_fin i))
      omega
    have small := (spread (1 - C' * C)).trans (Nat.mul_le_mul_left _ corank)
    have mem (B : Matrix (c ⊕ n) (Fin i) F2) (h : B * C ∈ 𝓖) : B * C ∈ 𝓖 ⊓ LinearMap.ker (times (1 - C' * C)) :=
      ⟨h, show B * C * (1 - C' * C) = 0 by rw [Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc C, inverse]; simp⟩
    generalize 𝓖 ⊓ LinearMap.ker (times (1 - C' * C)) = 𝓗 at small mem
    have := Fintype.ofFinite 𝓗
    refine (Law.pr_mono _ (E' := fun V : Matrix c n F2 => ∃ G : 𝓗, G.1.rank = i ∧ fromCols (1 : Matrix c c F2) V * G.1 = 0)
      fun V ⟨B, h, rest⟩ => ⟨⟨_, mem B h⟩, rest⟩).trans
      ((Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ (i * card c)) fun G => ?_).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    · by_cases h : G.1.rank = i
      · exact (Law.pr_mono _ fun _ => And.right).trans (h ▸ pr_annihilates G.1)
      · exact (Law.pr_eq_zero _ fun _ e => h e.1).trans_le (by positivity)
    · rw [card_eq_pow_finrank (K := F2), ZMod.card]
      exact_mod_cast Nat.pow_le_pow_right two_pos small
  refine (Law.pr_mono _ (E' := fun V : Matrix c n F2 => ∃ (i : Fin (card Ω)) (C : Matrix (Fin (i.1 + 1)) Ω F2)
    (B : Matrix (c ⊕ n) (Fin (i.1 + 1)) F2),
      B * C ∈ 𝓖 ∧ (B * C).rank = i.1 + 1 ∧ fromCols (1 : Matrix c c F2) V * (B * C) = 0) ?_).trans
    ((Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ r) fun i => (Law.pr_exists_le_card_mul_const _ one_space).trans ?_).trans_eq
      (by rw [card_fin]))
  · rintro V ⟨G, mem, ne, zero⟩
    obtain ⟨i, rank⟩ := Nat.exists_eq_succ_of_ne_zero (rank_pos_iff.2 ne).ne'
    have := rank_le_card_width G
    obtain ⟨B, C, rfl, -⟩ := exists_rank_factorization rank
    exact ⟨⟨i, by omega⟩, C, B, mem, rank, zero⟩
  · rw [card_matrices, card_fin, ← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    exact pow_le_pow_right₀ one_le_two
      (by linarith [Nat.mul_le_mul_right (i.1 + 1) few, Nat.mul_le_mul_left (i.1 + 1) many, Nat.zero_le (r * i.1)])

/-- **The columns of a remainder** (Lemma 10.7). The matrix `x` picks the good half of the copies, and does not depend on `V`. -/
theorem exists_spanned_half {Ω' : Type} [Fintype Ω'] [DecidableEq Ω'] [DecidableEq n] (E : Matrix m ((c ⊕ n) × Ω) F2)
    (low : E.rank ≤ r * card Ω) (pos : 0 < r) (few : card Ω ≤ r) (many : 4 * r ≤ card c) (half : 2 * card Ω' ≤ card Ω) :
    ∃ (Q : Matrix Ω' Ω F2) (x : Matrix Ω Ω' F2), Q * x = 1 ∧
      ((unif (Matrix c n F2)).pr fun V => ¬∃ T : Matrix (c × Ω) ((c ⊕ n) × Ω') F2,
        E * (1 : Matrix (c ⊕ n) (c ⊕ n) F2) ⊗ₖ x = E * (fromCols (1 : Matrix c c F2) V)ᵀ ⊗ₖ (1 : Matrix Ω Ω F2) * T) ≤
        card Ω * (1 / 2 ^ r) := by
  let fold : ((c ⊕ n) × Ω → F2) →ₗ[F2] Matrix (c ⊕ n) Ω F2 := ⟨⟨fun f => .of fun i h => f (i, h), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have folded {a b : Type} (v : m → F2) (M : Matrix (c ⊕ n) a F2) (x : Matrix Ω b F2) (i : a × b) :
      ((E * M ⊗ₖ x)ᵀ *ᵥ v) i = (Mᵀ * fold (Eᵀ *ᵥ v) * x) i.1 i.2 := by
    rw [transpose_mul, ← mulVec_mulVec]
    generalize Eᵀ *ᵥ v = f
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact (sum_prod_type_right _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)
  obtain ⟨x, large, spread⟩ := exists_spread ((LinearMap.range Eᵀ.mulVecLin).map fold)
    ((Submodule.finrank_map_le _ _).trans ((rank_transpose E).trans_le low)) pos
  obtain ⟨Q, B, one⟩ := (card_le_rank_iff_exists_mul_mul_eq_one (ι := Ω') (A := x)).1 (by omega)
  refine ⟨Q, x * B, by rw [← Matrix.mul_assoc, one], (Law.pr_mono _ fun V bad => ?_).trans (spread.pr_missed few many)⟩
  by_contra none
  obtain ⟨T, eq⟩ := (ker_mulVecLin_le_iff (A := (E * (fromCols (1 : Matrix c c F2) V)ᵀ ⊗ₖ (1 : Matrix Ω Ω F2))ᵀ)
      (B := (E * (1 : Matrix (c ⊕ n) (c ⊕ n) F2) ⊗ₖ (x * B))ᵀ)).1 fun v h => by
    have seen : fromCols (1 : Matrix c c F2) V * fold (Eᵀ *ᵥ v) = 0 := by
      rw [← Matrix.mul_one (_ * fold _)]
      ext i j
      exact (folded v (fromCols (1 : Matrix c c F2) V)ᵀ 1 (i, j)).symm.trans (congrFun h (i, j))
    have zero : fold (Eᵀ *ᵥ v) * x = 0 := by
      by_contra ne
      exact none ⟨fold (Eᵀ *ᵥ v) * x, ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩, ne, by rw [← Matrix.mul_assoc, seen, Matrix.zero_mul]⟩
    exact funext fun i => (folded v _ _ i).trans (by simp [← Matrix.mul_assoc, zero])
  exact bad ⟨Tᵀ, (congrArg transpose eq).trans (transpose_mul _ _)⟩

end OneHardCode.Pads
