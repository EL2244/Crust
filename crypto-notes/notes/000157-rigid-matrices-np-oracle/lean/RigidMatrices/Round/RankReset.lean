import RigidMatrices.Round.Blocks

/-!
# Lowering the rank

A sum of several products of thin factors is to be written as one such product plus a sparse matrix. The prover
decomposes the square matrices that hold the factors, as `X = S + A B` and `Y = S' + A' B'`. Then

  `X Δ Y = S Δ S' + A (B Δ Y) + (S Δ A') B'`,

and the last two terms have rank `r`, far less than a block has room for. The new factors are tied to the old ones by a
few equations with block diagonal matrices, each of which serves all `k` blocks at once.

This is the paper's lemma "Rank parameter", joined with its lemma on sums. It needs no bound on the rank of the factors
that it is given, so we never have to keep track of one.
-/

noncomputable section

namespace RigidMatrices.Round

open Finset Matrix

variable {R T : Type} [CommRing R] [Fintype T] {N κ r : ℕ}

/-- The equations that show `∑ X t Δ Y t = ∑ S t Δ S' t + X' Δ Y'`. -/
def Merges (κ : ℕ) (X Y S S' : T → Square N R) (X' Y' : Square N R) : Prop :=
  ∃ P P' P'' Z : T → Square N R, Y' = ∑ t, (P t * Y t + P'' t * Z t) ∧
    ∀ t, (BlockDiagonal κ (P t) ∧ BlockDiagonal κ (P' t) ∧ BlockDiagonal κ (P'' t)) ∧
      X t = S t + X' * P t ∧ Y t = S' t + P' t * Z t ∧ S t * P' t = X' * P'' t

variable {X Y S S' : T → Square N R} {X' Y' : Square N R}

theorem Merges.sound (h : Merges κ X Y S S' X' Y') (σ : BitVec κ) :
    ∑ t, X t * Δ σ * Y t = ∑ t, S t * Δ σ * S' t + X' * Δ σ * Y' := by
  obtain ⟨P, P', P'', Z, rfl, h⟩ := h
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨⟨hP, hP', hP''⟩, hX, hY, cross⟩ := h t
  have move {P : Square N R} (h : BlockDiagonal κ P) (A B : Square N R) : A * Δ σ * (P * B) = A * P * Δ σ * B := by
    rw [mul_assoc A P, h.commute]
    simp only [mul_assoc]
  calc X t * Δ σ * Y t = S t * Δ σ * (S' t + P' t * Z t) + X' * P t * Δ σ * Y t := by rw [← hY, hX, add_mul, add_mul]
    _ = _ := by rw [mul_add, mul_add, move hP, move hP', move hP'', cross]; abel

/-- Matrices whose blocks have low rank are multiples of one matrix, block by block. -/
theorem exists_common_factor {I : Type} [Fintype I] (Z : I → Square N R) (room : 2 ^ κ * (Fintype.card I * r) ≤ N)
    (low : ∀ i (σ : BitVec κ), ∃ (A : Matrix _ (Fin r) R) (B : Matrix (Fin r) _ R), Z i * Δ σ = A * B) :
    ∃ X' : Square N R, ∀ i, ∃ P, BlockDiagonal κ P ∧ Z i = X' * P := by
  classical
  obtain ⟨J⟩ : Nonempty (Slots R N κ I (Fin r)) := Slots.nonempty (by simpa using room)
  choose A B factors using low
  refine ⟨J.sideBySide fun a => A a.1 a.2, fun i => ⟨_, blockDiagonal_ofBlocks fun σ => J.select (i, σ) * B i σ, ?_⟩⟩
  rw [ofBlocks, Finset.mul_sum, ← mul_one (Z i), ← sum_Δ (κ := κ), Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Matrix.mul_assoc (Δ σ), J.inside, ← Matrix.mul_assoc, ← Matrix.mul_assoc, J.sideBySide_mul_select, ← factors,
    mul_assoc, Δ_mul_Δ, ite_eq_left rfl]

/-- Decompositions of the old factors give new ones. -/
theorem Merges.complete (room : 2 ^ κ * (2 * Fintype.card T * r) ≤ N)
    (hX : ∀ t, ∃ (A : Matrix _ (Fin r) R) (B : Matrix (Fin r) _ R), X t = S t + A * B)
    (hY : ∀ t, ∃ (A : Matrix _ (Fin r) R) (B : Matrix (Fin r) _ R), Y t = S' t + A * B) :
    ∃ X' Y', Merges κ X Y S S' X' Y' := by
  classical
  choose A B hX using hX
  choose A' B' hY using hY
  obtain ⟨J⟩ : Nonempty (Slots R N κ T (Fin r)) :=
    Slots.nonempty (le_trans (by rw [Fintype.card_fin]; gcongr; omega) room)
  -- `P'` has the pieces of `A'` on its diagonal, and `Z` has a copy of `B'` in each block.
  let P' (t : T) : Square N R := ofBlocks fun σ => A' t * (J.select (t, σ))ᵀ
  let Z : Square N R := J.stacked fun a => B' a.1
  have split (t) : P' t * Z = A' t * B' t := by
    simp only [P', Z, ofBlocks, Finset.sum_mul, Matrix.mul_assoc, J.inside_transpose, J.select_mul_stacked]
    rw [← Finset.sum_mul, sum_Δ, one_mul]
  obtain ⟨X', common⟩ := exists_common_factor (κ := κ) (r := r) (Sum.elim (fun t => A t * B t) fun t => S t * P' t)
    (by simpa [two_mul] using room) fun
      | .inl t, σ => ⟨A t, B t * (Δ σ : Square N R), Matrix.mul_assoc ..⟩
      | .inr t, σ => ⟨S t * (Δ σ : Square N R) * A' t, (J.select (t, σ))ᵀ * (Δ σ : Square N R), by
          simp only [Sum.elim_inr, P', Matrix.mul_assoc, ofBlocks_mul_Δ]⟩
  choose P diagonal multiple using common
  exact ⟨X', _, fun t => P (.inl t), P', fun t => P (.inr t), fun _ => Z, rfl, fun t =>
    ⟨⟨diagonal _, blockDiagonal_ofBlocks _, diagonal _⟩, (hX t).trans (congrArg _ (multiple (.inl t))),
      by rw [split, hY], multiple (.inr t)⟩⟩

end RigidMatrices.Round
