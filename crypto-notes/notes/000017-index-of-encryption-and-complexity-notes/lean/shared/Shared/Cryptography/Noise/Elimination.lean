import Shared.Cryptography.Noise.Circuits

/-!
# Gaussian elimination as a circuit

A *generalized inverse* of `A` is a matrix `G` with `A G A = A`, so that `G b` solves `A x = b` whenever there is a
solution. We start from `G = 0` and clear the entries of `A - A G A` one at a time. The order does not depend on `A`.
-/

noncomputable section
namespace Cryptography.Noise
open Complexity Matrix
open Fintype (card)

variable {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def residual (A : Matrix ι κ F) (G : Matrix κ ι F) : Matrix ι κ F := A - A * G * A

/-- The matrix whose only entry is `c`, at the transposed position of `p`. -/
private def entry (p : ι × κ) (c : F) : Matrix κ ι F := of fun j i => if i = p.1 then if j = p.2 then c else 0 else 0

/-- One step. If the residual is nonzero at `p`, it clears the whole column. Otherwise it changes nothing. -/
private def pivot (A : Matrix ι κ F) (p : ι × κ) (G : Matrix κ ι F) : Matrix κ ι F :=
  G + (1 - G * A) * entry p (residual A G p.1 p.2)⁻¹ * (1 - A * G)

private theorem residual_pivot (A : Matrix ι κ F) (p : ι × κ) (G : Matrix κ ι F) (i : ι) (j : κ) :
    residual A (pivot A p G) i j =
      residual A G i j - residual A G i p.2 * (residual A G p.1 p.2)⁻¹ * residual A G p.1 j := by
  have update (E : Matrix κ ι F) :
      residual A (G + (1 - G * A) * E * (1 - A * G)) = residual A G - residual A G * E * residual A G := by
    simp only [residual, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]
    abel
  rw [pivot, update]
  simp [Matrix.mul_apply, entry]

private theorem exists_pivots (T : Finset κ) : ∃ l : List (ι × κ), l.length = T.card * card ι ∧
    ∀ A : Matrix ι κ F, ∀ j ∈ T, ∀ i, residual A (l.foldr (pivot A) 0) i j = 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert j T hj ih =>
    have column (U : Finset ι) : ∃ l : List (ι × κ), l.length = T.card * card ι + U.card ∧ ∀ A : Matrix ι κ F,
        (∀ j ∈ T, ∀ i, residual A (l.foldr (pivot A) 0) i j = 0) ∧ ∀ i ∈ U, residual A (l.foldr (pivot A) 0) i j = 0 := by
      induction U using Finset.induction_on with
      | empty => simpa using ih
      | insert i U hi ih =>
        obtain ⟨l, length, zero⟩ := ih
        refine ⟨(i, j) :: l, by simp [length, hi, add_assoc], fun A => ⟨fun j' hj' i' => ?_, fun i' hi' => ?_⟩⟩
        · simp [residual_pivot, (zero A).1 j' hj']
        · rw [List.foldr_cons, residual_pivot]
          rcases Finset.mem_insert.1 hi' with rfl | hi'
          · by_cases h : residual A (l.foldr (pivot A) 0) i' j = 0 <;> simp [h]
          · simp [(zero A).2 i' hi']
    obtain ⟨l, length, zero⟩ := column Finset.univ
    refine ⟨l, by simp [length, hj, add_mul], fun A j' hj' i => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    exacts [(zero A).2 i (Finset.mem_univ i), (zero A).1 j' hj' i]

/-- The generalized inverse that Gaussian elimination finds. -/
def generalizedInverse (A : Matrix ι κ F) : Matrix κ ι F :=
  (exists_pivots (F := F) (ι := ι) (Finset.univ : Finset κ)).choose.foldr (pivot A) 0

theorem mul_generalizedInverse_mul (A : Matrix ι κ F) : A * generalizedInverse A * A = A :=
  (sub_eq_zero.1 (Matrix.ext fun i j =>
    (exists_pivots (F := F) (ι := ι) (Finset.univ : Finset κ)).choose_spec.2 A j (Finset.mem_univ j) i)).symm

/-- If `A` has independent columns, then its generalized inverse is a left inverse. -/
theorem generalizedInverse_mulVec {A : Matrix ι κ F} (h : ∀ s, A *ᵥ s = 0 → s = 0) (s : κ → F) :
    generalizedInverse A *ᵥ A *ᵥ s = s :=
  sub_eq_zero.1 (h _ (by rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_generalizedInverse_mul, sub_self]))

/-- A matrix with independent rows has a right inverse. -/
theorem exists_rightInverse {B : Matrix ι κ F} (h : ∀ s, Bᵀ *ᵥ s = 0 → s = 0) : ∃ G : Matrix κ ι F, B * G = 1 := by
  have left : generalizedInverse Bᵀ * Bᵀ = 1 := Matrix.ext fun i j => by
    simpa [Matrix.one_apply, Pi.single_apply] using
      congrFun ((mulVec_mulVec ..).symm.trans (generalizedInverse_mulVec h (Pi.single j 1))) i
  exact ⟨(generalizedInverse Bᵀ)ᵀ, by simpa using congrArg transpose left⟩

variable [Bits F] {a n : ℕ}

private theorem hasCirc_pivot (h : RingCirc F a) (inv : HasCirc (fun x : F => x⁻¹) a) (hι : card ι ≤ n) (hκ : card κ ≤ n)
    (p : ι × κ) : HasCirc (fun q : Matrix ι κ F × Matrix κ ι F => pivot q.1 p q.2) (21 * a * n ^ 3) := by
  have A := (IsProj.id (α := Matrix ι κ F × Matrix κ ι F)).fst.hasCirc (s := 0)
  have G := (IsProj.id (α := Matrix ι κ F × Matrix κ ι F)).snd.hasCirc (s := 0)
  have AG := h.matrixMul hι hκ hι A G
  have place : IsProj (entry (F := F) p) :=
    isProj_matrix fun _ _ => IsProj.ite _ (IsProj.ite _ IsProj.id (IsProj.const 0)) (IsProj.const 0)
  have E := place.comp_circ (inv.comp ((isProj_entry IsProj.id p.1 p.2).comp_circ
    (h.matrixSub hι hκ A (h.matrixMul hι hι hκ AG A))))
  have left := h.matrixSub hκ hκ ((IsProj.const 1).hasCirc (s := 0)) (h.matrixMul hκ hι hκ G A)
  have right := h.matrixSub hι hι ((IsProj.const 1).hasCirc (s := 0)) AG
  refine (h.matrixAdd hκ hι G (h.matrixMul hκ hι hι (h.matrixMul hκ hκ hι left E) right)).mono ?_
  have : a ≤ a * n ^ 3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos ((Fintype.card_pos_iff.2 ⟨p.1⟩).trans_le hι))
  linarith

/-- Gaussian elimination on at most `n` rows and columns has a circuit of `21 n⁵` field operations. -/
theorem hasCirc_generalizedInverse (h : RingCirc F a) (inv : HasCirc (fun x : F => x⁻¹) a) (hι : card ι ≤ n)
    (hκ : card κ ≤ n) : HasCirc (generalizedInverse : Matrix ι κ F → _) (21 * a * n ^ 5) := by
  have fold (l : List (ι × κ)) : HasCirc (fun A : Matrix ι κ F => l.foldr (pivot A) 0) (l.length * (21 * a * n ^ 3)) := by
    induction l with
    | nil => exact (IsProj.const (0 : Matrix κ ι F)).hasCirc
    | cons p l ih => exact (ih.share (hasCirc_pivot h inv hι hκ p)).mono (Nat.succ_mul _ _).ge
  refine (fold _).mono ?_
  rw [(exists_pivots (F := F) (ι := ι) (Finset.univ : Finset κ)).choose_spec.1, Finset.card_univ]
  calc card κ * card ι * (21 * a * n ^ 3) ≤ n * n * (21 * a * n ^ 3) := by gcongr
    _ = _ := by ring

end Cryptography.Noise
