import OneHardCode.Blocks.Hard

/-!
# Conditioning the error

Given the error, the rows of a uniform matrix and of its syndrome are independent. So the two halves of the rows are two samples with
one secret, and at the price of half the rows the error may be conditioned on any likely event.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

variable {Ω R R' I B Q A : Type} [Fintype R] [Fintype R'] [Fintype I] [Fintype B] [Fintype Q] [Fintype A]
  {ρ : Law Ω} {ε π : ℝ} {E : Ω → Prop}

/-- Of `d + 1` values, one is likely. -/
theorem exists_likely_value (X : Ω → ℕ) {d : ℕ} (bounded : ∀ ω ∈ ρ.support, E ω → X ω ≤ d) (likely : π ≤ ρ.pr E) :
    ∃ j ≤ d, π / (d + 1) ≤ ρ.pr fun ω => E ω ∧ X ω = j := by
  obtain ⟨j, hj, best⟩ := (Finset.range (d + 1)).exists_max_image (fun j => ρ.pr fun ω => E ω ∧ X ω = j) ⟨0, by simp⟩
  refine ⟨j, Nat.le_of_lt_succ (Finset.mem_range.1 hj), (div_le_iff₀' (by positivity)).2 (likely.trans ?_)⟩
  refine le_trans (ρ.pr_mono_support fun ω hω h => ?_) ((ρ.pr_exists_mem_le_card_mul _ best).trans_eq (by simp))
  exact ⟨X ω, Finset.mem_range.2 (Nat.lt_succ_of_le (bounded ω hω h)), h, rfl⟩

/-- A uniform matrix with the syndrome of `W`, plus noise whose rows are uniform in the row space of `N`. -/
def withNoise (R : Type) [Fintype R] (W : I → Matrix B Q F2) (N : Matrix A Q F2) : Law ((I → Matrix R B F2) × Matrix R Q F2) :=
  law fun p : (I → Matrix R B F2) × Matrix R A F2 => (p.1, dot p.1 W + p.2 * N)

theorem withNoise_given {W : Ω → I → Matrix B Q F2} {N : Ω → Matrix A Q F2}
    (h : (ρ.bind fun ω => withNoise R (W ω) (N ω)) ∼[ε] unif _) (half : 2 * card R' ≤ card R) (pos : 0 < π) (likely : π ≤ ρ.pr E) :
    ((ρ.cond E).bind fun ω => withNoise R' (W ω) (N ω)) ∼[2 * √ε / π] unif _ := by
  obtain ⟨M, one⟩ := exists_oneToOne (n := R' ⊕ R') (m := R) (by simpa [two_mul] using half)
  let top := Mᵀ.submatrix Sum.inl id
  let bottom := Mᵀ.submatrix Sum.inr id
  have both (C : Type) (x y : Matrix R' C F2) : ∃ H : Matrix R C F2, top * H = x ∧ bottom * H = y :=
    (OneToOne.onto_left (A := Mᵀ) one (.of (Sum.elim x y))).imp fun _ e =>
      ⟨congrArg (·.submatrix Sum.inl id) e, congrArg (·.submatrix Sum.inr id) e⟩
  clear_value top bottom
  choose stack above below using both
  let split (C : Type) (p : (I → Matrix R B F2) × Matrix R C F2) :=
    ((fun i => top * p.1 i, top * p.2), (fun i => bottom * p.1 i, bottom * p.2))
  have linear (C : Type) : Affine (split C) := by unfold split; affine
  have uniform (C : Type) [Fintype C] : law (split C) = unif _ := law_onto
    (fun y => ⟨(fun i => stack _ (y.1.1 i) (y.2.1 i), stack _ y.1.2 y.2.2), by simp only [split, above, below]⟩) (linear C)
  refine Near.given (ρ := ρ) (f := fun ω => withNoise R' (W ω) (N ω))
    ((h.map _ (linear Q)).congr (each% ρ fun ω _ => ?_) ((uniform Q).trans unif_prod_unif.symm)) pos likely
  refine Eq.trans (law_congr fun p => ?_) ((law_comp (uniform A) _).trans (law_pair _ _))
  simp only [split, Matrix.mul_add, mul_dot, Matrix.mul_assoc]

/-- **Conditioning** (Lemma 7.9, for the syndrome of a uniform matrix, where no hashing is needed). -/
theorem Hard.given {W : Ω → I → Matrix B Q F2} (h : Hard R (ρ.map W) ε) (half : 2 * card R' ≤ card R) (pos : 0 < π)
    (likely : π ≤ ρ.pr E) : Hard R' ((ρ.cond E).map W) (2 * √ε / π) := by
  have plain (R : Type) [Fintype R] (ω) : withNoise R (W ω) (0 : Matrix Q Q F2) = law fun H => (H, dot H (W ω)) := by
    simp only [withNoise, Matrix.mul_zero, add_zero]
    exact law_fst fun H : I → Matrix R B F2 => (H, dot H (W ω))
  exact (withNoise_given (N := fun _ => (0 : Matrix Q Q F2)) (W := W) (Near.congr h (ρ.bind_congr (plain R) :).symm rfl)
    half pos likely).congr ((ρ.cond E).bind_congr (plain R') :) rfl

end OneHardCode
