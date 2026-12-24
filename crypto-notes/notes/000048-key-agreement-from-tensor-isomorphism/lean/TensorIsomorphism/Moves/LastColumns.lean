import TensorIsomorphism.Moves.Feasible

/-!
# A uniform invertible matrix with given last columns

The preimage sampler of Row, Col and Variable has to draw such a matrix. It draws any invertible matrix and corrects it.
-/

noncomputable section
namespace TensorIsomorphism.Grow
open Complexity Cryptography Matrix

variable {F : GF} {k b : ℕ}

def lastColumns (R : GLn F (k + b)) : Mat F (k + b) b := of fun i j => R.val i (Fin.natAdd k j)

theorem lastColumns_mul (A R : GLn F (k + b)) : lastColumns (A * R) = A.val * lastColumns R := rfl

theorem rank_lastColumns (R : GLn F (k + b)) : (lastColumns R).rank = b := by
  refine (rank_eq_card_width_iff_exists_left_inverse.2 ⟨of fun i => R⁻¹.val (Fin.natAdd k i), ?_⟩).trans
    (Fintype.card_fin b)
  ext i j
  exact (congrFun (congrFun R.inv_mul (Fin.natAdd k i)) (Fin.natAdd k j)).trans
    (by simp [Matrix.one_apply, Fin.ext_iff])

/-- Puts `k` more columns before `B`, from the kernel of a left inverse of `B`. -/
def completion (B : Mat F (k + b) b) : Mat F (k + b) (k + b) :=
  of fun i => Fin.append (fun j => orthogonalTo (fun r c => genInverse B r c) k j i) fun j => B i j

theorem isUnit_completion {B : Mat F (k + b) b} (full : B.rank = b) : IsUnit (completion B) := by
  obtain ⟨A, left⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (full.trans (Fintype.card_fin b).symm)
  have inverse : genInverse B * B = 1 := by
    simpa only [← Matrix.mul_assoc, left, Matrix.one_mul] using congrArg (A * ·) (mul_genInverse_mul B)
  have kernel := orthogonalTo_mulVec (fun r c => genInverse B r c) k
  have onto := orthogonalTo_mul_genInverse (r := k) (fun r c => genInverse B r c) (by omega)
  unfold completion
  generalize orthogonalTo (fun r c => genInverse B r c) k = U at kernel onto
  refine (rank_eq_card_iff_isUnit ..).1 (rank_eq_card_width_iff.2 fun v zero => ?_)
  let s (j : Fin k) := v (Fin.castAdd b j)
  let t (j : Fin b) := v (Fin.natAdd k j)
  have sum : s ᵥ* U + B *ᵥ t = 0 := by
    rw [← zero]
    funext i
    simp [mulVec, vecMul, dotProduct, Fin.sum_univ_add, s, t, mul_comm]
  have killed : genInverse B *ᵥ (s ᵥ* U) = 0 := funext fun r =>
    (dotProduct_comm ..).trans ((dotProduct_mulVec ..).symm.trans ((congrArg _ (kernel r)).trans (dotProduct_zero s)))
  have second : t = 0 := by
    simpa only [mulVec_add, killed, mulVec_mulVec, inverse, one_mulVec, zero_add, mulVec_zero] using
      congrArg (genInverse B *ᵥ ·) sum
  have first : s = 0 := by
    simpa only [second, mulVec_zero, add_zero, vecMul_vecMul, onto, vecMul_one, zero_vecMul] using
      congrArg (· ᵥ* genInverse U) sum
  exact funext (Fin.addCases (congrFun first) (congrFun second))

def complete (B : Mat F (k + b) b) : GLn F (k + b) := toUnit (completion B)

theorem lastColumns_complete {B : Mat F (k + b) b} (full : B.rank = b) : lastColumns (complete B) = B := by
  ext i j
  rw [lastColumns, complete, val_toUnit (isUnit_completion full)]
  simp [completion]

/-- Changes `R` so that its last columns become `B`. -/
def withColumns (R : GLn F (k + b)) (B : Mat F (k + b) b) : GLn F (k + b) :=
  complete B * (complete (lastColumns R))⁻¹ * R

theorem lastColumns_withColumns (R : GLn F (k + b)) {B : Mat F (k + b) b} (full : B.rank = b) :
    lastColumns (withColumns R B) = B :=
  calc lastColumns (withColumns R B)
    _ = lastColumns (complete B * (complete (lastColumns R))⁻¹ * complete (lastColumns R)) := by
      rw [withColumns, lastColumns_mul, lastColumns_mul _ (complete _), lastColumns_complete (rank_lastColumns R)]
    _ = B := by rw [inv_mul_cancel_right, lastColumns_complete full]

/-- A uniform `B` nearly always has full rank, and then this gives a uniform invertible matrix with last columns `B`. -/
theorem close_withColumns :
    Close (1 / F.q ^ k) ((unif (Mat F (k + b) b)).bind fun B => law fun R => (withColumns R B, B))
      (law fun R => (R, lastColumns R)) := by
  have : Nonempty {B : Mat F (k + b) b // B.rank = b} := ⟨⟨_, rank_lastColumns 1⟩⟩
  have rare : ((unif (Mat F (k + b) b)).pr fun B => ¬B.rank = b) ≤ 1 / F.q ^ k := by
    have bound := pr_rank_ne_card_width_le (m := Fin (k + b)) (n := Fin b) (K := F)
    simp only [Fintype.card_fin, GF.card] at bound
    rwa [pow_add, div_mul_cancel_right₀ (pow_pos F.cast_pos b).ne', ← one_div] at bound
  have onFullRank := Move.law_put (fun R => (⟨_, rank_lastColumns R⟩ : {B : Mat F (k + b) b // B.rank = b}))
    (fun R B => withColumns R B.val) (fun R B => Subtype.ext (lastColumns_withColumns R B.2)) fun R B => by
      rw [withColumns, lastColumns_withColumns R B.2]
      simp [withColumns, mul_assoc]
  have close := ((close_cond (unif (Mat F (k + b) b)) (·.rank = b)).mono rare).bind_left fun B => law fun R =>
    (withColumns R B, B)
  rw [unif_cond_eq_law] at close
  exact (close.trans (.of_eq (congrArg (Law.map · (Prod.map id Subtype.val)) onFullRank :) le_rfl)).mono (add_zero _).le

@[ptime] theorem ptime_withColumns {α : Type} {e : α → Tree} {F : α → GF} {k b : α → ℕ}
    {R : ∀ a, GLn (F a) (k a + b a)} {B : ∀ a, Mat (F a) (k a + b a) (b a)}
    (hF : PTime e F) (hk : PTime e k) (hb : PTime e b) (hR : PTime e R) (hB : PTime e B) :
    PTime e fun a => withColumns (R a) (B a) := by
  have size : PTime e fun a => k a + b a := by polytime
  have beside {U : ∀ a, Mat (F a) (k a) (k a + b a)} {B : ∀ a, Mat (F a) (k a + b a) (b a)} (hU : PTime e U)
      (hB : PTime e B) : PTime e fun a => of fun i => Fin.append (fun j => U a j i) fun j => B a i j := by polytime
  have completes {B : ∀ a, Mat (F a) (k a + b a) (b a)} (hB : PTime e B) : PTime e fun a => complete (B a) :=
    have kernel := ptime_orthogonalTo hF size hk (PTime.genInverse (pField_field hF) (.fin hb) hB).rows
    have h : PTime e fun a => completion (B a) := beside kernel hB
    ptime_toUnit h (.isUnitMatrix (pField_field hF) h) (by polytime)
  have new := completes hB
  have old := completes (B := fun a => lastColumns (R a)) (by unfold lastColumns; polytime)
  exact show PTime e fun a => (complete (B a)).val * (complete (lastColumns (R a)))⁻¹.val * (R a).val by polytime

end TensorIsomorphism.Grow
