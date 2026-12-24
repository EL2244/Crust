import Shared.Algebra.Counting.RandomMatrix
import Shared.Complexity.Definitions.Bits
import Shared.LinearAlgebra.Rank
import Shared.Probability.Basic

/-!
# Uniform matrices of bits
-/

namespace CipherToDecoding
open Complexity Finset Matrix

variable {R R' C : Type} [Fintype R] [Fintype R'] [Fintype C]

/-- A wide uniform matrix is nearly always surjective. -/
theorem pr_not_surjective : ((unif (Matrix R R' F2)).pr fun A => ¬Function.Surjective A.mulVec) ≤
    2 ^ Fintype.card R / 2 ^ Fintype.card R' := by
  classical
  simpa only [Ne, Matrix.rank_eq_card_height_iff_surjective, ZMod.card, Nat.cast_ofNat]
    using pr_rank_ne_card_height_le (m := R) (n := R') (K := F2)

/-- A surjective matrix takes uniform matrices to uniform matrices. -/
theorem law_mul_of_surjective {A : Matrix R R' F2} (h : Function.Surjective A.mulVec) :
    (law fun Y : Matrix R' C F2 => A * Y) = unif _ :=
  law_of_surjective (AddMonoidHom.mk' (fun Y : Matrix R' C F2 => A * Y) (Matrix.mul_add A)) fun Z => by
    choose v hv using fun c => h fun r => Z r c
    exact ⟨.of fun r c => v c r, Matrix.ext fun r c => congrFun (hv c) r⟩

/-- An event on uniform invertible matrices has at most four times its probability on uniform square matrices, since more than a quarter of all square matrices are invertible. -/
theorem pr_invertible_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F2 → Prop) :
    ((unif (GL ι F2)).pr fun L => A L.val) ≤ 4 * (unif _).pr A := by
  classical
  have quarter := quarter_lt_pr_isUnit (n := ι) (K := F2)
  have some : (univ.filter (IsUnit (M := Matrix ι ι F2))).Nonempty := ⟨1, mem_filter.2 ⟨mem_univ _, isUnit_one⟩⟩
  rw [← pr_law Units.val A, law_eq_unifOn_of_injective (fun _ _ => Units.ext) some
    fun _ => mem_filter.trans (and_iff_right (mem_univ _)), ← unif_cond]
  refine (Law.pr_cond_le (by linarith) A).trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [Law.pr_nonneg (unif _) A]

end CipherToDecoding
