import BeyondAlekhnovich.UniformNoise.Border
import BeyondAlekhnovich.Conventions.Cosets
import Shared.LinearAlgebra.Rank
import Shared.Algebra.Counting.RandomMatrix

/-!
# Making the border uniform

Take noise that is uniform inside some border, and multiply all members by a uniform wide matrix on the left and a
uniform tall one on the right. The result is uniform inside a uniformly random border, whose arms are the two ranks of
the old one.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

variable {J N N' u v u' v' : ℕ}

/-- The rows of `A` are independent, and so are the columns of `B`. -/
def FullRank {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) F2) (B : Matrix (Fin c) (Fin d) F2) : Prop :=
  (∃ A' : Matrix (Fin b) (Fin a) F2, A * A' = 1) ∧ ∃ B' : Matrix (Fin d) (Fin c) F2, B' * B = 1

/-- The families that lie inside the border `P`. -/
def insideBorder (J : ℕ) (P : Arms N u v) : Submodule F2 (Fin J → Mat N) := LinearMap.range (borderProduct P)

theorem insideBorder_mono {P : Arms N u v} {P' : Arms N u' v'} (X : Matrix (Fin u) (Fin u') F2)
    (Y : Matrix (Fin v') (Fin v) F2) (left : P'.1 = P.1 * X) (right : P'.2 = Y * P.2) :
    insideBorder J P' ≤ insideBorder J P := by
  rintro _ ⟨Q, rfl⟩
  exact ⟨(fun j => X * Q.1 j, fun j => Q.2 j * Y), funext fun j => by
    simp only [borderProduct_apply, left, right, Matrix.mul_assoc]⟩

/-- Every border is given by factors of full rank. -/
theorem exists_fullRank_arms (P : Arms N u v) :
    ∃ u' ≤ u, ∃ v' ≤ v, ∃ P' : Arms N u' v', FullRank P'.2 P'.1 ∧ insideBorder J P = insideBorder J P' := by
  obtain ⟨P₁, X, left, hP₁, hX⟩ := Matrix.exists_rank_factorization (A := P.1) rfl
  obtain ⟨Y, P₂, right, hY, hP₂⟩ := Matrix.exists_rank_factorization (A := P.2) rfl
  obtain ⟨X', hX⟩ := Matrix.rank_eq_card_height_iff_exists_right_inverse.1 (hX.trans (Fintype.card_fin _).symm)
  obtain ⟨Y', hY⟩ := Matrix.rank_eq_card_width_iff_exists_left_inverse.1 (hY.trans (Fintype.card_fin _).symm)
  exact ⟨_, P.1.rank_le_width, _, P.2.rank_le_height, (P₁, P₂),
    ⟨Matrix.rank_eq_card_height_iff_exists_right_inverse.1 (hP₂.trans (Fintype.card_fin _).symm),
      Matrix.rank_eq_card_width_iff_exists_left_inverse.1 (hP₁.trans (Fintype.card_fin _).symm)⟩,
    le_antisymm (insideBorder_mono X Y left right) (insideBorder_mono X' Y'
      ((congrArg (· * X') left).trans (by rw [Matrix.mul_assoc, hX, Matrix.mul_one])).symm
      ((congrArg (Y' * ·) right).trans (by rw [← Matrix.mul_assoc, hY, Matrix.one_mul])).symm)⟩

/-- A wide matrix and a tall one. -/
abbrev Compressor (N N' : ℕ) : Type := Matrix (Fin N) (Fin N') F2 × Matrix (Fin N') (Fin N) F2

/-- Multiplying all members on both sides. -/
def compress (M : Compressor N N') : (Fin J → Mat N') →ₗ[F2] Fin J → Mat N :=
  F2.linearMap <| .mk' (fun E j => M.1 * E j * M.2) fun _ _ => funext fun _ => by
    simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul]

theorem compress_apply (M : Compressor N N') (E : Fin J → Mat N') (j : Fin J) : compress M E j = M.1 * E j * M.2 := rfl

theorem compress_surjective {M : Compressor N N'} (h : FullRank M.1 M.2) : Function.Surjective (compress (J := J) M) := by
  obtain ⟨⟨A, hA⟩, B, hB⟩ := h
  refine fun E => ⟨fun j => A * (E j * B), funext fun j => ?_⟩
  rw [compress_apply, ← Matrix.mul_assoc M.1, hA, Matrix.one_mul, Matrix.mul_assoc, hB, Matrix.mul_one]

/-- Noise that is uniform inside a border is mapped to noise that is uniform inside the image of that border. -/
theorem map_compress {M : Compressor N N'} (h : FullRank M.1 M.2) (P : Arms N' u v) :
    (uniformCoset (insideBorder J P) 0).map (compress M) =
      law fun Q : Filling J N u v => borderProduct (M.1 * P.1, P.2 * M.2) Q := by
  obtain ⟨⟨A, hA⟩, B, hB⟩ := h
  have filling : (law fun Q : Filling J N' u v => (fun j => Q.1 j * M.2, fun j => M.1 * Q.2 j)) = unif (Filling J N u v) :=
    law_of_surjective (.mk' (fun Q : Filling J N' u v => ((fun j => Q.1 j * M.2, fun j => M.1 * Q.2 j) : Filling J N u v))
        fun _ _ => Prod.ext (funext fun _ => Matrix.add_mul ..) (funext fun _ => Matrix.mul_add ..))
      fun Q => ⟨(fun j => Q.1 j * B, fun j => A * Q.2 j), Prod.ext
        (funext fun j => show Q.1 j * B * M.2 = _ by rw [Matrix.mul_assoc, hB, Matrix.mul_one])
        (funext fun j => show M.1 * (A * Q.2 j) = _ by rw [← Matrix.mul_assoc, hA, Matrix.one_mul])⟩
  rw [insideBorder, ← law_eq_uniformCoset, law_map, ← law_comp filling]
  exact law_congr fun Q => funext fun j => by
    simp only [add_zero, compress_apply, borderProduct_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- The image of a border of full rank is uniform. -/
theorem law_compress_arms {P : Arms N' u v} (h : FullRank P.2 P.1) :
    (law fun M : Compressor N N' => (M.1 * P.1, P.2 * M.2)) = unif (Arms N u v) := by
  obtain ⟨⟨A, hA⟩, B, hB⟩ := h
  exact law_of_surjective (.mk' (fun M : Compressor N N' => ((M.1 * P.1, P.2 * M.2) : Arms N u v))
      fun _ _ => Prod.ext (Matrix.add_mul ..) (Matrix.mul_add ..))
    fun P' => ⟨(P'.1 * B, A * P'.2), Prod.ext (show P'.1 * B * P.1 = _ by rw [Matrix.mul_assoc, hB, Matrix.mul_one])
      (show P.2 * (A * P'.2) = _ by rw [← Matrix.mul_assoc, hA, Matrix.one_mul])⟩

/-- If the size drops by `n`, the two uniform matrices have full rank except with probability `2 / 2 ^ n`. -/
theorem pr_not_fullRank {n : ℕ} (gap : N + n ≤ N') :
    ((unif (Compressor N N')).pr fun M => ¬FullRank M.1 M.2) ≤ 1 / 2 ^ n + 1 / 2 ^ n := by
  have small : (Fintype.card F2 : ℝ) ^ Fintype.card (Fin N) / (Fintype.card F2 : ℝ) ^ Fintype.card (Fin N') ≤ 1 / 2 ^ n := by
    simp only [ZMod.card, Fintype.card_fin, Nat.cast_ofNat]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) gap
  refine (Law.pr_le_add _ (F := fun M : Compressor N N' => M.1.rank ≠ Fintype.card (Fin N))
    (G := fun M : Compressor N N' => M.2.rank ≠ Fintype.card (Fin N)) fun M h => not_and_or.1 fun full => h
      ⟨Matrix.rank_eq_card_height_iff_exists_right_inverse.1 full.1,
        Matrix.rank_eq_card_width_iff_exists_left_inverse.1 full.2⟩).trans (add_le_add ?_ ?_)
  · exact (pr_unif_fst fun A : Matrix (Fin N) (Fin N') F2 => A.rank ≠ Fintype.card (Fin N)).trans_le
      (Matrix.pr_rank_ne_card_height_le.trans small)
  · exact (pr_unif_snd fun A : Matrix (Fin N') (Fin N) F2 => A.rank ≠ Fintype.card (Fin N)).trans_le
      (Matrix.pr_rank_ne_card_width_le.trans small)

/-- **One random compression makes every border uniform,** up to a negligible statistical distance. -/
theorem exists_compression {n : ℕ} (hn : 2 ≤ n) (gap : N + n ≤ N') (J w : ℕ) : ∃ σ : Law (Compressor N N'),
    (∀ M ∈ σ.support, Function.Surjective (compress (J := J) M)) ∧ ∀ P : Arms N' w w, ∃ u ≤ w, ∃ v ≤ w,
      Close (1 / 2 ^ n + 1 / 2 ^ n) (σ.bind fun M => (uniformCoset (insideBorder J P) 0).map (compress M))
        (uniformBorder J N u v) := by
  have rare := pr_not_fullRank gap
  have possible : 0 < (unif (Compressor N N')).pr fun M => FullRank M.1 M.2 := by
    have : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hn)
    have quarter : (1 : ℝ) / 2 ^ 2 = 1 / 4 := by norm_num
    rw [Law.pr_not] at rare
    linarith
  refine ⟨_, fun M hM => compress_surjective ((Law.mem_support_cond possible).1 hM).2, fun P => ?_⟩
  obtain ⟨u, hu, v, hv, P', full, same⟩ := exists_fullRank_arms (J := J) P
  refine ⟨u, hu, v, hv, ?_⟩
  rw [same, Law.bind_congr_support _ fun M hM => map_compress ((Law.mem_support_cond possible).1 hM).2 P',
    uniformBorder_eq_bind, ← law_compress_arms full, law_bind]
  exact ((close_cond _ _).mono rare).symm.bind_left _

end BeyondAlekhnovich
