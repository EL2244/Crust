import Toolkit.Background.Probability.Uniform
import Toolkit.Statements.CompressionLimits
/-!
# Section 9: a limit on compressing the matrix

A reduction that maps the labels `b` to `T b` must take real labels to noisy codewords, and random labels to words with a
uniform syndrome. With `r` checks, the two demands impose `n r` independent linear conditions on `A`. A small family of
codes offers too few pairs `(H, T)` with a sparse `T` to serve most matrices `A`.
-/
namespace Toolkit
noncomputable section
open Classical Law Matrix
open Fintype (card)

namespace DescriptionCount
variable {R : Type} [CommRing R] {m m' n r : ℕ}

/-- The row with the given positions and values. -/
def ofList {w : ℕ} (list : Fin w → Fin m × R) (j : Fin m) : R := ∑ a, if j = (list a).1 then (list a).2 else 0

/-- A row of weight at most `w` is determined by a list of `w` positions and values. So there are few sparse maps. -/
theorem sparse_row (pos : 1 ≤ m) (w : ℕ) (v : Fin m → R) (sparse : hammingNorm v ≤ w) :
    ∃ list : Fin w → Fin m × R, ofList list = v := by
  induction w generalizing v with
  | zero => exact ⟨Fin.elim0, funext fun j => by simp [ofList, hammingNorm_eq_zero.1 (Nat.le_zero.1 sparse)]⟩
  | succ w ih =>
    by_cases zero : v = 0
    · exact ⟨fun _ => (⟨0, pos⟩, 0), funext fun j => by simp [ofList, zero]⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 zero
    have lighter : hammingNorm (fun j => if j = i then 0 else v j) < hammingNorm v :=
      Finset.card_lt_card ⟨fun j => by simp, fun subset => by simpa using @subset i (by simpa using hi)⟩
    obtain ⟨rest, hrest⟩ := ih (fun j => if j = i then 0 else v j) (by omega)
    refine ⟨Fin.cons (i, v i) rest, funext fun j => ?_⟩
    rw [ofList, Fin.sum_univ_succ]
    show (if j = i then v i else 0) + ofList rest j = v j
    by_cases same : j = i <;> simp [hrest, same]

/-- The two demands: `T` takes the code of `A` into the code checked by `H`, and `H T` is onto. -/
def Embeds (A : Matrix (Fin m) (Fin n) R) (H : Matrix (Fin r) (Fin m') R) (T : Matrix (Fin m') (Fin m) R) : Prop :=
  H * T * A = 0 ∧ Function.Surjective (H * T).mulVec

variable [Fintype R]

/-- If `H T` is onto, then `H T A` is uniform. So one pair serves a fraction `|R| ^ -(n r)` of the matrices `A`. -/
theorem one_pair (H : Matrix (Fin r) (Fin m') R) (T : Matrix (Fin m') (Fin m) R) :
    (unif (Matrix (Fin m) (Fin n) R)).pr (Embeds · H T) ≤ ((card R : ℝ) ^ (n * r))⁻¹ := by
  by_cases onto : Function.Surjective (H * T).mulVec
  · obtain ⟨W, inverse⟩ := mulVec_surjective_iff_exists_right_inverse.1 onto
    have image := law_of_surjective (.mk' (fun A : Matrix (Fin m) (Fin n) R => H * T * A) (Matrix.mul_add _))
      fun Y => ⟨W * Y, by simp [← Matrix.mul_assoc, inverse]⟩
    refine (pr_mono _ fun _ => And.left).trans_eq ((pr_eq_of_unif image 0).trans ?_)
    simp [← Fintype.card_congr (of : (Fin r → Fin n → R) ≃ _), pow_mul]
  · rw [pr_eq_zero _ fun _ embeds => onto embeds.2]; positivity

/-- The union bound over a family of codes and over the lists that describe a sparse map. -/
theorem union_bound {ι : Type} [Fintype ι] (pos : 1 ≤ m) (H : ι → Matrix (Fin r) (Fin m') R) (w : ℕ) :
    ((unif (Matrix (Fin m) (Fin n) R)).pr fun A => ∃ i T, SparseEmbeds w A (H i) T)
      ≤ card ι * (m * card R : ℝ) ^ (w * m') / (card R : ℝ) ^ (n * r) :=
  let serves (pair : ι × (Fin m' → Fin w → Fin m × R)) (A : Matrix (Fin m) (Fin n) R) :=
    Embeds A (H pair.1) (of fun j => ofList (pair.2 j))
  calc _ ≤ (unif _).pr fun A => ∃ pair, serves pair A := pr_mono _ fun A ⟨i, T, sparse, embeds⟩ => by
        choose lists same using fun j => sparse_row pos w _ (sparse j)
        exact ⟨(i, lists), by simp only [serves, same]; exact embeds⟩
    _ ≤ _ := pr_exists_le_card_mul_const _ fun _ => one_pair _ _
    _ = _ := by simp [div_eq_mul_inv, pow_mul]

/-- The same for binary codes with descriptions of `L` bits, and a source of `2 ^ a` samples. -/
theorem in_bits {L a w s : ℕ} (hm : m = 2 ^ a) (H : (Fin L → Bool) → Matrix (Fin r) (Fin m') (ZMod 2))
    (tooFew : L + (a + 1) * (w * m') + s ≤ n * r) :
    ((unif (Matrix (Fin m) (Fin n) (ZMod 2))).pr fun A => ∃ i T, SparseEmbeds w A (H i) T) ≤ 2⁻¹ ^ s := by
  refine (union_bound (hm ▸ Nat.one_le_two_pow) H w).trans ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hm, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ, ← pow_mul, ← pow_add,
    ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) tooFew

end DescriptionCount

/-- **Theorem 9.1.** -/
theorem description_count : DescriptionCount := fun R _ _ m m' n r K w H pos => by
  simpa only [Fintype.card_fin] using DescriptionCount.union_bound (n := n) pos H w

/-- The numerical case. -/
theorem description_count_sized : DescriptionCount.Sized := fun H =>
  DescriptionCount.in_bits (a := 20) rfl H (by norm_num)

end
end Toolkit
