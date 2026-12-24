import AlekhnovichSize.Definitions
import AlekhnovichSize.Background.Circuits
import AlekhnovichSize.Background.Sparse
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.Determinant
import Shared.LinearAlgebra.Logb

/-!
# Hard decoding problems have many errors

This is the textbook limit on the security of decoding, from one iteration of Prange's algorithm (1962). The first `r` columns of
the matrix are independent with probability at least `1/4`. In that case the error is determined, by linear algebra, once its other
bits have been guessed. So if decoding is hard, those bits must be hard to guess.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Cryptography.Noise Finset Matrix Real

variable {n m r t : ℕ} {lam s s' ε : ℝ}

/-- If decoding is hard, then no value of the last `m` bits of the error is likely. -/
theorem pr_tail_eq_le {χ : Law (Str (r + m))} (hard : Unpredictable (syndromeDecoding r χ) (30 * (r + m) ^ 5) ε) (x : Str m) :
    χ.pr (· ∘ Fin.natAdd r = x) ≤ 4 * ε := by
  let solve (p : Matrix (Fin r) (Fin (r + m)) F2 × Str r) : Str (r + m) := Fin.append
    (generalizedInverse (p.1.submatrix id (Fin.castAdd m)) *ᵥ (p.2 + p.1.submatrix id (Fin.natAdd r) *ᵥ x)) x
  have small : HasCirc solve (30 * ((r + m) ^ 5 + 0)) := by unfold solve; circuit
  have right (H e) (hH : IsUnit (H.submatrix id (Fin.castAdd m))) (he : e ∘ Fin.natAdd r = x) : solve (H, H *ᵥ e) = e := by
    have split : H *ᵥ e = H.submatrix id (Fin.castAdd m) *ᵥ (e ∘ Fin.castAdd m) + H.submatrix id (Fin.natAdd r) *ᵥ x := by
      ext i
      simp [← he, mulVec, dotProduct, Fin.sum_univ_add]
    simp only [solve, split, add_add_cancel_right]
    rw [generalizedInverse_mulVec fun s hs => mulVec_injective_iff_isUnit.2 hH (by simpa using hs), ← he]
    exact Fin.append_castAdd_natAdd
  have independent : 1 / 4 < (unif (Matrix (Fin r) (Fin (r + m)) F2)).pr fun H => IsUnit (H.submatrix id (Fin.castAdd m)) := by
    rw [pr_unif_comp (Noise.law_submatrix Function.injective_id (Fin.castAdd_injective r m))]
    exact quarter_lt_pr_isUnit
  have := (Law.pr_prod_and _ χ (fun H => IsUnit (submatrix H id (Fin.castAdd m))) (· ∘ Fin.natAdd r = x)).ge.trans
    ((Law.pr_mono ((unif _).prod χ) fun p h => right p.1 p.2 (And.left h) h.2).trans (hard solve small))
  nlinarith [χ.pr_nonneg (· ∘ Fin.natAdd r = x)]

/-- The parameters of `SD(n, r, t)` leave Prange's algorithm a chance of at most `2^(-s)`: the code has dimension at least `s`, and
inequality (A.3) holds. -/
structure ResistsPrange (n r t : ℕ) (s : ℝ) : Prop where
  dimension : s ≤ n - r
  weight : t < r → s ≤ t * logb 2 ((n - t) / (r - t))

theorem ResistsPrange.mono (h : ResistsPrange n r t s) (le : s' ≤ s) : ResistsPrange n r t s' :=
  ⟨le.trans h.1, fun lt => le.trans (h.2 lt)⟩

/-- A decoding problem with `λ` bits of security resists Prange's algorithm with the exponent `λ - O(lg n)`. -/
theorem resistsPrange (hard : BitSecure lam (Unpredictable (SD n r t))) (pos : 0 < n) (le : r ≤ n) :
    ResistsPrange n r t (lam - logb 2 (120 * n ^ 5)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  have pos' : (0 : ℝ) < (r + m : ℕ) := by exact_mod_cast pos
  generalize hs : lam - logb 2 (120 * (r + m : ℕ) ^ 5) = s
  have unlikely (x : Str m) : (fixedWeight (r + m) t).pr (· ∘ Fin.natAdd r = x) ≤ (2 ^ s)⁻¹ := by
    refine (pr_tail_eq_le (hard _ (Nat.mul_pos (by omega) (Nat.pow_pos pos))) x).trans_eq ?_
    rw [← hs, rpow_sub two_pos, two_rpow_logb (by positivity), inv_div]
    push_cast
    ring
  have exponent {y : ℝ} (hy : 0 < y) (h : y⁻¹ ≤ (2 ^ s)⁻¹) : s ≤ logb 2 y :=
    (le_logb_iff_rpow_le one_lt_two hy).2 ((inv_le_inv₀ hy (by positivity)).1 h)
  refine ⟨?_, fun lt => ?_⟩
  · -- Some value of the last `m` bits has probability at least `2^(-m)`.
    have total := ((fixedWeight (r + m) t).map (· ∘ Fin.natAdd r)).sum_mass.ge.trans (sum_le_sum fun x _ => unlikely x)
    have := exponent (y := 2 ^ m) (by positivity) (by rw [inv_le_iff_one_le_mul₀' (by positivity)]; simpa using total)
    simpa [logb_two_two_pow] using this
  · -- They are zero if all errors fall in the first `r` positions.
    have hr : (0 : ℝ) < r - t := sub_pos.2 (by exact_mod_cast lt)
    have hn : (0 : ℝ) < (r + m : ℕ) - t := sub_pos.2 (by exact_mod_cast lt.trans_le le)
    rw [← logb_pow]
    refine exponent (by positivity) (le_trans ?_ (unlikely 0))
    rw [← inv_pow, inv_div]
    have inside := pr_fixedWeight_inside (lt.le.trans le) (univ.image (Fin.castAdd m : Fin r → _))
    rw [card_image_of_injective _ (Fin.castAdd_injective r m), card_univ, Fintype.card_fin] at inside
    refine (ratio_pow_le_choose_div_choose lt le).trans (inside.ge.trans (Law.pr_mono _ fun e he => funext fun i => ?_))
    by_contra one
    obtain ⟨j, -, hj⟩ := mem_image.1 (he (Cube.mem_ones.2 (F2.eq_one_of_ne_zero one)))
    have : j.val = r + i.val := congrArg Fin.val hj
    omega

end AlekhnovichSize
