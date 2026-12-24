import Shared.Cryptography.Definitions.Attackers
import SparseSearchToDecision.Vote

/-!
# The increments of a function of independent choices

Let `φ` be a function of `r` uniform bits. Fix the bits one at a time, and take the effect of each on the mean of `φ`,
given those before it. Up to sign, these effects are the increments of the Doob martingale of `φ`, so their squares add
up to the variance of `φ`. This is equation (8.2).
-/

noncomputable section
namespace SparseSearchToDecision.Recovery
open Complexity Cryptography Finset Function

variable {r : ℕ} (φ ψ : Str r → ℝ) (j : Fin r) (c : Str r)

/-- The first `j` choices are taken from `c`, and the others from `rest`. -/
def splice (j : ℕ) (c rest : Str r) : Str r := fun i => if i.val < j then c i else rest i

/-- The mean of `φ`, given the first `j` choices. -/
def meanGiven (j : ℕ) (c : Str r) : ℝ := (unif (Str r)).ex fun rest => φ (splice j c rest)

/-- The paper's `∂ⱼφ`: the effect of the choice `j`, given the choices before it. -/
def increment : ℝ := (unif (Str r)).ex fun rest => bitSign (rest j) * φ (splice j c rest)

/-- Averaging over the choice `j` separately. -/
theorem ex_both_choices :
    (unif (Str r)).ex φ = (unif (Str r)).ex fun c => (φ (update c j 0) + φ (update c j 1)) / 2 := by
  simpa only [unif_fun, ex_unif_F2] using Law.ex_pi_update (fun _ : Fin r => unif F2) j φ

theorem splice_update (rest : Str r) (b : F2) :
    splice j c (update rest j b) = splice (j + 1) (update c j b) rest := by
  ext i
  simp only [splice, update_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The choice `j` leads to one of two means. Their average is the mean before the choice. -/
theorem meanGiven_eq :
    meanGiven φ j c = (meanGiven φ (j + 1) (update c j 0) + meanGiven φ (j + 1) (update c j 1)) / 2 := by
  rw [meanGiven, ex_both_choices _ j]
  simp only [splice_update, Law.ex_div_const, Law.ex_add, meanGiven]

/-- Half their difference is the increment. -/
theorem increment_eq :
    increment φ j c = (meanGiven φ (j + 1) (update c j 0) - meanGiven φ (j + 1) (update c j 1)) / 2 := by
  rw [increment, ex_both_choices _ j]
  simp only [splice_update, update_self, bitSign_zero, bitSign_one, one_mul, neg_mul, ← sub_eq_add_neg,
    Law.ex_div_const, Law.ex_sub, meanGiven]

/-- **Equation (8.2).** The squares of the increments add up to the variance. -/
theorem sum_increment_sq : ∑ j, ((unif (Str r)).ex fun c => increment φ j c ^ 2) = (unif (Str r)).variance φ := by
  let moment (j : ℕ) := (unif (Str r)).ex fun c => meanGiven φ j c ^ 2
  have pythagoras (j : Fin r) : ((unif (Str r)).ex fun c => increment φ j c ^ 2) = moment (j + 1) - moment j := by
    unfold moment
    rw [ex_both_choices (fun c => meanGiven φ (j + 1) c ^ 2) j, ← Law.ex_sub]
    refine Law.ex_congr _ fun c => ?_
    rw [increment_eq, meanGiven_eq φ j c]
    ring
  calc _ = ∑ j : Fin r, (moment (j + 1) - moment j) := sum_congr rfl fun j _ => pythagoras j
    _ = moment r - moment 0 := by
        rw [Fin.sum_univ_eq_sum_range fun j => moment (j + 1) - moment j, sum_range_sub]
    _ = _ := by
        have all_fixed (c rest : Str r) : splice r c rest = c := funext fun i => ite_eq_left i.isLt
        have none_fixed (c rest : Str r) : splice 0 c rest = rest := funext fun i => ite_eq_right (Nat.not_lt_zero _)
        simp only [moment, meanGiven, all_fixed, none_fixed, Law.ex_const, Law.variance_eq]

theorem increment_sub : increment (fun c => φ c - ψ c) j c = increment φ j c - increment ψ j c := by
  simp only [increment, mul_sub, Law.ex_sub]

theorem abs_increment_le (bounded : ∀ c, |φ c| ≤ 1) : |increment φ j c| ≤ 1 :=
  Law.abs_ex_le_const _ fun rest => by simpa [abs_mul] using bounded _

/-- Exchanging the two outcomes of a choice reverses its effect. -/
theorem increment_flip : increment (fun c => φ (c + Pi.single j 1)) j c = -increment φ j c := by
  rw [increment, increment, ← Law.ex_neg,
    ← ex_unif_comp (law_add_right (Pi.single j 1)) fun rest : Str r => -(bitSign (rest j) * φ (splice j c rest))]
  refine Law.ex_congr _ fun rest => ?_
  have flipped : splice j c (rest + Pi.single j 1) = splice j c rest + Pi.single j 1 := by
    ext i
    by_cases same : i = j <;> simp [splice, same]
  simp [flipped, bitSign_add]

/-- To measure an increment, make the remaining choices at random and run `A` once. -/
def measureIncrement (A : Str r → Law F2) (j : Fin r) (c : Str r) : Law F2 :=
  (unif (Str r)).bind fun rest => (A (splice j c rest)).map (· + rest j)

theorem meanSign_measureIncrement (A : Str r → Law F2) (j : Fin r) (c : Str r) :
    meanSign (measureIncrement A j c) = increment (fun c => meanSign (A c)) j c := by
  simp only [measureIncrement, increment, meanSign_bind, meanSign_map_add]

end SparseSearchToDecision.Recovery
