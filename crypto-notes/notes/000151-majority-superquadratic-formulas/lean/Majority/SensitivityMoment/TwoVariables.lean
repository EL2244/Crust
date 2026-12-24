import Majority.Statements.MonotoneFormulas
import Majority.Background.MonotoneSize

/-!
# What two variables allow

The XOR of two variables has sensitivity 2 everywhere and four leaves. Their AND has the sensitivities 2, 1, 1, 0 and
two leaves.
-/

namespace Majority
open Finset Real

/-- The score of a function of two variables, from its sensitivities at the four corners. -/
private theorem score_square (q : ℝ) (f : BoolFn (Fin 2)) (s : List ℕ) (h : univ.val.map (sensitivity f) = s) :
    score q f = (s.map fun k : ℕ => (k : ℝ) ^ q).sum / 4 := by
  have := congrArg (fun s : Multiset ℕ => (s.map fun k : ℕ => (k : ℝ) ^ q).sum) h
  rw [Multiset.map_map] at this
  rw [score, ex_unif]
  exact congrArg₂ _ this (by norm_num)

theorem two_variables_limit_the_exponent : TwoVariablesLimitTheExponent := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have size := isMeasure_L.xor_le (fun x : Fin 2 → Bool => x 0) fun x => x 1
    have leaf (i : Fin 2) : (L (fun x => x i) : ℝ) ≤ 1 := by exact_mod_cast L_variable i
    have large : (2 : ℝ) ^ (2 : ℝ) < 2 ^ q := rpow_lt_rpow_of_exponent_lt one_lt_two hq
    rw [score_square q _ [2, 2, 2, 2] (by decide +kernel)]
    norm_num at large ⊢
    linarith [leaf 0, leaf 1]
  · have size : Lmon (fun x : Fin 2 → Bool => x 0 && x 1) ≤ 2 :=
      Nat.sInf_le ⟨.and (.lit 0 true) (.lit 1 true), ⟨rfl, rfl⟩, funext fun x => by simp [Complexity.DeMorganFormula.eval], rfl⟩
    have large : 6 < (2 : ℝ) ^ q := (logb_lt_iff_lt_rpow one_lt_two (by norm_num)).1 hq
    rw [score_square q _ [2, 1, 1, 0] (by decide +kernel)]
    refine (Nat.cast_le.2 size).trans_lt ?_
    norm_num
    linarith [rpow_nonneg le_rfl q]

end Majority
