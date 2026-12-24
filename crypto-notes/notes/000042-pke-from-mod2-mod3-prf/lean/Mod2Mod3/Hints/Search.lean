import Mod2Mod3.Statements
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Part

/-! # Large circuits do solve the hint problem

This is a check on the definition: the hint problem is hard only because the solver is small. A solver may try all hidden
bits that begin with 1, and see whether any of them explains the first label for 1. If the first hidden bit is 0, then this
label is uniform, and the search succeeds with probability at most 1/2. -/

namespace Mod2Mod3
open Complexity Cryptography
open ThreeXors.Paper (Description hintInstance)

variable {n s : ℕ} [NeZero n]

/-- At most half of all labels come from hidden bits that begin with 1. -/
theorem pr_explained_le (label : Str n → Str n) : ((unif (Str n)).pr fun l => ∃ x, x 0 = 1 ∧ l = label x) ≤ 1 / 2 :=
  calc _ ≤ ∑ x, (unif (Str n)).pr fun l => x 0 = 1 ∧ l = label x := Law.pr_exists_le ..
    _ = (unif (Str n)).pr fun x => x 0 = 1 := by
      rw [Law.pr_eq, Law.ex_eq_sum]
      exact Finset.sum_congr rfl fun x _ => by by_cases one : x 0 = 1 <;> simp [one, pr_unif_eq]
    _ = 1 / 2 := by simpa using pr_eq_of_unif (law_apply (K := fun _ : Fin n => F2) 0) 1

/-- With probability 1/3 the solver says 0 without searching. This makes its error at most 1/3 in both cases. -/
theorem solved_by_search : ∃ A : Fin 3 → _ → F2, ∀ (g : Description n s (n * n)) x,
    2 / 3 ≤ (unif (Fin 3)).ex fun j => (law (hintInstance g x)).pr fun view => A j view = x 0 := by
  let label (g : Description n s (n * n)) (x : Str n) : Str n := fun j => g.run x (finProdFinEquiv (0, j))
  let search (view : Description n s (n * n) × (Fin n → F2 → Str n)) : F2 :=
    if ∃ x, x 0 = 1 ∧ view.2 0 1 = label view.1 x then 1 else 0
  refine ⟨![0, search, search], fun g x => ?_⟩
  rcases F2.eq_zero_or_one (x 0) with first | first
  · have uniform : (law fun z : Fin n → F2 → Str n => z 0 1) = unif (Str n) :=
      (law_comp (law_apply (K := fun _ => F2 → Str n) 0) (· 1)).trans (law_apply (K := fun _ => Str n) 1)
    have fails : 1 / 2 ≤ (unif _).pr fun z => search (hintInstance g x z) = 0 := by
      simp only [search, hintInstance, first, one_ne_zero, ite_false, one_ne_zero.ite_eq_right_iff, Law.pr_not]
      linarith [(pr_unif_comp uniform _).trans_le (pr_explained_le (label g))]
    simp [ex_unif (Fin 3), Fin.sum_univ_three, first, pr_law]
    linarith
  · have finds (z) : search (hintInstance g x z) = 1 := ite_eq_left ⟨x, first, by simp [hintInstance, first, label]⟩
    norm_num [ex_unif (Fin 3), Fin.sum_univ_three, first, pr_law, finds, Matrix.cons_val_two]

/-- Every hint problem is solved in some size. -/
theorem hint_problem_is_solvable (y : ℕ) : ∃ L, ¬HintIsHard y L := by
  obtain ⟨A, solves⟩ := solved_by_search (n := 2 ^ y) (s := (2 ^ y) ^ 3)
  obtain ⟨Z, size⟩ : ∃ Z, ∀ j, HasCirc (A j) Z := ⟨_, fun _ => .table _⟩
  refine ⟨Z + 3, fun hard => ?_⟩
  obtain ⟨g, x, fails⟩ := hard 2 A fun j => (size j).mono ((Nat.le_add_right Z 3).trans Nat.lt_two_pow_self.le)
  have small : (1 : ℝ) / 2 ^ (Z + 3) ≤ 1 / 2 ^ 3 := one_div_pow_le_one_div_pow_of_le one_le_two (Nat.le_add_left 3 Z)
  linarith [solves g x]

end Mod2Mod3
