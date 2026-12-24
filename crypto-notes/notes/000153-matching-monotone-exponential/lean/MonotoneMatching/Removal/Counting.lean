import Shared.Probability.Basic
import Shared.Probability.Fourier.EfronStein

/-!
# The removal lemma of Section 2.5

This is the removal lemma as the paper first explains it, for tables with uniform entries and by counting. The lower bound
uses the version with relative entropy instead, which covers both kinds of table. The conclusion here is stronger, since it
holds for all positions and not only for most.

It plays no part that the true entries lie in different tables. So an input is just a family of entries, indexed by `E`, and the
positions are any `v` elements of `E`.
-/

noncomputable section

namespace MonotoneMatching

open Finset
open scoped symmDiff

variable {E Λ : Type} [Fintype E] [DecidableEq E] [Fintype Λ] [Nonempty Λ]

/-- Among the inputs that agree with `X` on the entries in `S`, the fraction that lie in `A`. -/
def fraction (A : Finset (E → Λ)) (S : Finset E) (X : E → Λ) : ℝ := (unif (E → Λ)).pr fun Y => S.piecewise X Y ∈ A

namespace Removal

theorem ex_mix (S : Finset E) (f : (E → Λ) → ℝ) :
    ((unif (E → Λ)).ex fun X => (unif (E → Λ)).ex fun Y => f (S.piecewise X Y)) = (unif (E → Λ)).ex f := by
  rw [unif_pi]
  exact EfronStein.ex_condEx _ f S

theorem ex_fraction (A : Finset (E → Λ)) (S : Finset E) : (unif (E → Λ)).ex (fraction A S) = (unif (E → Λ)).pr (· ∈ A) :=
  open Classical in ex_mix S fun X => @ite _ (X ∈ A) (propDecidable _) 1 0

theorem fraction_congr (A : Finset (E → Λ)) {S : Finset E} {X X' : E → Λ} (agree : ∀ e ∈ S, X e = X' e) :
    fraction A S X = fraction A S X' := by
  simp only [fraction, S.piecewise_congr agree fun _ _ => rfl]

/-! ## What to delete -/

/-- The measure that may still be deleted while it is thin for `S`: a fraction `t` of each class of inputs that agree on `S`. -/
def budget (t : ℝ) (A : Finset (E → Λ)) (S : Finset E) : ℝ := (unif (E → Λ)).ex fun X => min t (fraction A S X)

/-- An input that is deleted while it is thin for `S` is paid for from the budget of `S`. -/
theorem budget_erase [DecidableEq Λ] (t : ℝ) {A : Finset (E → Λ)} {X : E → Λ} (hX : X ∈ A) (S : Finset E) :
    budget t (A.erase X) S + (if fraction A S X < t then 1 else 0) * (unif (E → Λ)).pr (· ∈ ({X} : Finset _)) ≤ budget t A S := by
  rw [← ex_fraction {X} S, ← Law.ex_const_mul, budget, ← Law.ex_add]
  refine Law.ex_mono _ fun Z => ?_
  have split : fraction A S Z = fraction (A.erase X) S Z + fraction {X} S Z :=
    (Law.pr_congr _ fun _ => by grind).trans (Law.pr_or_of_disjoint _ fun _ => by grind)
  have nonneg : 0 ≤ fraction {X} S Z := Law.pr_nonneg _ _
  obtain other | pos := nonneg.eq_or_lt
  · simp [split, ← other]
  obtain ⟨Y, mixed⟩ := Law.exists_of_pr_pos _ pos
  have same : fraction A S X = fraction A S Z := fraction_congr A fun e he => by simp [← mem_singleton.1 mixed, he]
  split_ifs with thin
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), one_mul, split]
  · simpa only [zero_mul, add_zero] using min_le_min_left t (by linarith)

/-- One can delete a measure `t / c`, so that no remaining input is thin for more than a fraction `c` of the sets `S`. -/
theorem exists_seldom_thin [DecidableEq Λ] (A : Finset (E → Λ)) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    ∃ A' ⊆ A, c * (unif (E → Λ)).pr (· ∈ A \ A') ≤ t ∧ ∀ X ∈ A', ((unif (Finset E)).pr fun S => fraction A' S X < t) ≤ c := by
  -- Keep the subset for which the mean budget is smallest in comparison with the measure.
  obtain ⟨A', subset, best⟩ := A.powerset.exists_min_image
    (fun A' => (unif (Finset E)).ex (budget t A') - c * (unif (E → Λ)).pr (· ∈ A')) ⟨A, mem_powerset_self A⟩
  rw [mem_powerset] at subset
  refine ⟨A', subset, ?_, fun X hX => ?_⟩
  · have deleted : (unif (E → Λ)).pr (· ∈ A \ A') = (unif (E → Λ)).pr (· ∈ A) - (unif (E → Λ)).pr (· ∈ A') := by
      rw [Law.pr_mem, Law.pr_mem, Law.pr_mem, ← sum_sdiff subset, add_sub_cancel_right]
    have before : (unif (Finset E)).ex (budget t A) ≤ t := Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => min_le_left _ _
    have after : 0 ≤ (unif (Finset E)).ex (budget t A') :=
      Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => le_min ht (Law.pr_nonneg _ _)
    rw [deleted]
    linarith [best A (mem_powerset_self A)]
  · have paid := (unif (Finset E)).ex_mono (budget_erase t hX)
    rw [Law.ex_add, Law.ex_mul_const, ← Law.pr_eq] at paid
    have rest : (unif (E → Λ)).pr (· ∈ A') = (unif (E → Λ)).pr (· ∈ A'.erase X) + (unif (E → Λ)).pr (· ∈ ({X} : Finset _)) := by
      rw [Law.pr_mem, Law.pr_mem, Law.pr_mem, sum_singleton, sum_erase_add _ _ hX]
    have worse := best (A'.erase X) (mem_powerset.2 ((erase_subset _ _).trans subset))
    rw [rest] at worse
    exact le_of_mul_le_mul_right (by linarith) (pr_unif_pos ⟨X, mem_singleton_self X⟩)

/-! ## Why that is enough -/

/-- Arrange the inputs in a matrix, with the entries in `S` as the row index. If half of `B` lies in a thick row and a thick
column, then `B` cannot be very small. -/
theorem le_sq_of_seldom_thin {B : Finset (E → Λ)} {t : ℝ} (ht : 0 ≤ t)
    (seldom : ∀ X ∈ B, ((unif (Finset E)).pr fun S => fraction B S X < t) ≤ 1 / 4) :
    (unif (E → Λ)).pr (· ∈ B) * (t ^ 2 / 2) ≤ (unif (E → Λ)).pr (· ∈ B) ^ 2 := by
  classical
  have nonneg (S X) : 0 ≤ fraction B S X * fraction B Sᶜ X := mul_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)
  have independent (S) : ((unif (E → Λ)).ex fun X => fraction B S X * fraction B Sᶜ X) = (unif (E → Λ)).pr (· ∈ B) ^ 2 := by
    have row (X Y : E → Λ) : fraction B S (S.piecewise X Y) = fraction B S X := fraction_congr B fun _ he => ite_eq_left he
    have column (X Y : E → Λ) : fraction B Sᶜ (S.piecewise X Y) = fraction B Sᶜ Y :=
      fraction_congr B fun _ he => ite_eq_right (mem_compl.1 he)
    rw [← ex_mix S]
    simp only [row, column, Law.ex_const_mul, Law.ex_mul_const, ex_fraction, pow_two]
  have thick (X) (hX : X ∈ B) : t ^ 2 / 2 ≤ (unif (Finset E)).ex fun S => fraction B S X * fraction B Sᶜ X := by
    have column := (pr_unif_comp (law_bijective compl_bijective) fun S => fraction B S X < t).trans_le (seldom X hX)
    have thin := ((unif (Finset E)).pr_or_le _ _).trans (add_le_add (seldom X hX) column)
    refine le_trans ?_ (Law.ex_mono (φ := fun S => if fraction B S X < t ∨ fraction B Sᶜ X < t then 0 else t ^ 2) _ fun S => ?_)
    · rw [Law.ex_ite]
      linarith [mul_le_mul_of_nonneg_right thin (sq_nonneg t)]
    · split_ifs with h
      · exact nonneg S X
      · rw [not_or, not_lt, not_lt] at h
        exact (pow_two t).trans_le (mul_le_mul h.1 h.2 ht (ht.trans h.1))
  calc _ ≤ (unif (E → Λ)).ex fun X => (unif (Finset E)).ex fun S => fraction B S X * fraction B Sᶜ X := by
        rw [Law.pr_eq, ← Law.ex_mul_const]
        refine Law.ex_mono _ fun X => ?_
        split_ifs with hX
        exacts [(one_mul _).trans_le (thick X hX), (zero_mul _).trans_le (Law.ex_nonneg _ _ (nonneg · X))]
    _ = _ := by rw [Law.ex_comm, Law.ex_congr _ independent, Law.ex_const]

/-- A random set contains `T` with probability `2 ^ (-|T|)`, however many entries there are. -/
theorem pr_union_le (T : Finset E) (P : Finset E → Prop) :
    ((unif (Finset E)).pr fun S => P (T ∪ S)) ≤ 2 ^ #T * (unif (Finset E)).pr P := by
  have flip (D : Finset E) : ((unif (Finset E)).pr fun S => P (S ∆ D)) = (unif (Finset E)).pr P :=
    pr_unif_comp (law_bijective (symmDiff_left_involutive D).bijective) P
  refine le_trans (Law.pr_mono _ fun S h => ⟨T \ S, mem_powerset.2 sdiff_subset, ?_⟩)
    ((Law.pr_exists_mem_le_card_mul _ T.powerset fun D _ => (flip D).le).trans_eq (by simp))
  rwa [symmDiff_sdiff_eq_sup, sup_comm]

end Removal

open Removal in
/-- **The removal lemma of Section 2.5.** From any set one can delete at most a fraction `16⁻ᵛ` of all inputs, so that
afterwards, whatever the `v` positions and the true entries are, the probability of the set over random decoys is zero or
exceeds `2 ^ (-18 v)`. -/
theorem removal_by_counting [DecidableEq Λ] (A : Finset (E → Λ)) {v : ℕ} (hv : 1 ≤ v) :
    ∃ A' ⊆ A, (unif (E → Λ)).pr (· ∈ A \ A') ≤ 1 / 16 ^ v ∧
      ∀ T : Finset E, #T = v → ∀ a, fraction A' T a = 0 ∨ 1 / 2 ^ (18 * v) < fraction A' T a := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 ^ v := ⟨_, rfl⟩
  have two_le : 2 ≤ p := hp ▸ le_self_pow₀ one_le_two (by omega)
  have pos : 0 < p := by linarith
  obtain ⟨A', subset, few, seldom⟩ := exists_seldom_thin A (t := 1 / (4 * p ^ 5)) (by positivity) (1 / (4 * p))
  refine ⟨A', subset, ?_, fun T card a => ?_⟩
  · rw [show (16 : ℝ) = 2 ^ 4 by norm_num, pow_right_comm, ← hp]
    exact ((le_div_iff₀' (by positivity)).2 few).trans_eq (by field_simp)
  -- The decoys that complete the true entries to a remaining input.
  let B : Finset (E → Λ) := {Y | T.piecewise a Y ∈ A'}
  have whole : (unif (E → Λ)).pr (· ∈ B) = fraction A' T a := Law.pr_congr _ fun _ => by simp [B]
  have row (S X) : fraction B S X = fraction A' (T ∪ S) (T.piecewise a X) := Law.pr_congr _ fun Y => by
    simp only [B, mem_filter, mem_univ, true_and]
    exact iff_of_eq (congrArg (· ∈ A') (funext fun e => by grind [piecewise]))
  have large := le_sq_of_seldom_thin (B := B) (t := 1 / (4 * p ^ 5)) (by positivity) fun X hX => by
    simp only [row]
    refine (pr_union_le T fun S => fraction A' S _ < _).trans ?_
    rw [card, ← hp]
    exact (mul_le_mul_of_nonneg_left (seldom _ (mem_filter.1 hX).2) pos.le).trans_eq (by field_simp)
  rw [whole, pow_two (fraction A' T a)] at large
  refine (Law.pr_nonneg _ _).eq_or_lt.imp Eq.symm fun possible => lt_of_lt_of_le ?_ (le_of_mul_le_mul_left large possible)
  rw [pow_mul', ← hp, show (1 / (4 * p ^ 5)) ^ 2 / 2 = 1 / (p ^ 10 * 32) by field_simp; norm_num, pow_add p 10 8]
  refine one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left ?_ (by positivity))
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ zero_le_two two_le 8)

end MonotoneMatching
