import Shared.Probability.Basic
/-!
# Random lines are seldom parallel within every plane

Lines that lie in one plane can be disjoint only if they are parallel. This is all the geometry that an upper bound needs, so in
this file a line is just a pair: one of `h` planes, and one of `ξ` directions.

Suppose that `t` random lines are parallel within every plane. Then nearly all of them have a plane to themselves, so they occupy
nearly `t` planes, and the next line spoils the event with probability nearly `t / h`.
-/
noncomputable section
open Finset Function
open Fintype (card)

namespace MirrorTheory.Lines
variable {ι Plane Dir : Type} {T : Finset ι} {i : ι} {ω : ι → Plane × Dir} {ℓ : Plane × Dir}

/-- The line `ℓ` is parallel to those of the lines `T` that lie in its plane. -/
def Fits (T : Finset ι) (ω : ι → Plane × Dir) (ℓ : Plane × Dir) : Prop := ∀ j ∈ T, (ω j).1 = ℓ.1 → (ω j).2 = ℓ.2

/-- The lines `T` are parallel within every plane. -/
def Parallel (T : Finset ι) (ω : ι → Plane × Dir) : Prop := ∀ i ∈ T, Fits T ω (ω i)

theorem parallel_insert_update [DecidableEq ι] (hi : i ∉ T) :
    Parallel (insert i T) (update ω i ℓ) ↔ Parallel T ω ∧ Fits T ω ℓ := by
  have same : ∀ j ∈ T, update ω i ℓ j = ω j := fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  simp +contextual only [Parallel, Fits, forall_mem_insert, update_self, same]
  grind

variable [DecidableEq Plane]

/-- The planes that contain one of the lines `T`. -/
def occupied (T : Finset ι) (ω : ι → Plane × Dir) : Finset Plane := T.image fun j => (ω j).1

theorem fits_of_not_occupied (h : ℓ.1 ∉ occupied T ω) : Fits T ω ℓ := fun j hj e => (h (mem_image.2 ⟨j, hj, e⟩)).elim

variable [Fintype Plane] [Nonempty Plane] [Fintype Dir] [Nonempty Dir]

theorem pr_not_occupied (T : Finset ι) (ω : ι → Plane × Dir) :
    ((unif (Plane × Dir)).pr fun ℓ => ℓ.1 ∉ occupied T ω) = 1 - #(occupied T ω) / card Plane := by
  rw [Law.pr_not, pr_unif_fst (· ∈ occupied T ω), pr_unif_mem]

/-- In an occupied plane, at most one direction fits. -/
theorem pr_fits_occupied_le (T : Finset ι) (ω : ι → Plane × Dir) :
    ((unif (Plane × Dir)).pr fun ℓ => Fits T ω ℓ ∧ ℓ.1 ∈ occupied T ω) ≤ #(occupied T ω) / card Plane * (1 / card Dir) := calc
  _ ≤ (unif Plane).ex fun x => if x ∈ occupied T ω then 1 / card Dir else 0 := by
    rw [pr_unif_prod]
    refine Law.ex_mono _ fun x => ?_
    split_ifs with hx
    · obtain ⟨j, hj, e⟩ := mem_image.1 hx
      exact (Law.pr_mono _ fun d h => (h.1 j hj e).symm).trans_eq (pr_unif_eq (ω j).2)
    · simp [hx]
  _ = _ := by rw [Law.ex_ite, pr_unif_mem, mul_zero, add_zero]

variable [Fintype ι] [DecidableEq ι]

/-- Given that the lines are parallel within every plane, each of them is likely to have its plane to itself. -/
theorem pr_alone_ge (hi : i ∈ T) (few : 2 * #T ≤ card Plane) :
    (1 - 1 / card Dir) * ((unif (Plane × Dir)).iid ι).pr (Parallel T) ≤
      ((unif (Plane × Dir)).iid ι).pr fun ω => Parallel T ω ∧ (ω i).1 ∉ occupied (T.erase i) ω := by
  suffices (((unif (Plane × Dir)).iid ι).pr fun ω => Parallel T ω ∧ (ω i).1 ∈ occupied (T.erase i) ω) ≤
      ((unif (Plane × Dir)).iid ι).pr (Parallel T) * (1 / card Dir) by
    linarith [((unif (Plane × Dir)).iid ι).pr_and_add_pr_and_not (Parallel T) fun ω => (ω i).1 ∈ occupied (T.erase i) ω]
  -- Fix the other lines, and draw line `i` again.
  rw [Law.pr_pi_update _ i, Law.pr_pi_update _ i (Parallel T), ← Law.ex_mul_const]
  refine Law.ex_mono _ fun ω => ?_
  have parallel (ℓ) : Parallel T (update ω i ℓ) ↔ Parallel (T.erase i) ω ∧ Fits (T.erase i) ω ℓ := by
    rw [← parallel_insert_update (notMem_erase i T), insert_erase hi]
  have others (ℓ) : occupied (T.erase i) (update ω i ℓ) = occupied (T.erase i) ω :=
    image_congr fun j hj => congrArg Prod.fst (update_of_ne (ne_of_mem_erase hj) _ _)
  by_cases h : Parallel (T.erase i) ω
  · simp only [parallel, others, update_self, h, true_and]
    refine (pr_fits_occupied_le _ ω).trans (mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.2 (Nat.cast_nonneg _)))
    have half : (#(occupied (T.erase i) ω) : ℝ) / card Plane ≤ 1 / 2 := by
      have : #(occupied (T.erase i) ω) ≤ #T := card_image_le.trans card_erase_le
      rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) two_pos]
      exact_mod_cast (by omega : #(occupied (T.erase i) ω) * 2 ≤ 1 * card Plane)
    linarith [pr_not_occupied (T.erase i) ω,
      (unif (Plane × Dir)).pr_mono fun ℓ => fits_of_not_occupied (T := T.erase i) (ω := ω) (ℓ := ℓ)]
  · simp [parallel, h]

/-- So they occupy nearly as many planes as there are lines. -/
theorem ex_occupied_ge [DecidablePred (Parallel (Plane := Plane) (Dir := Dir) T)] (few : 2 * #T ≤ card Plane) :
    #T * ((1 - 1 / card Dir) * ((unif (Plane × Dir)).iid ι).pr (Parallel T)) ≤
      ((unif (Plane × Dir)).iid ι).ex fun ω => if Parallel T ω then #(occupied T ω) else 0 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun i hi => pr_alone_ge hi few).trans ?_
  rw [← Law.ex_card_filter]
  refine Law.ex_mono _ fun ω => ?_
  split_ifs with h
  · refine Nat.cast_le.2 (card_le_card_of_injOn (fun j => (ω j).1) (fun j hj => ?_) fun i hi j hj e => by_contra fun ne => ?_)
    · exact mem_image_of_mem _ (mem_filter.1 hj).1
    · exact (mem_filter.1 hi).2.2 (mem_image.2 ⟨j, mem_erase.2 ⟨Ne.symm ne, (mem_filter.1 hj).1⟩, e.symm⟩)
  · simp [h]

/-- The paper's bound `Z (t + 1) / Z t ≤ 1 - (1 - 2 / ξ) t / h`. -/
theorem pr_parallel_insert_le (hi : i ∉ T) (few : 2 * #T ≤ card Plane) :
    ((unif (Plane × Dir)).iid ι).pr (Parallel (insert i T)) ≤
      ((unif (Plane × Dir)).iid ι).pr (Parallel T) * (1 - (1 - 2 / card Dir) * (#T / card Plane)) := by
  classical
  have other_direction : (0 : ℝ) ≤ (1 - 1 / card Dir) / card Plane :=
    div_nonneg (sub_nonneg.2 (div_le_self zero_le_one (Nat.one_le_cast.2 Fintype.card_pos))) (Nat.cast_nonneg _)
  have step : ((unif (Plane × Dir)).iid ι).pr (Parallel (insert i T)) ≤ ((unif (Plane × Dir)).iid ι).pr (Parallel T) -
      (1 - 1 / card Dir) / card Plane * ((unif (Plane × Dir)).iid ι).ex fun ω => if Parallel T ω then #(occupied T ω) else 0 := by
    rw [Law.pr_pi_update _ i, Law.pr_eq _ (Parallel T), ← Law.ex_const_mul, ← Law.ex_sub]
    refine Law.ex_mono _ fun ω => ?_
    by_cases h : Parallel T ω
    · simp only [parallel_insert_update hi, h, true_and, ite_true]
      refine (Law.pr_le_add _ fun ℓ _ => by tauto).trans
        ((add_le_add (pr_fits_occupied_le T ω) (pr_not_occupied T ω).le).trans_eq (by ring))
    · simp [parallel_insert_update hi, h]
  have occupies := mul_le_mul_of_nonneg_left (ex_occupied_ge (Dir := Dir) few) other_direction
  have square : 0 ≤ ((unif (Plane × Dir)).iid ι).pr (Parallel T) * (#T / card Plane) * (1 / card Dir : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (Law.pr_nonneg _ _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (sq_nonneg _)
  simp only [div_eq_mul_inv] at step occupies square ⊢
  linarith

end MirrorTheory.Lines
