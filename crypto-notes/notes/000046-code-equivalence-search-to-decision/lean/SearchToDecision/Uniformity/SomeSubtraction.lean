import SearchToDecision.Labels.Subtraction
import SearchToDecision.Analysis.Gowers

/-!
# A fragile property holds for some subtraction of most codes

Subtractions at different columns are almost uncorrelated when the property is fragile. So the average of the property over all
subtractions is close to its mean, and in particular it is not zero. This is the second moment argument in the proof of Lemma
11.7.
-/

noncomputable section
namespace SearchToDecision
open Matrix MonomialMap
open Fintype (card)

variable {F E ρ ι : Type} [Field F] [Fintype F] [Fintype E] [DecidableEq E] [Fintype ρ] [Fintype ι] [DecidableEq ι]

/-- If `z` is unchanged by the monomial maps that fix `B`, then its correlation with `u` is bounded by that of `u` with its
images. -/
theorem Marked.sq_mean_mul_le {z : Matrix ρ ι F → ℝ} {B : Finset ι} (hz : Marked z B) (bound : ∀ Y, |z Y| ≤ 1)
    (u : Matrix ρ ι F → ℝ) : (𝔼 Y, u Y * z Y) ^ 2 ≤ 𝔼 g : fixing F B, 𝔼 Y, u Y * u (Y * g.1.matrix) := by
  have replace {f : Matrix ρ ι F → ℝ} (hf : Marked f B) : 𝔼 Y, sym B u Y * f Y = 𝔼 Y, u Y * f Y := by
    simp only [sym, ← Law.ex_mul_const]
    refine (Law.ex_comm ..).trans ((Law.ex_congr _ fun g : fixing F B => ?_).trans (Law.ex_const _ _))
    simpa only [hf g.1 g.2] using mean_mul_unit g.1.isUnit_matrix fun Y => u Y * f Y
  calc (𝔼 Y, u Y * z Y) ^ 2
      = (𝔼 Y, sym B u Y * z Y) ^ 2 := by rw [replace hz]
    _ ≤ 𝔼 Y, sym B u Y ^ 2 := sq_ex_mul_bounded_le _ _ bound
    _ = 𝔼 Y, u Y * sym B u Y := by simp only [sq, replace (marked_sym B u)]
    _ = _ := (Law.ex_congr _ fun Y => (Law.ex_const_mul ..).symm).trans (Law.ex_comm ..)

variable (E ι) in
/-- The columns `a`. -/
def firstBlock : Finset ((E ⊕ E) ⊕ ι) := Finset.univ.image fun i => .inl (.inl i)

/-- A random monomial map that fixes the columns `a` nearly always brings ordinary columns into all the positions `b`. -/
theorem pr_not_changesSubtraction_le [Nonempty ι] :
    ℙ[g : fixing F (firstBlock E ι), ¬g.1.ChangesSubtraction] ≤ card E ^ 2 / card ι := by
  have stays (i i' : E) : ℙ[g : fixing F (firstBlock E ι), g.1.perm (.inl (.inr i)) = .inl (.inr i')] ≤ 1 / card ι := by
    let image := law fun g : fixing F (firstBlock E ι) => g.1.perm (.inl (.inr i))
    have symmetric (c : ι) : image.pr (· = .inr c) = image.pr (· = .inl (.inr i')) := by
      let h : fixing F (firstBlock E ι) :=
        ⟨⟨Equiv.swap (.inl (.inr i')) (.inr c), fun _ => 1⟩, by simp [mem_fixing, firstBlock, Equiv.swap_apply_of_ne_of_ne]⟩
      refine (pr_unif_comp (law_mul_left h) fun g => g.1.perm (.inl (.inr i)) = .inr c).symm.trans (Law.pr_congr _ fun g => ?_)
      exact Equiv.swap_apply_eq_iff.trans (by rw [Equiv.swap_apply_right])
    have total := image.sum_pr
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun c _ => symmetric c, Finset.sum_const, nsmul_eq_mul] at total
    exact (le_div_iff₀' (Nat.cast_pos.2 Fintype.card_pos)).2
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Law.pr_nonneg _ _)).trans total.le)
  refine le_trans (Law.pr_mono _ fun g => not_imp_comm.1 fun none => ⟨fun i => ?_, fun i => ?_⟩)
    ((Law.pr_exists_le_card_mul_const _ fun i => Law.pr_exists_le_card_mul_const _ (stays i)).trans_eq (by ring))
  · exact g.2 _ (by simp [firstBlock])
  · rcases image : g.1.perm (.inl (.inr i)) with (j | j) | c
    · cases g.1.perm.injective (image.trans (g.2 (.inl (.inl j)) (by simp [firstBlock])).1.symm)
    · exact (none ⟨i, j, image⟩).elim
    · exact ⟨c, rfl⟩

variable [DecidableEq ρ] [Nonempty ι] {y : Matrix ρ ι F → ℝ} {t : ℝ}

/-- A fragile function of the subtracted code is almost uncorrelated with every property of the longer code. -/
theorem sq_mean_subtracted_mul_marked_le (hy : RowInvariant y) (bound : ∀ Y, |y Y| ≤ 1)
    (fragile : (𝔼 Y, y Y * T (card E) y Y) + (card F : ℝ) ^ card E / (card F : ℝ) ^ card ρ ≤ t ^ 2)
    (long : card E ^ 2 / card ι ≤ t) {z : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F → ℝ} (hz : Marked z (firstBlock E ι))
    (z_bound : ∀ W, |z W| ≤ 1) : (𝔼 W, subtracted E y W * z W) ^ 2 ≤ t + t := by
  have nonneg : 0 ≤ t := le_trans (by positivity) long
  have u_bound (W) : |subtracted E y W| ≤ 1 := abs_shortened_le bound _ _
  have changed (g : MonomialMap F ((E ⊕ E) ⊕ ι)) (changes : g.ChangesSubtraction) :
      𝔼 W, subtracted E y W * subtracted E y (W * g.matrix) ≤ t := by
    have : 0 ≤ 𝔼 W, subtracted E y W ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
    refine le_of_sq_le_sq ?_ nonneg
    grw [sq_mean_subtracted_mul_le hy bound changes, fragile, ex_sq_le_one _ u_bound, mul_one]
  calc (𝔼 W, subtracted E y W * z W) ^ 2
      ≤ 𝔼 g : fixing F (firstBlock E ι), 𝔼 W, subtracted E y W * subtracted E y (W * g.1.matrix) := hz.sq_mean_mul_le z_bound _
    _ ≤ t + ℙ[g : fixing F (firstBlock E ι), ¬g.1.ChangesSubtraction] :=
        Law.ex_le_add_pr _ nonneg (fun _ => Law.ex_le_const _ fun _ => le_of_abs_le (abs_mul_le_one (u_bound _) (u_bound _)))
          fun g changes => changed g (not_not.1 changes)
    _ ≤ t + t := by grw [pr_not_changesSubtraction_le, long]

/-- If `y` has mean `μ` and is fragile, then half of the longer codes have a subtraction at which `y` exceeds `μ / 2`. -/
theorem half_le_pr_some_subtraction (hy : RowInvariant y) (bound : ∀ Y, 0 ≤ y Y ∧ y Y ≤ 1) {μ : ℝ} (mean : 𝔼 Y, y Y = μ)
    (pos : 0 < μ) {D : ℕ} (size : card E = D + D) (small : t ≤ μ ^ 2 / 128)
    (fragile : Var (T D y) + (card F : ℝ) ^ card E / (card F : ℝ) ^ card ρ ≤ t ^ 2) (long : card E ^ 2 / card ι ≤ t)
    (tall : 1 / (card F : ℝ) ^ card ρ ≤ 1 / 4) :
    1 / 2 ≤ ℙ[W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F, ∃ g : MonomialMap F ((E ⊕ E) ⊕ ι), μ / 2 < subtracted E y (W * g.matrix)] := by
  classical
  let Good (W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F) := ∃ g : MonomialMap F ((E ⊕ E) ⊕ ι), μ / 2 < subtracted E y (W * g.matrix)
  let y₀ (Y : Matrix ρ ι F) := y Y - μ
  have rows : RowInvariant y₀ := fun S Y unit => congrArg (· - μ) (hy S Y unit)
  have μ_le : μ ≤ 1 := mean ▸ Law.ex_le_const _ fun Y => (bound Y).2
  have centered : 𝔼 Y, y₀ Y * T (card E) y₀ Y = Var (T D y) := by
    rw [size, T_add, mean_mul_T, Law.variance, show (unif _).ex (T D y) = μ from (mean_T D y).trans mean]
    simp only [y₀, T_sub_fun, T_const, sq]
  have marked : Marked (fun W => if ¬Good W then 1 else 0) (firstBlock E ι) := fun h _ W => if_congr (not_congr <| by
    simp only [Good, mul_matrix_mul]
    exact ⟨fun ⟨g, large⟩ => ⟨h * g, large⟩, fun ⟨g, large⟩ => ⟨h⁻¹ * g, by rwa [mul_inv_cancel_left]⟩⟩) rfl rfl
  have bound₀ (Y) : |y Y - μ| ≤ 1 := abs_le.2 ⟨by linarith only [(bound Y).1, μ_le], by linarith only [(bound Y).2, pos]⟩
  -- The centered function is almost uncorrelated with the set of bad codes.
  have uncorrelated := sq_mean_subtracted_mul_marked_le rows bound₀ (centered ▸ fragile) long marked
    fun W => by split_ifs <;> norm_num
  -- Yet on that set it is at most `-μ/2`, unless the constraints are dependent.
  have negative : μ / 2 * (ℙ[W, ¬Good W] - ℙ[W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F, (constraint 1 W).rank ≠ card E]) ≤
      -(𝔼 W, subtracted E y₀ W * if ¬Good W then 1 else 0) := by
    rw [Law.pr_eq, Law.pr_eq, ← Law.ex_sub, ← Law.ex_const_mul, ← Law.ex_neg]
    refine Law.ex_mono _ fun W => ?_
    by_cases full : (constraint 1 W).rank = card E
    · obtain ⟨S, reduces⟩ := exists_rowReduces_iff.2 full
      have shift : subtracted E y₀ W = subtracted E y W - μ :=
        (shortened_eq rows reduces _).trans (congrArg (· - μ) (shortened_eq hy reduces _).symm)
      rw [ite_eq_right (not_not.2 full), shift]
      split_ifs with good
      · simp
      · have low : subtracted E y W ≤ μ / 2 := le_of_not_gt fun large => good ⟨1, by simpa using large⟩
        linarith only [low]
    · rw [ite_eq_left (show (constraint 1 W).rank ≠ card E from full), subtracted, onSubcode_of_rank_ne y₀ full]
      split_ifs <;> linarith only [pos]
  have dependent : ℙ[W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F, (constraint 1 W).rank ≠ card E] ≤ 1 / 4 := by
    refine le_of_eq_of_le ?_ ((pr_dependent_le (E := E)).trans tall)
    simpa only [Law.pr_eq, Law.ex_const] using
      mean_constraint (ι := ι) 1 fun (P : Matrix (E ⊕ ρ) E F) _ => if P.rank ≠ card E then 1 else 0
  replace negative :=
    negative.trans (le_of_sq_le_sq (b := μ / 2 * (1 / 4)) (by linarith only [uncorrelated, small]) (by positivity))
  linarith only [le_of_mul_le_mul_left negative (half_pos pos), dependent, Law.pr_not (unif _) Good]

end SearchToDecision
