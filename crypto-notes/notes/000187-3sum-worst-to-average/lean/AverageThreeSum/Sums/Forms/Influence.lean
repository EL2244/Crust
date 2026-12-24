import AverageThreeSum.Sums.Forms.Targets
import Shared.Probability.Fourier.Cube

/-!
# The entries of the hidden triple influence the verdict (Lemma 6.9, third step)

The solver `D` only detects that its target is the sum of a triple. If we redraw an entry of that triple, there is
nothing left to detect, whereas redrawing any other entry leaves the distribution unchanged. So the three entries have a
noticeable influence on the verdict. By Bessel's inequality, not many entries can have that much influence.
-/

noncomputable section
namespace AverageThreeSum
open scoped BigOperators

variable {Γ : Type} [AddCommGroup Γ] [Finite Γ] {n : ℕ} (D : WithTarget Γ n → Law Bool)

/-- The verdict of `D` after all entries have been redrawn, except those to `keep`. -/
def verdictKeeping (input : WithTarget Γ n) (keep : Fin n → Bool) : Law Bool :=
  (unif (Fin n → Γ)).bind fun fresh => D (fun u => if keep u then input.1 u else fresh u, input.2)

/-- Keep each entry with probability 1/2. For each position, note whether the verdict agrees with its being kept. -/
def experiment (input : WithTarget Γ n) : Law (Fin n → Prop) :=
  (unif (Fin n → Bool)).bind fun keep => (verdictKeeping D input keep).map fun verdict u => keep u = verdict

/-- The correlation `Z_u` between the verdict and keeping the entry at `u`. -/
def influence (input : WithTarget Γ n) (u : Fin n) : ℝ := 2 * (experiment D input).pr (· u) - 1

theorem influence_le_one (input : WithTarget Γ n) (u : Fin n) : influence D input u ≤ 1 := by
  rw [influence]
  linarith [(experiment D input).pr_le_one (· u)]

/-- With signs for truth values, the influences are Fourier coefficients of the mean verdict. -/
theorem influence_eq (input : WithTarget Γ n) (u : Fin n) : influence D input u =
    (unif (Fin n → Bool)).ex fun keep => bitSign (keep u) * (verdictKeeping D input keep).ex bitSign := by
  have each (μ : Law Bool) (b : Bool) : bitSign b * μ.ex bitSign = 2 * μ.pr (b = ·) - 1 :=
    (Law.ex_const_mul ..).symm.trans (μ.ex_bitSign_mul (fun _ => b) id)
  simp only [each, Law.ex_sub, Law.ex_const_mul, Law.ex_const]
  rfl

/-- **Bessel's inequality.** -/
theorem sum_influence_sq_le (input : WithTarget Γ n) : ∑ u, influence D input u ^ 2 ≤ 1 := by
  let mean (keep : Fin n → Bool) : ℝ := (verdictKeeping D input keep).ex bitSign
  have bounded (keep : Fin n → Bool) : mean keep ^ 2 ≤ 1 := (Law.ex_sq_le ..).trans (by simp [bitSign_sq])
  calc _ = ∑ u, Cube.coeff mean {u} ^ 2 := by simp [influence_eq, Cube.coeff, Cube.chi, mean, mul_comm]
    _ = ∑ S ∈ Finset.univ.image ({·}), Cube.coeff mean S ^ 2 := by
        rw [Finset.sum_image fun _ _ _ _ => Finset.singleton_inj.1]
    _ ≤ ∑ S, Cube.coeff mean S ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ 1 := (Cube.parseval mean).trans_le (Law.ex_le_const _ bounded)

/-- If the whole triple is kept, the distribution does not change. Otherwise the target is independent of the new list.
-/
theorem bind_verdictKeeping (I : Triple n) (keep : Fin n → Bool) :
    ((unif (Fin n → Γ)).bind fun h => verdictKeeping D (h, tripleSum Γ n h I) keep) =
      if ∀ t, keep (I.val t) then (unif (Fin n → Γ)).bind fun h => D (h, tripleSum Γ n h I)
      else (unif (WithTarget Γ n)).bind D := by
  -- What `D` is asked, as a function of the fresh entries and the old ones.
  let question (p : (Fin n → Γ) × (Fin n → Γ)) : WithTarget Γ n :=
    (fun u => if keep u then p.2 u else p.1 u, tripleSum Γ n p.2 I)
  refine .trans (b := (law question).bind D) (by rw [law_prod']; rfl) ?_
  split_ifs with whole
  · rw [← law_piecewise (K := fun _ => Γ) (keep · = true)]
    simp only [law_bind, question, tripleSum, whole, ite_true]
  obtain ⟨t, redrawn⟩ := not_forall.1 whole
  have additive (p p') : question (p + p') = question p + question p' :=
    Prod.ext (funext fun _ => (ite_add_ite ..).symm) ((freeSums_tripleSum Γ n).add p.2 p'.2 I)
  -- The old value of the redrawn entry moves the target and nothing else.
  have onto : Function.Surjective question := fun ⟨h, σ⟩ => by
    refine ⟨(h, h + fun u => if u = I.val t then σ - tripleSum Γ n h I else 0), Prod.ext (funext fun u => ?_) ?_⟩
    · by_cases here : u = I.val t <;> simp [question, here, redrawn]
    · simp [question, tripleSum, Finset.sum_add_distrib, I.injective.eq_iff]
  exact congrArg (Law.bind · D) (law_of_surjective (AddMonoidHom.mk' question additive) onto)

/-- Of the three coins at the triple, the first is correlated with the verdict only when they all say to keep. -/
private theorem three_coins (hidden uniform : ℝ) :
    ((unif (Fin 3 → Bool)).ex fun keep => bitSign (keep 0) * (1 - 2 * if ∀ t, keep t then hidden else uniform)) =
      (hidden - uniform) / 4 := by
  have split (keep : Fin 3 → Bool) : bitSign (keep 0) * (1 - 2 * if ∀ t, keep t then hidden else uniform) =
      bitSign (keep 0) * (1 - 2 * uniform) + if ∀ t, keep t then 2 * (hidden - uniform) else 0 := by
    split_ifs with whole
    · rw [whole 0, bitSign_true]
      ring
    · ring
  rw [Law.ex_congr _ split, Law.ex_add, Law.ex_mul_const,
    ex_unif_comp (law_apply (K := fun _ : Fin 3 => Bool) 0) bitSign, ex_unif_bitSign, Law.ex_ite,
    pr_unif_forall (· = true), pr_unif_eq]
  norm_num
  ring

/-- On average, the first entry of the hidden triple has a quarter of the solver's advantage as its influence. -/
theorem expect_influence [Written Γ] [Nonempty (Triple n)] :
    (𝔼 I, (unif (Fin n → Γ)).ex fun h => influence D (h, tripleSum Γ n h I) (I.val 0)) =
      (decisionWithTarget (tripleSum Γ n)).success D / 4 := by
  let hidden (I : Triple n) : ℝ := ((unif (Fin n → Γ)).bind fun h => D (h, tripleSum Γ n h I)).pr (· = true)
  let uniform : ℝ := ((unif (WithTarget Γ n)).bind D).pr (· = true)
  have mean (I : Triple n) (keep : Fin n → Bool) :
      ((unif (Fin n → Γ)).ex fun h => (verdictKeeping D (h, tripleSum Γ n h I) keep).ex bitSign) =
        1 - 2 * if ∀ t, keep (I.val t) then hidden I else uniform := by
    rw [← Law.ex_bind, bind_verdictKeeping]
    split_ifs <;> exact Law.ex_bitSign_bool _ id
  have each (I : Triple n) : ((unif (Fin n → Γ)).ex fun h => influence D (h, tripleSum Γ n h I) (I.val 0)) =
      (hidden I - uniform) / 4 := by
    rw [← three_coins, ← ex_unif_comp (law_restrict I.injective)]
    simp only [influence_eq, Law.ex_comm (unif (Fin n → Γ)) (unif (Fin n → Bool)), Law.ex_const_mul, mean]
  show _ = (𝔼 I, hidden I - uniform) / 4
  simp only [each, expect_eq_ex, Law.ex_div_const, Law.ex_sub, Law.ex_const]

/-- A variable with a noticeable mean is either often small or sometimes large: it exceeds one of the thresholds
`1 / b, 1 / b², …` with a probability that is inversely proportional to the threshold. -/
theorem exists_threshold {α : Type} (μ : Law α) {Z : α → ℝ} {b k : ℕ} (le_one : ∀ a, Z a ≤ 1)
    (mean : 2 ≤ b ^ k * μ.ex Z) : ∃ i < k, 1 ≤ k * (b ^ (k - i) * μ.pr fun a => 1 ≤ b ^ (i + 1) * Z a) := by
  -- `Z` is at most the last threshold, plus `b` times each threshold that it exceeds.
  have layers (a : α) (k : ℕ) :
      b ^ k * Z a ≤ 1 + ∑ i ∈ Finset.range k, (b : ℝ) ^ (k - i) * if 1 ≤ b ^ (i + 1) * Z a then 1 else 0 := by
    induction k with
    | zero => simpa using le_one a
    | succ k ih =>
      rcases lt_or_ge (b ^ (k + 1) * Z a) 1 with below | above
      · exact below.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
      rw [Finset.sum_range_succ, ite_eq_left above, Nat.add_sub_cancel_left,
        Finset.sum_congr rfl fun i mem => by rw [Nat.succ_sub (Finset.mem_range.1 mem).le, pow_succ', mul_assoc],
        ← Finset.mul_sum, pow_succ' _ k]
      linarith [mul_le_mul_of_nonneg_left ih b.cast_nonneg]
  have total := μ.ex_mono (layers · k)
  simp only [Law.ex_add, Law.ex_const, Law.ex_sum, Law.ex_const_mul, ← Law.pr_eq] at total
  -- So the `k` layers have a total mean of at least 1, and one of them has its share.
  rcases k.eq_zero_or_pos with rfl | pos
  · rw [Finset.sum_range_zero] at total
    linarith
  simp only [← Finset.mem_range]
  refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 pos⟩ ?_
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) k.cast_nonneg

end AverageThreeSum
