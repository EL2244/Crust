import ConcreteGap.Cut.Field.Markov
import ConcreteGap.Cut.Transfer.Invariance

/-!
# The rule at the center, for a Gaussian field

The rule is made exactly odd, by subtracting the vote of the negated field. The coin of an edge is the sum of two Gaussians, one
on each of its halves. For any Gaussian field with the covariances of the Markov field on the ball, the three edges at the center
then behave as they do for the Markov field.
-/

noncomputable section
namespace ConcreteGap
open MeasureTheory Matrix Gaussian

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {R : ℕ}

/-- An edge is positive if its votes add up to `n` and its coin shows `Z`. -/
def Wins (n : ℤ) (Z : ℝ) : Prop := 0 < n ∨ (0 ≤ n ∧ 0 ≤ Z)

theorem Wins.mono {n n' : ℤ} {Z Z' : ℝ} (h : Wins n Z) (hn : n ≤ n') (hZ : Z ≤ Z') : Wins n' Z' :=
  h.imp (·.trans_le hn) fun h => ⟨h.1.trans hn, h.2.trans hZ⟩

theorem measurable_wins {α : Type} [MeasurableSpace α] {n : α → ℤ} {Z : α → ℝ} (mn : Measurable fun a => (n a : ℝ))
    (mZ : Measurable Z) : Measurable fun a => Wins (n a) (Z a) := by
  have zero : Measurable fun _ : α => (0 : ℝ) := measurable_const
  have cast (a : α) : Wins (n a) (Z a) ↔ (0 : ℝ) < n a ∨ ((0 : ℝ) ≤ n a ∧ 0 ≤ Z a) := by unfold Wins; norm_cast
  simpa only [cast] using (zero.lt mn).or ((zero.le' mn).and (zero.le' mZ))

/-- Given the votes, two edges are independent. -/
theorem measure_wins_both (n : Fin 3 → ℤ) :
    (stdGaussian (Fin 3 × Bool)).real {t | Wins (n 1) (t (1, false) + t (1, true)) ∧ Wins (n 2) (t (2, false) + t (2, true))} =
      positiveChance (n 1) * positiveChance (n 2) := by
  have one (n : ℤ) : (stdGaussian Bool).real {t | Wins n (t false + t true)} = positiveChance n := by
    rcases lt_trichotomy 0 n with pos | rfl | neg
    · simp [Wins, positiveChance, pos]
    · simpa [Wins, positiveChance] using (isFair_add Bool.false_ne_true).half
    · simp [Wins, positiveChance, neg.not_gt, neg.not_ge, neg.ne]
  have product := congrArg ENNReal.toReal (Measure.pi_pi (fun _ : Fin 3 => stdGaussian Bool)
    fun i => {t | i = 0 ∨ Wins (n i) (t false + t true)})
  rw [← one, ← one, stdGaussian.eq_1 (Fin 3 × Bool), ← Measure.pi_map_uncurry,
    map_measureReal_apply (by fun_prop)
      ((measurable_wins measurable_const (by fun_prop)).and (measurable_wins measurable_const (by fun_prop))).setOf]
  refine .trans (congrArg (Measure.real _) (Set.ext fun t => ?_)) (product.trans ?_)
  · simp [Fin.forall_fin_succ]
  · simp [Fin.prod_univ_three, Measure.real]

theorem positiveChance_nonneg (n : ℤ) : 0 ≤ positiveChance n := by unfold positiveChance; split_ifs <;> norm_num

/-- The law of a Gaussian field on a finite set is determined by its covariances there. -/
theorem integral_eq_of_covariance {T : Finset TreeVertex} {row : TreeVertex → κ → ℝ} {row' : TreeVertex → κ' → ℝ}
    (same : ∀ v ∈ T, ∀ w ∈ T, row v ⬝ᵥ row w = row' v ⬝ᵥ row' w) {Ψ : (TreeVertex → ℝ) → ℝ} (mΨ : Measurable Ψ)
    (reads : ∀ Y Y', (∀ w ∈ T, Y w = Y' w) → Ψ Y = Ψ Y') :
    ∫ x, Ψ (fun w => row w ⬝ᵥ x) ∂stdGaussian κ = ∫ x, Ψ (fun w => row' w ⬝ᵥ x) ∂stdGaussian κ' := by
  classical
  let Ψ' (y : T → ℝ) : ℝ := Ψ fun w => if h : w ∈ T then y ⟨w, h⟩ else 0
  have mΨ' : Measurable Ψ' := mΨ.comp (Measurable.of_eval fun w => by
    by_cases h : w ∈ T <;> simp only [h, dite_true, dite_false]; exacts [measurable_pi_apply _, measurable_const])
  have restrict {κ : Type} [Fintype κ] (row : TreeVertex → κ → ℝ) :
      ∫ x, Ψ (fun w => row w ⬝ᵥ x) ∂stdGaussian κ = ∫ y, Ψ' y ∂(stdGaussian κ).map fun x => (of fun w : T => row w) *ᵥ x := by
    rw [integral_map (by fun_prop) mΨ'.aestronglyMeasurable]
    exact integral_congr fun x => reads _ _ fun w h => by rw [dite_eq_left h]; rfl
  rw [restrict, restrict, stdGaussian_map_mulVec_congr (A := of fun w : T => row w) (B := of fun w : T => row' w)
    (Matrix.ext fun v w => same v v.2 w w.2)]

namespace MonotoneRule
variable (rule : MonotoneRule R)

/-- The vote, made odd. It is at least twice the old one. -/
def oddVote (Y : Branch) : ℤ := rule.vote Y - rule.vote (-Y)

/-- The sum of the two votes on the `i`-th edge at the center. -/
def votes (Y : TreeVertex → ℝ) (i : Fin 3) : ℤ := rule.oddVote (farBranch Y i) + rule.oddVote (nearBranch Y i)

theorem votes_neg (Y : TreeVertex → ℝ) (i : Fin 3) : rule.votes (fun w => -Y w) i = -rule.votes Y i := by
  have near : nearBranch (fun w => -Y w) i = -nearBranch Y i := by funext w; rcases w with _ | ⟨_ | _, w⟩ <;> rfl
  have far : farBranch (fun w => -Y w) i = -farBranch Y i := rfl
  simp only [votes, oddVote, near, far, neg_neg]; ring

theorem votes_mono {Y Y' : TreeVertex → ℝ} (le : ∀ w ∈ treeBall R, Y w ≤ Y' w) (i : Fin 3) :
    rule.votes Y i ≤ rule.votes Y' i := by
  have vote {Y Y' : Branch} (le : ∀ w, w.length ≤ R → Y w ≤ Y' w) : rule.vote Y ≤ rule.vote Y' :=
    (rule.isLocal Y (fun w => min (Y w) (Y' w)) fun w short => (min_eq_left (le w short)).symm).trans_le
      (rule.monotone fun w => min_le_right _ _)
  have odd {Y Y' : Branch} (le : ∀ w, w.length ≤ R → Y w ≤ Y' w) : rule.oddVote Y ≤ rule.oddVote Y' :=
    sub_le_sub (vote le) (vote fun w short => neg_le_neg (le w short))
  have far (i : Fin 3) (w : List Bool) (short : w.length ≤ R) := le (some (i, w)) (mem_treeBall.2 (Nat.succ_le_succ short))
  refine add_le_add (odd (far i)) (odd ?_)
  rintro (_ | ⟨_ | _, w⟩) short
  exacts [le none (mem_treeBall.2 (Nat.zero_le _)), far _ w (Nat.le_of_succ_le short), far _ w (Nat.le_of_succ_le short)]

theorem votes_congr {Y Y' : TreeVertex → ℝ} (same : ∀ w ∈ treeBall R, Y w = Y' w) : rule.votes Y = rule.votes Y' :=
  funext fun i => le_antisymm (rule.votes_mono (fun w h => (same w h).le) i) (rule.votes_mono (fun w h => (same w h).ge) i)

theorem measurable_votes (i : Fin 3) : Measurable fun Y => (rule.votes Y i : ℝ) := by
  have odd : Measurable fun Y => (rule.oddVote Y : ℝ) := by
    simp only [oddVote, Int.cast_sub]
    exact rule.measurable.sub (rule.measurable.comp (Measurable.of_eval fun w => (measurable_pi_apply w).neg))
  simp only [votes, Int.cast_add]
  exact (odd.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).add
    (odd.comp (Measurable.of_eval (by rintro (_ | ⟨_ | _, w⟩) <;> exact measurable_pi_apply _)))

variable (row : TreeVertex → κ → ℝ)

/-- The `i`-th edge at the center is positive. The field has the coefficients `row` in the first variables, and the six others
make the coins. -/
def CenterEdge (i : Fin 3) (x : κ ⊕ Fin 3 × Bool → ℝ) : Prop :=
  Wins (rule.votes (fun w => row w ⬝ᵥ fun k => x (.inl k)) i) (x (.inr (i, false)) + x (.inr (i, true)))

/-- Negating the field and the coins reverses the sign of an edge. -/
theorem isFair_centerEdge (i : Fin 3) : IsFair (rule.CenterEdge row i) := by
  have negate (x : κ ⊕ Fin 3 × Bool → ℝ) : rule.votes (fun w => row w ⬝ᵥ fun k => (-x) (.inl k)) i =
      -rule.votes (fun w => row w ⬝ᵥ fun k => x (.inl k)) i := by
    rw [← votes_neg]; simp only [← dotProduct_neg]; rfl
  have coin := isFair_add (ι := κ ⊕ Fin 3 × Bool) (i := .inr (i, false)) (j := .inr (i, true)) (by simp)
  refine ⟨measurable_wins ((rule.measurable_votes i).comp (by fun_prop)) (by fun_prop), fun x => ?_,
    coin.not_both.mono fun x h => ?_⟩
  · have h := coin.either x
    simp only [CenterEdge, Wins, negate]
    generalize rule.votes _ i = n
    rcases h with h | h <;> simp only [h, and_true] <;> omega
  · simp only [CenterEdge, Wins, negate]
    generalize rule.votes _ i = n
    rintro ⟨_ | ⟨_, first⟩, _ | ⟨_, second⟩⟩
    exacts [by omega, by omega, by omega, h ⟨first, second⟩]

end MonotoneRule

/-- **A rule for the Markov field serves every Gaussian field with the same covariances on the ball.** -/
theorem MarkovField.HasRule.exists_rule {F : MarkovField} {c : ℝ} (has : F.HasRule R c) (valid : F.Valid)
    {row : TreeVertex → κ → ℝ} (rows : ∀ v ∈ treeBall R, ∀ w ∈ treeBall R, row v ⬝ᵥ row w = F.covariance (treeDist v w)) :
    ∃ rule : MonotoneRule R, 1 / 2 - c / 3 ≤ (stdGaussian _).real {x | rule.CenterEdge row 1 x ∧ rule.CenterEdge row 2 x} := by
  obtain ⟨rule, good⟩ := has
  obtain ⟨markov, sample, covariances⟩ := MarkovField.exists_rows valid R
  refine ⟨rule, good.trans ?_⟩
  have bounded : Bounded 1 fun Y => positiveChance (rule.votes Y 1) * positiveChance (rule.votes Y 2) := by
    simp only [fun Y => (measure_wins_both (rule.votes Y)).symm]
    exact bounded_section _ ((measurable_wins ((rule.measurable_votes 1).comp measurable_fst) (by fun_prop)).and
      (measurable_wins ((rule.measurable_votes 2).comp measurable_fst) (by fun_prop)))
  have better (Y : TreeVertex → ℝ) (i : Fin 3) : rule.edgePositive Y i ≤ positiveChance (rule.votes Y i) := by
    have := rule.odd (farBranch Y i)
    have := rule.odd (nearBranch Y i)
    unfold MonotoneRule.edgePositive positiveChance MonotoneRule.votes MonotoneRule.oddVote
    split_ifs <;> first | omega | norm_num
  calc _ ≤ ∫ ξ, positiveChance (rule.votes (fun w => markov w ⬝ᵥ ξ) 1) * positiveChance (rule.votes (fun w => markov w ⬝ᵥ ξ) 2)
          ∂stdGaussian _ :=
        integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (positiveChance_nonneg _) (positiveChance_nonneg _))
          (bounded.comp fun ξ w => markov w ⬝ᵥ ξ).integrable <| .of_forall fun ξ => by
            beta_reduce
            rw [← funext (sample ξ)]
            exact mul_le_mul (better _ 1) (better _ 2) (positiveChance_nonneg _) (positiveChance_nonneg _)
    _ = ∫ x, positiveChance (rule.votes (fun w => row w ⬝ᵥ x) 1) * positiveChance (rule.votes (fun w => row w ⬝ᵥ x) 2)
          ∂stdGaussian κ :=
        integral_eq_of_covariance (fun v hv w hw => (covariances v hv w hw).trans (rows v hv w hw).symm) bounded.measurable
          fun Y Y' same => by simp only [rule.votes_congr same]
    _ = _ := by
        rw [measure_sumElim ((rule.isFair_centerEdge row 1).measurable.and (rule.isFair_centerEdge row 2).measurable)]
        exact integral_congr fun x => (measure_wins_both _).symm

end ConcreteGap
