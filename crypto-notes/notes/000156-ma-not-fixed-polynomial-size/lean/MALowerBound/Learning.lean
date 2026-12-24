import MALowerBound.Learning.Efficiency
import Shared.Probability.Concentration.Hoeffding

/-!
# Learning polynomials with few random bits (Section 8)

A polynomial of low degree that has a description of length `S` can be evaluated everywhere from a table of its values
at polynomially many points. The learner uses nonadaptive queries to NP, and its number of coins grows only with the
square of `log S`. It neither receives a description nor searches for one.

The learner is defined in `Learning/Learner.lean`, and its cost is bounded in `Learning/Efficiency.lean`. Here we show
that it is right. One value in every batch is predicted, so for a good seed a fraction `1 / 2T` of all points are on
their lists. One of the seeds that are tried is likely to be good. List recovery then gives every value.
-/

noncomputable section

namespace MALowerBound

open Complexity Finset Prediction

variable {𝔽 : BinaryFields} {A : Lang} {π : Parameters} {f : Point 𝔽 π → 𝔽 π.κ}

/-- A seed is good for `f` if a fraction `1 / 2T` of all points are predicted in some place of it. -/
def IsGoodSeed (A : Lang) (π : Parameters) (f : Point 𝔽 π → 𝔽 π.κ) (z : Seed 𝔽 π.M π.κ) : Prop :=
  1 / (2 * π.T : ℝ) ≤ (unif _).pr fun x => ∃ s, f x ∈ predict A π f (writePoint z (placeNumber s) x) s

/-- Every seed has a place that is predicted, so some place is predicted for a fraction `1 / T` of the seeds. -/
theorem exists_good_place (described : HasDescription A π.S f) :
    ∃ s, 1 / (π.T : ℝ) ≤ (unif _).pr fun z => f (readPoint z (placeNumber s)) ∈ predict A π f z s := by
  have places : Fintype.card (Place π.S) = π.T := by simp only [Fintype.card_sum, Fintype.card_fin, Parameters.T]; omega
  refine (exists_le_of_sum_le univ_nonempty (le_trans ?_ (Law.pr_exists_le ..))).imp fun _ h => h.2
  refine le_trans ?_ (Law.pr_eq_one _ fun z => exists_mem_shortList described _).ge
  rw [sum_const, card_univ, places]
  simp [π.T_pos.ne']

/-- **Step 2.** By averaging, a fraction `1 / 2T` of the seeds are good. -/
theorem le_pr_goodSeed (described : HasDescription A π.S f) : 1 / (2 * π.T : ℝ) ≤ (unif _).pr (IsGoodSeed A π f) := by
  obtain ⟨s, often⟩ := exists_good_place described
  have pos : (0 : ℝ) < π.T := Nat.cast_pos.2 π.T_pos
  rw [← pr_unif_comp (law_writePoint (placeNumber s)), pr_unif_prod] at often
  simp only [readPoint_writePoint] at often
  have average := often.trans <| Law.ex_le_add_pr _ (bad := IsGoodSeed A π f) (c := 1 / (2 * π.T)) (by positivity)
    (fun _ => Law.pr_le_one ..) fun z bad => le_trans (Law.pr_mono _ fun x h => ⟨s, h⟩) (not_le.1 bad).le
  have halves : 1 / (π.T : ℝ) = 1 / (2 * π.T) + 1 / (2 * π.T) := by field_simp; ring
  linarith

/-- **Step 3.** By Chebyshev's inequality, one of the `R` seeds on a random line is likely to be good. -/
theorem pr_no_goodSeed_le (described : HasDescription A π.S f) :
    ((unif _).pr fun line => ¬∃ k < π.R, IsGoodSeed A π f (seed π line k)) ≤ 1 / (4 * (π.J + 1)) := by
  classical
  have pos : (0 : ℝ) < π.T := Nat.cast_pos.2 π.T_pos
  have expected : (#(range π.R) * (1 / (2 * π.T)) : ℝ) = 4 * (π.J + 1) := by
    rw [card_range, Parameters.R]
    push_cast
    field_simp
    ring
  have small {k} (h : k ∈ range π.R) := (mem_range.1 h).trans_le π.R_le_card
  have rare := pr_few_hits_le (s := range π.R) (a := fun _ => 1) (b := element 𝔽 π.κ) (δ := 1) (fun _ _ => one_ne_zero)
    (fun k hk k' hk' ne eq => ne (element_inj (small hk) (small hk') (mul_left_cancel₀ one_ne_zero eq.symm))) _
    (le_pr_goodSeed described) (by rw [expected]; positivity) ⟨one_pos, le_rfl⟩
  simp only [expected, one_smul, sub_self, zero_mul, one_pow, one_mul] at rare
  refine le_trans (Law.pr_mono _ fun line none => ?_) rare
  exact (Nat.cast_eq_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 fun k hk h => none ⟨k, mem_range.1 hk, h⟩))).le

/-- The field is so large that even the pooled lists are short enough for list recovery. -/
theorem card_pooled_le (line) (x : Point 𝔽 π) :
    1600 * (π.D + 1) * (2 * π.T) ^ 2 * #(pooled A π line f x) ≤ Fintype.card (𝔽 π.κ) :=
  calc _ ≤ 1600 * (π.D + 1) * (2 * π.T) ^ 2 * (#(univ : Finset (Fin π.R × Place π.S)) * (π.T * 2 ^ (π.h + 1))) :=
        Nat.mul_le_mul_left _ (card_biUnion_le_card_mul _ _ _ fun _ _ => card_shortList_le ..)
    _ = π.admissible * 2 ^ (π.h + 1) := by
        simp only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Parameters.admissible,
          Parameters.T]
        ring
    _ ≤ _ := by rw [BinaryFields.card_eq, π.card_eq_sq]; exact Nat.mul_le_mul_right _ π.admissible_le_root

/-- At most one element has a majority, so the sum that defines `majority` picks it out. -/
theorem majority_eq {votes : Fin π.N → Finset (𝔽 π.κ)} {σ : 𝔽 π.κ} (most : π.N < 2 * #{n | votes n = {σ}}) :
    majority π votes = σ := by
  refine (sum_eq_single σ (fun σ' _ ne => ite_eq_right ?_) (by simp)).trans (ite_eq_left most)
  have rest : #{n | votes n = {σ'}} ≤ #({n | votes n = {σ}} : Finset _)ᶜ :=
    card_le_card fun n => by simp +contextual [ne]
  rw [card_compl, Fintype.card_fin] at rest
  omega

/-- **Step 4.** With a good seed, each curve is right with probability `3 / 4`. By Hoeffding's inequality, the majority
is wrong at a given point with probability at most `q ^ -(M + 1)`. -/
theorem pr_evaluate_ne_le (degree : HasDegreeLE f π.D) {line} (good : ∃ k < π.R, IsGoodSeed A π f (seed π line k))
    (p : Point 𝔽 π) :
    ((unif _).pr fun curves => evaluate A π (line, curves) f p ≠ f p) ≤ 1 / (2 ^ (π.κ + 1)) ^ (π.M + 1) := by
  obtain ⟨k, hk, good⟩ := good
  have often : 1 / ((2 * π.T : ℕ) : ℝ) ≤ (unif _).pr fun x => f x ∈ pooled A π line f x := by
    push_cast
    exact le_trans good (Law.pr_mono _ fun x ⟨s, h⟩ => mem_biUnion.2 ⟨(⟨k, hk⟩, s), mem_univ _, h⟩)
  have each : 3 / 4 ≤ (unif _).pr fun ω => vote A π line f p ω = {f p} :=
    list_recovery π.D.succ_pos (Nat.mul_pos two_pos π.T_pos) (by have := π.T_le_card; rw [BinaryFields.card_eq]; omega)
      (degree.mono π.D.le_succ) (card_pooled_le line) often p
  rw [unif_pi]
  calc _ ≤ _ := Law.pr_mono _ fun curves wrong => (not_lt.1 (mt majority_eq wrong)).trans (Fintype.card_fin _).ge
    _ ≤ Real.exp (-(2 * Fintype.card (Fin π.N) * (1 / 4) ^ 2)) :=
        Law.hoeffding_majority (ε := 1 / 4) (fun _ : Fin π.N => unif _) (fun _ ω => vote A π line f p ω = {f p})
          (fun _ => le_trans (by norm_num) each) (by norm_num)
    _ = 1 / Real.exp 1 ^ ((π.κ + 1) * (π.M + 1)) := by
        rw [← Real.exp_nat_mul, one_div (Real.exp _), ← Real.exp_neg, Fintype.card_fin, Parameters.N]
        push_cast
        congr 1
        ring
    _ ≤ _ := by
        rw [← pow_mul]
        gcongr
        exact Real.exp_one_gt_two.le

/-- One polynomial is learned, except with probability `1 / 2(J + 1)`. -/
theorem pr_not_learned_le (degree : HasDegreeLE f π.D) (described : HasDescription A π.S f) :
    ((unif (Coins 𝔽 π)).pr fun ρ => evaluate A π ρ f ≠ f) ≤ 1 / (2 * (π.J + 1)) := by
  have everywhere (line) (good : ∃ k < π.R, IsGoodSeed A π f (seed π line k)) := calc
    ((unif _).pr fun curves => evaluate A π (line, curves) f ≠ f)
      ≤ Fintype.card (Point 𝔽 π) * (1 / (2 ^ (π.κ + 1)) ^ (π.M + 1)) :=
        (Law.pr_mono _ fun _ => Function.ne_iff.1).trans
          (Law.pr_exists_le_card_mul_const _ (pr_evaluate_ne_le degree good))
    _ = 1 / 2 ^ (π.κ + 1) := by
        rw [Fintype.card_fun, BinaryFields.card_eq, Fintype.card_fin, pow_succ _ π.M]
        push_cast
        field_simp
    _ ≤ 1 / (4 * (π.J + 1)) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast π.J_le_card)
  have halves : 1 / (2 * (π.J + 1) : ℝ) = 1 / (4 * (π.J + 1)) + 1 / (4 * (π.J + 1)) := by field_simp; ring
  rw [pr_unif_prod, halves]
  exact (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..)
    fun line h => everywhere line (not_not.1 h)).trans (add_le_add le_rfl (pr_no_goodSeed_le described))

/-- **Proposition 8.4(c).** Take at most `J` polynomials of degree at most `D` that have descriptions of length `S`.
With probability at least `1 / 2`, the learner computes every value of each of them from its table. -/
theorem learning {ι : Type} (s : Finset ι) (f : ι → Point 𝔽 π → 𝔽 π.κ) (few : #s ≤ π.J)
    (degree : ∀ j ∈ s, HasDegreeLE (f j) π.D) (described : ∀ j ∈ s, HasDescription A π.S (f j)) :
    1 / 2 ≤ (unif (Coins 𝔽 π)).pr fun ρ => ∀ j ∈ s, learn A π ρ ((samples π ρ).map (f j)) = f j := by
  have fail := Law.pr_exists_mem_le_card_mul _ s fun j h => pr_not_learned_le (degree j h) (described j h)
  have total : (#s * (1 / (2 * (π.J + 1))) : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_le (α := ℝ)).2 few]
  have complement := (unif (Coins 𝔽 π)).pr_not fun ρ => ∃ j ∈ s, evaluate A π ρ (f j) ≠ f j
  simp only [not_exists, not_and, not_not] at complement
  simp only [learn_eq_evaluate]
  linarith

end MALowerBound
