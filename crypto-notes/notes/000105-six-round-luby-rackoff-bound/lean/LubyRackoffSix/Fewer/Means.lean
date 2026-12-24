import LubyRackoffSix.Fewer.UniformAnswers
import LubyRackoffSix.Middle.FourRounds

/-!
# A typical transcript of five rounds

The first round function is revealed after the last query. In the ideal world it is uniform and independent of the answers. Here
we bound the means of `S, W, C` and `S', W', C'` in that world, and apply Proposition 6.2 to the other four rounds. These are
Steps 1 to 5 in the proof of Theorem 5.3.
-/

noncomputable section
namespace LubyRackoffSix
open Finset Function

variable {G H : Type} {q : ℕ} {N : ℝ}

/-- The words `x₁, x₂, x₅, x₆` of all the queries. -/
structure MiddleWords (G H : Type) (q : ℕ) where
  a : Fin q → H
  l : Fin q → G
  r : Fin q → H
  b : Fin q → G

private theorem forced_parts_nonneg [Group G] (a : Fin q → G) (l : Fin q → H) (r : Fin q → G) :
    0 ≤ 2 * forcedByOne a l r + forcedByReversal a l r + forcedByTwo a l r := by
  unfold forcedByOne forcedByReversal forcedByTwo
  positivity

private theorem agreements_le_all_pairs (v : Fin q → H) : (agreements v : ℝ) ≤ q ^ 2 :=
  (agreements_eq_sum v).trans_le ((sum_le_sum fun _ _ => sum_le_sum fun _ _ => ind_le_one _).trans (by simp [sq]))

/-- A pair collides at `l` with probability at most `1/N`, whereas in a constant word all pairs collide. -/
private theorem ex_relatedness_le_all_pairs [Group G] [Fintype G] [Fintype H] {u : Fin q → G} {a : Fin q → H}
    (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) (r : Fin q → H) :
    ((nextWords u a).ex fun l => relatedness r l) ≤ relatedness r (fun _ => ()) / N := by
  simp only [relatedness, Law.ex_sum, Law.ex_mul_const, ex_ind, pr_const_and, sum_div, and_true]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact (mul_le_mul_of_nonneg_right (ind_mul_le_ind_mul (pr_collide_le h pos large)) (by positivity)).trans_eq (by ring)

namespace Strategy

variable [Group G] [Group H] [Fintype G] [Fintype H] (s : Strategy (G × H) (H × G) q)

/-- The words `l` after a random first round, if the answers are `ω`. -/
abbrev afterFirstRound (ω : Fin q → H × G) : Law (Fin q → G) := nextWords (fun i => (s.query ω i).1) fun i => (s.query ω i).2

/-- The ideal world: draw uniform answers, and then the first round function. -/
def idealWords : Law (MiddleWords G H q) :=
  (unif _).bind fun ω => (s.afterFirstRound ω).map fun l => ⟨fun i => (s.query ω i).2, l, firstHalves ω, secondHalves ω⟩

variable (pos : 0 < N) (largeG : N ≤ Fintype.card G) (largeH : N ≤ Fintype.card H) (few : 24 * q ≤ N)
include pos

include s largeH in
theorem ex_agreements_firstHalves_le : ((unif (Fin q → H × G)).ex fun ω => agreements (firstHalves ω)) ≤ q ^ 2 / N := by
  simpa only [one_mul] using ex_agreements_mul_firstHalves_le s pos largeH fun _ => 1

include largeG largeH

/-- Step 1: the hypotheses of Proposition 6.2 rarely fail. -/
theorem pr_degenerate_le :
    (s.idealWords.pr fun w => ¬(Distinct w.a w.l ∧ Distinct w.r w.b ∧ Distinct w.l w.r)) ≤ 3 / 2 * (q / N) ^ 2 := by
  have inputs : ∀ w ∈ s.idealWords.support, Distinct w.a w.l := by
    simp only [idealWords, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨ω, -, l, hl, rfl⟩
    exact (Distinct.of_injective (s.distinct ω)).next hl
  have outputs : (s.idealWords.pr fun w => ¬Distinct w.r w.b) ≤ q ^ 2 / (N * N) := calc
    _ ≤ (unif (Fin q → H × G)).pr fun ω => ¬Injective ω :=
      Law.ex_mono _ fun ω => (s.afterFirstRound ω).ex_le_const fun _ => ind_mono (mt Distinct.of_injective)
    _ ≤ q ^ 2 / (Fintype.card H * Fintype.card G) := by simpa using pr_not_injective (ι := Fin q) (α := H × G)
    _ ≤ q ^ 2 / (N * N) := by gcongr
  have apart : (s.idealWords.pr fun w => ¬Distinct w.l w.r) ≤ q ^ 2 / N / (2 * N) := calc
    _ ≤ (unif (Fin q → H × G)).ex fun ω => agreements (firstHalves ω) / (2 * N) :=
      Law.ex_mono _ fun ω => pr_not_distinct_le (.of_injective (s.distinct ω)) pos largeG _
    _ ≤ _ := by grw [Law.ex_div_const, s.ex_agreements_firstHalves_le pos largeH]
  calc _ ≤ s.idealWords.pr fun w => ¬Distinct w.r w.b ∨ ¬Distinct w.l w.r :=
        Law.pr_mono_support _ fun w hw h => not_and_or.1 fun rest => h ⟨inputs w hw, rest⟩
    _ ≤ _ := (Law.pr_or_le _ _ _).trans ((add_le_add outputs apart).trans_eq (by ring))

include few

/-- Step 3: the number `C`. -/
theorem ex_forcedCollisions_inputs_le : (s.idealWords.ex fun w => forcedCollisions w.a w.l w.r) ≤ 3.17 * (q ^ 2 / N) := by
  have small : q / N ≤ 1 / 24 := by rw [div_le_iff₀ pos]; linarith
  let a ω i := (s.query ω i).2
  calc _ ≤ (unif _).ex fun ω =>
        2 * (q / N * (q + (agreements (fun i => (a ω i)⁻¹ * firstHalves ω i) + agreements (firstHalves ω)) / 2)) +
          ∑ i, ∑ j, 𝟙[i ≠ j ∧ firstHalves ω j = (a ω j * (a ω i)⁻¹) ^ 2 * firstHalves ω i] +
          (q / N) ^ 2 * (q + agreements fun i => (a ω i)⁻¹ * firstHalves ω i) := Law.ex_mono _ fun ω => ?firstRound
    _ ≤ 2 * (q / N * (q + (q ^ 2 / N + q ^ 2 / N) / 2)) + q ^ 2 / N + (q / N) ^ 2 * (q + q ^ 2 / N) := ?answers
    _ = ((2 + q / N) * (1 + q / N) + 1) * (q ^ 2 / N) := by ring
    _ ≤ ((2 + 1 / 24) * (1 + 1 / 24) + 1) * (q ^ 2 / N) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  case firstRound =>
    have inputs := Distinct.of_injective (s.distinct ω)
    have one := ex_forcedByOne_le inputs pos largeG (firstHalves ω)
    have two := ex_forcedByTwo_le inputs pos largeG (firstHalves ω)
    have three := Law.ex_le_const_support _ fun l hl => forcedByReversal_le (inputs.next hl) (firstHalves ω)
    refine (Law.ex_mono_support _ fun l hl => forcedCollisions_le (inputs.next hl) (firstHalves ω)).trans ?_
    rw [Fintype.card_fin] at one two
    rw [Law.ex_add, Law.ex_add, Law.ex_const_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left one zero_le_two) three) two
  case answers =>
    have quotients := ex_agreements_mul_firstHalves_le s pos largeH fun x => x.2⁻¹
    have words := s.ex_agreements_firstHalves_le pos largeH
    have reversals := ex_related_pairs_le s pos largeH fun x y => (y.2 * x.2⁻¹) ^ 2
    simp only [Law.ex_add, Law.ex_const_mul, Law.ex_div_const, Law.ex_const, a]
    gcongr

/-- Step 4: the number `C'`, which matters only if the answers are distinct. -/
theorem ex_forcedCollisions_outputs_le :
    (s.idealWords.ex fun w => 𝟙[Distinct w.b w.r] * forcedCollisions w.b w.r w.l) ≤ 3.3 * (q ^ 2 / N) := by
  have small : q / N ≤ 1 / 24 := by rw [div_le_iff₀ pos]; linarith
  have oneAndThree : (s.idealWords.ex fun w => 2 * forcedByOne w.b w.r w.l + forcedByReversal w.b w.r w.l) ≤
      3 * (1 + q / N) * (q ^ 2 / N) := by
    refine (Law.ex_mono _ fun ω =>
      ex_forcedByOne_add_reversal_le (.of_injective (s.distinct ω)) pos largeG (secondHalves ω) (firstHalves ω)).trans ?_
    grw [Law.ex_const_mul, Fintype.card_fin, s.ex_agreements_firstHalves_le pos largeH]
  have two : (s.idealWords.ex fun w => forcedByTwo w.b w.r w.l) ≤ ((q / N) ^ 2 + 4 * (q / N)) * (q ^ 2 / N) :=
    (Law.ex_comm _ (unif (H → G)) _).trans_le <| Law.ex_le_const _ fun f =>
      ex_forcedByTwo_answers_le s pos largeG largeH fun x => x.1 * f x.2
  calc _ ≤ s.idealWords.ex fun w => 2 * forcedByOne w.b w.r w.l + forcedByReversal w.b w.r w.l + forcedByTwo w.b w.r w.l :=
        Law.ex_mono _ fun w => (ind_mul_le_ind_mul (forcedCollisions_le · w.l)).trans
          (mul_le_of_le_one_left (forced_parts_nonneg _ _ _) (ind_le_one _))
    _ ≤ (3 * (1 + q / N) + ((q / N) ^ 2 + 4 * (q / N))) * (q ^ 2 / N) := by rw [Law.ex_add]; linarith
    _ ≤ (3 * (1 + 1 / 24) + ((1 / 24) ^ 2 + 4 * (1 / 24))) * (q ^ 2 / N) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Step 2 for `S` and `W`: given the answers, Lemma 7.2 applies to the first round. -/
theorem ex_badLuck_inputs_le : (s.idealWords.ex fun w => badLuck w.a w.l w.r) ≤ 37.7 * (q ^ 2 / N) := by
  have few' : 24 * Fintype.card (Fin q) ≤ N := by rwa [Fintype.card_fin]
  have S : (s.idealWords.ex fun w => crowding w.l) ≤ _ :=
    Law.ex_le_const (unif _) fun ω => ex_crowding_le (.of_injective (s.distinct ω)) pos largeG few'
  have W : (s.idealWords.ex fun w => relatedness w.l w.r) ≤ _ :=
    Law.ex_mono (unif _) fun ω => ex_relatedness_le (.of_injective (s.distinct ω)) pos largeG few' (firstHalves ω)
  simp only [badLuck, Law.ex_add, Law.ex_const_mul, Fintype.card_fin] at S W ⊢
  linarith [s.ex_agreements_firstHalves_le pos largeH, s.ex_forcedCollisions_inputs_le pos largeG largeH few,
    show 0 ≤ q ^ 2 / N by positivity]

/-- Step 2 for `S'` and `W'`: Lemma 7.2 applies to the uniform words `r`. -/
theorem ex_badLuck_outputs_le :
    (s.idealWords.ex fun w => 𝟙[Distinct w.b w.r] * badLuck w.b w.r w.l) ≤ 37.7 * (q ^ 2 / N) := by
  have few' : 24 * Fintype.card (Fin q) ≤ N := by rwa [Fintype.card_fin]
  have fresh := distinct_id fun _ : Fin q => (1 : H)
  have S : (s.idealWords.ex fun w => crowding w.r) ≤ 3.05 * (q ^ 2 / N) := by
    simpa [idealWords] using (ex_firstHalves (G := G) crowding).trans_le (ex_crowding_le fresh pos largeH few')
  have W : (s.idealWords.ex fun w => relatedness w.r w.l) ≤ 1.67 * (q ^ 2 / N) := calc
    _ ≤ (unif (Fin q → H × G)).ex fun ω => relatedness (firstHalves ω) (fun _ => ()) / N :=
      Law.ex_mono _ fun ω => ex_relatedness_le_all_pairs (.of_injective (s.distinct ω)) pos largeG _
    _ ≤ _ := by
      grw [Law.ex_div_const, ex_firstHalves (relatedness · fun _ => ()), ex_relatedness_le fresh pos largeH few',
        agreements_le_all_pairs, mul_div_assoc]
  calc _ ≤ s.idealWords.ex fun w =>
        8 * crowding w.r + 5 * relatedness w.r w.l + 3 / 2 * (𝟙[Distinct w.b w.r] * forcedCollisions w.b w.r w.l) :=
        Law.ex_mono _ fun w => by
          unfold badLuck
          linarith [mul_le_of_le_one_left (crowding_nonneg w.r) (ind_le_one (Distinct w.b w.r)),
            mul_le_of_le_one_left (relatedness_nonneg w.r w.l) (ind_le_one (Distinct w.b w.r))]
    _ ≤ _ := by
      simp only [Law.ex_add, Law.ex_const_mul]
      linarith [s.ex_forcedCollisions_outputs_le pos largeG largeH few]

omit pos largeG largeH few in
/-- **Step 5.** On average over the ideal world, rounds 2 to 5 fall short by at most `97ρ²`. -/
theorem ex_shortfall_le (few : 24 * q ≤ halfSize G H) :
    (s.idealWords.ex fun w => shortfall (middleRatio w.a w.l w.r w.b)) ≤ 97 * (q / halfSize G H) ^ 2 := by
  have middle (w : MiddleWords G H q) := four_middle_rounds (a := w.a) (l := w.l) (r := w.r) (b := w.b)
  simp only [Fintype.card_fin, halfSize_comm (G := H), few, true_implies] at middle
  have pos : (0 : ℝ) < halfSize G H := Nat.cast_pos.2 halfSize_pos
  have largeG : (halfSize G H : ℝ) ≤ Fintype.card G := Nat.cast_le.2 halfSize_le_left
  have largeH : (halfSize G H : ℝ) ≤ Fintype.card H := Nat.cast_le.2 halfSize_le_right
  replace few : 24 * (q : ℝ) ≤ halfSize G H := by exact_mod_cast few
  generalize (halfSize G H : ℝ) = N at *
  calc _ ≤ s.idealWords.ex fun w => 𝟙[¬(Distinct w.a w.l ∧ Distinct w.r w.b ∧ Distinct w.l w.r)] +
        (20 * (q / N) ^ 2 + (badLuck w.a w.l w.r + 𝟙[Distinct w.b w.r] * badLuck w.b w.r w.l) / N) := Law.ex_mono _ fun w => ?_
    _ ≤ 3 / 2 * (q / N) ^ 2 + (20 * (q / N) ^ 2 + (37.7 * (q ^ 2 / N) + 37.7 * (q ^ 2 / N)) / N) := by
      simp only [Law.ex_add, Law.ex_div_const, Law.ex_const, ex_ind]
      grw [s.pr_degenerate_le pos largeG largeH, s.ex_badLuck_inputs_le pos largeG largeH few,
        s.ex_badLuck_outputs_le pos largeG largeH few]
    _ = 96.9 * (q / N) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have nonneg : 0 ≤ 20 * (q / N) ^ 2 + (badLuck w.a w.l w.r + 𝟙[Distinct w.b w.r] * badLuck w.b w.r w.l) / N :=
    add_nonneg (by positivity)
      (div_nonneg (add_nonneg (badLuck_nonneg ..) (mul_nonneg (ind_nonneg _) (badLuck_nonneg ..))) pos.le)
  refine max_le ?_ (add_nonneg (ind_nonneg _) nonneg)
  by_cases good : Distinct w.a w.l ∧ Distinct w.r w.b ∧ Distinct w.l w.r
  · rw [ind_neg (not_not.2 good), zero_add, ind_pos good.2.1.symm, one_mul]
    exact middle w good.1 good.2.1 good.2.2
  · rw [ind_pos good]
    linarith [middleRatio_nonneg w.a w.l w.r w.b]

end Strategy
end LubyRackoffSix
