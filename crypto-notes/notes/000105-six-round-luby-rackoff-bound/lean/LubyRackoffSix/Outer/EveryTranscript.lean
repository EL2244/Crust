import LubyRackoffSix.Statements
import LubyRackoffSix.Middle.FourRounds
import LubyRackoffSix.Outer.ForcedCollisions

/-!
# Bounds for every transcript (Theorem 5.2)

Write the inputs as `(u, a) = (x₀, x₁)` and the outputs as `(b, w) = (x₆, x₇)`. The first round, run forward, gives `l = x₂`, and
the last round, run backward, independently gives `r = x₅`. Proposition 6.2 bounds the probability that the four middle rounds
join `(a, l)` to `(r, b)`, and it remains to take the mean of that bound over `l` and `r`.
-/

noncomputable section
namespace LubyRackoffSix
open Finset Function

variable {G H ι : Type} [Group G] [Group H] [Fintype ι]

/-! ## The number `T` -/

private theorem agreements_pair_le {A B : Type} (v : ι → A) (w : ι → B) : (agreements fun i => (v i, w i)) ≤ agreements v := by
  rw [← Nat.cast_le (α := ℝ), agreements_eq_sum, agreements_eq_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => ind_mono fun e => ⟨e.1, congrArg Prod.fst e.2⟩

/-- `T ≤ 2 T₁`. -/
theorem alikePairs_le_inputs (x y : ι → G × H) : alikePairs x y ≤ 2 * agreements fun i => (x i).2 :=
  (add_le_add (min_le_left _ _) ((min_le_left _ _).trans (agreements_pair_le _ _))).trans (two_mul _).ge

/-- `T ≤ 2 T₆`. -/
theorem alikePairs_le_outputs (x y : ι → G × H) : alikePairs x y ≤ 2 * agreements fun i => (y i).1 :=
  (add_le_add ((min_le_right _ _).trans (agreements_pair_le _ _)) (min_le_right _ _)).trans (two_mul _).ge

/-- `T ≤ q²`, since no pair of distinct inputs is counted in both `T₁*` and `T₆*`. -/
theorem alikePairs_le_sq {x : ι → G × H} (hx : Injective x) (y : ι → G × H) : alikePairs x y ≤ Fintype.card ι ^ 2 := by
  refine (add_le_add (min_le_right _ _) (min_le_left _ _)).trans ((Nat.cast_le (α := ℝ)).1 ?_)
  simp only [Nat.cast_add, agreements_eq_sum, ← sum_add_distrib]
  refine (sum_le_sum fun i _ => sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans_eq (by simp [sq])
  by_cases both : (x i).2 = (x j).2 ∧ (y i).1 = (y j).1
  · rw [ind_neg (P := i ≠ j ∧ ((x i).2, _) = _) fun e => e.1 (hx (Prod.ext (by simpa [both] using e.2) both.1)), add_zero]
    exact ind_le_one _
  · obtain ne | ne := not_and_or.1 both <;> simp [ne, ind_le_one]

variable [Fintype G] [Fintype H]

/-! ## The mean over the two outer rounds -/

section
variable {u b : ι → G} {a w : ι → H} {N : ℝ}

/-- The mean of `C`. This is the only place where the transcript has to be typical. -/
private theorem ex_forcedCollisions_le (inputs : Distinct u a) (outputs : Distinct w b) (pos : 0 < N) (hG : N ≤ Fintype.card G)
    (hH : N ≤ Fintype.card H) (few : 24 * Fintype.card ι ≤ N) :
    ((nextWords w b).ex fun r => (nextWords u a).ex fun l => forcedCollisions a l r) ≤ 3.17 * (Fintype.card ι ^ 2 / N) +
      (Fintype.card ι / N) ^ 2 * min (agreements a : ℝ) (agreements fun i => (b i, (a i)⁻¹ * w i)) := by
  have hq : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hρ := div_nonneg hq pos.le
  have prescribed : ((nextWords w b).ex fun r => (nextWords u a).ex fun l => 2 * forcedByOne a l r + forcedByReversal a l r) ≤
      3 * (1 + Fintype.card ι / N) * (Fintype.card ι ^ 2 / N) := by
    rw [Law.ex_comm]
    refine (Law.ex_mono _ (ex_forcedByOne_add_reversal_le outputs pos hH a)).trans ?_
    rw [Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left (ex_agreements_le inputs pos hG) (by linarith)
  have two : ((nextWords w b).ex fun r => (nextWords u a).ex fun l => forcedByTwo a l r) ≤ (Fintype.card ι / N) ^ 2 *
      (Fintype.card ι + Fintype.card ι ^ 2 / N + min (agreements a : ℝ) (agreements fun i => (b i, (a i)⁻¹ * w i))) := by
    obtain e | e := min_choice (agreements a : ℝ) (agreements fun i => (b i, (a i)⁻¹ * w i)) <;> rw [e]
    · refine Law.ex_le_const _ fun r => (ex_forcedByTwo_le' inputs pos hG r).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      linarith [div_nonneg (sq_nonneg (Fintype.card ι : ℝ)) pos.le]
    · -- The words `a⁻¹ r` are what the last round makes of `(a⁻¹ w, b)`.
      have shifted : ((nextWords w b).ex fun r => agreements fun i => (a i)⁻¹ * r i) =
          (nextWords (fun i => (a i)⁻¹ * w i) b).ex fun r => agreements r := by simp only [nextWords, ex_law, mul_assoc]
      refine (Law.ex_mono _ (ex_forcedByTwo_le inputs pos hG)).trans ?_
      rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, shifted]
      exact mul_le_mul_of_nonneg_left
        (by linarith [ex_agreements_le_add (u := fun i => (a i)⁻¹ * w i) (a := b) pos hH]) (sq_nonneg _)
  have constant : (3 + Fintype.card ι / N) * (1 + Fintype.card ι / N) ≤ 3.17 := by
    have small : Fintype.card ι / N ≤ 1 / 24 := by rw [div_le_iff₀ pos]; linarith
    generalize Fintype.card ι / N = ρ at small hρ
    linarith [mul_le_mul_of_nonneg_left small hρ]
  refine (Law.ex_mono _ fun r => (Law.ex_mono_support _ fun l hl => forcedCollisions_le (inputs.next hl) r).trans_eq
    (Law.ex_add _ _ _)).trans ?_
  rw [Law.ex_add]
  refine ((add_le_add prescribed two).trans_eq (by ring)).trans
    (add_le_add (mul_le_mul_of_nonneg_right constant (div_nonneg (sq_nonneg _) pos.le)) le_rfl)

/-- The mean of `8S + 5W + 1.5C`. -/
private theorem ex_badLuck_le (inputs : Distinct u a) (outputs : Distinct w b) (pos : 0 < N) (hG : N ≤ Fintype.card G)
    (hH : N ≤ Fintype.card H) (few : 24 * Fintype.card ι ≤ N) :
    ((nextWords w b).ex fun r => (nextWords u a).ex fun l => badLuck a l r) ≤ 37.75 * (Fintype.card ι ^ 2 / N) +
      2 * ((Fintype.card ι / N) ^ 2 * min (agreements a : ℝ) (agreements fun i => (b i, (a i)⁻¹ * w i))) := by
  have S := ex_crowding_le inputs pos hG few
  have W := (nextWords w b).ex_mono (ex_relatedness_le inputs pos hG few)
  have C := ex_forcedCollisions_le inputs outputs pos hG hH few
  have T : 0 ≤ (Fintype.card ι / N) ^ 2 * min (agreements a : ℝ) (agreements fun i => (b i, (a i)⁻¹ * w i)) :=
    mul_nonneg (sq_nonneg _) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simp only [badLuck, Law.ex_add, Law.ex_const_mul, Law.ex_const] at W ⊢
  linarith [ex_agreements_le outputs pos hH, div_nonneg (sq_nonneg (Fintype.card ι : ℝ)) pos.le]

/-- The mean of `1 - Π` is at most `96ρ² + 2ρ²T/N`. -/
theorem ex_middleRatio_ge (few : 24 * Fintype.card ι ≤ halfSize G H) (inputs : Distinct u a) (outputs : Distinct w b) :
    1 - 96 * (Fintype.card ι / halfSize G H : ℝ) ^ 2 -
        2 * (Fintype.card ι / halfSize G H : ℝ) ^ 2 * alikePairs (fun i => (u i, a i)) (fun i => (b i, w i)) / halfSize G H ≤
      (nextWords w b).ex fun r => (nextWords u a).ex fun l => middleRatio a l r b := by
  have pos : (0 : ℝ) < halfSize G H := Nat.cast_pos.2 halfSize_pos
  have hG : (halfSize G H : ℝ) ≤ Fintype.card G := Nat.cast_le.2 halfSize_le_left
  have hH : (halfSize G H : ℝ) ≤ Fintype.card H := Nat.cast_le.2 halfSize_le_right
  have few' : 24 * (Fintype.card ι : ℝ) ≤ halfSize G H := by exact_mod_cast few
  -- Proposition 6.2 applies unless two queries agree in both `l` and `r`.
  have middle r (hr : r ∈ (nextWords w b).support) l (hl : l ∈ (nextWords u a).support) : 1 - middleRatio a l r b ≤
      𝟙[¬Distinct l r] + (20 * (Fintype.card ι / halfSize G H) ^ 2 + (badLuck a l r + badLuck b r l) / halfSize G H) := by
    by_cases apart : Distinct l r
    · rw [halfSize_comm] at few ⊢
      exact le_add_of_nonneg_of_le (ind_nonneg _) (four_middle_rounds few (inputs.next hl) (outputs.next hr).symm apart)
    · exact le_add_of_le_of_nonneg ((sub_le_self _ (middleRatio_nonneg a l r b)).trans (ind_pos apart).ge) <|
        add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (div_nonneg (add_nonneg (badLuck_nonneg a l r) (badLuck_nonneg b r l)) pos.le)
  have mean := Law.ex_mono_support _ fun r hr => Law.ex_mono_support _ (middle r hr)
  simp only [Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_div_const, ex_ind] at mean
  have apart := (((nextWords w b).ex_mono (pr_not_distinct_le inputs pos hG)).trans_eq (Law.ex_div_const _ _ _)).trans
    (div_le_div_of_nonneg_right (ex_agreements_le outputs pos hH) (mul_pos two_pos pos).le)
  have luck := div_le_div_of_nonneg_right (add_le_add (ex_badLuck_le inputs outputs pos hG hH few')
    ((Law.ex_comm _ _ _).trans_le (ex_badLuck_le outputs inputs pos hH hG few'))) pos.le
  rw [sub_sub, sub_le_comm]
  refine (mean.trans (add_le_add apart (add_le_add le_rfl luck))).trans_eq ?_
  simp only [alikePairs, Nat.cast_add, Nat.cast_min, min_comm (agreements b : ℝ)]
  ring

end

/-! ## Six and seven rounds -/

variable {x y : ι → G × H}

/-- **Theorem 5.2** for six rounds, with the queries indexed by any finite type. -/
theorem transcriptProb_six_ge (few : 24 * Fintype.card ι ≤ halfSize G H) (hx : Injective x) (hy : Injective y) :
    (1 - 96 * (Fintype.card ι / halfSize G H : ℝ) ^ 2 -
        2 * (Fintype.card ι / halfSize G H : ℝ) ^ 2 * alikePairs x y / halfSize G H) / Fintype.card (G × H) ^ Fintype.card ι ≤
      transcriptProb (Ψ₆ G H) x y := by
  have outer : transcriptProb (Ψ₆ G H) x y =
      (nextWords (fun i => (y i).2) fun i => (y i).1).ex fun r => (nextWords (fun i => (x i).1) fun i => (x i).2).ex fun l =>
        transcriptProb (Ψ₄ H G) (fun i => ((x i).2, l i)) fun i => (r i, (y i).1) :=
    transcriptProb_last_round (randomRound G H ≫ Ψ₄ H G) x (fun i => (y i).1) fun i => (y i).2
  rw [div_le_iff₀' (pow_pos (Nat.cast_pos.2 Fintype.card_pos) _), outer]
  refine (ex_middleRatio_ge few (.of_injective hx) (Distinct.of_injective hy).symm).trans_eq ?_
  simp only [middleRatio, Law.ex_const_mul, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card G : ℝ)]

/-- The remark after Theorem 5.2: whatever the transcript is, the term with `T` is at most `2q⁴/N³`. -/
theorem transcriptProb_six_ge_worst_case (few : 24 * Fintype.card ι ≤ halfSize G H) (hx : Injective x) (hy : Injective y) :
    (1 - 96 * Fintype.card ι ^ 2 / halfSize G H ^ 2 - 2 * Fintype.card ι ^ 4 / halfSize G H ^ 3 : ℝ) /
      Fintype.card (G × H) ^ Fintype.card ι ≤ transcriptProb (Ψ₆ G H) x y := by
  have T : (alikePairs x y : ℝ) ≤ Fintype.card ι ^ 2 := by exact_mod_cast alikePairs_le_sq hx y
  refine (div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)).trans (transcriptProb_six_ge few hx hy)
  exact sub_le_sub (le_of_eq (by ring)) <| (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left T (mul_nonneg two_pos.le (sq_nonneg _))) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem every_transcript_six : EveryTranscriptSix := fun G H _ _ _ _ q few x y hx hy => by
  simpa only [Fintype.card_fin] using transcriptProb_six_ge (by rwa [Fintype.card_fin]) hx hy

/-- A seventh round, run backward, makes any outputs typical. -/
theorem every_transcript_seven : EveryTranscriptSeven := fun G H _ _ _ _ q few x y hx hy => by
  intro ρ
  have pos : (0 : ℝ) < halfSize G H := Nat.cast_pos.2 halfSize_pos
  have small : ρ ^ 2 ≤ (1 / 24) ^ 2 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg q) pos.le)
    ((div_le_iff₀ pos).2 (by linarith [show 24 * (q : ℝ) ≤ halfSize G H by exact_mod_cast few])) 2
  have outputs := (Distinct.of_injective hy).symm
  let last := nextWords (fun i => (y i).2) fun i => (y i).1
  have typical : (last.ex fun x₆ => alikePairs x fun i => (x₆ i, (y i).1)) / halfSize G H ≤ 2 * ρ ^ 2 := by
    have T (x₆ : Fin q → G) : (alikePairs x fun i => (x₆ i, (y i).1) : ℝ) ≤ 2 * agreements x₆ := by
      exact_mod_cast alikePairs_le_outputs x fun i => (x₆ i, (y i).1)
    have mean := ((last.ex_mono T).trans_eq (Law.ex_const_mul _ _ _)).trans
      (mul_le_mul_of_nonneg_left (ex_agreements_le outputs pos (Nat.cast_le.2 halfSize_le_left)) two_pos.le)
    exact (div_le_div_of_nonneg_right mean pos.le).trans_eq (by simp only [ρ, Fintype.card_fin]; ring)
  have six x₆ (h₆ : x₆ ∈ last.support) := every_transcript_six G H q few x (fun i => (x₆ i, (y i).1)) hx
    (outputs.next h₆).symm
  refine le_trans ?_ ((last.ex_mono_support six).trans (transcriptProb_last_round (Ψ₆ G H) x _ _).ge)
  simp only [Law.ex_div_const, Law.ex_sub, Law.ex_const, Law.ex_const_mul, mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  rw [show (q / halfSize G H : ℝ) = ρ from rfl]
  linarith [mul_le_mul_of_nonneg_left typical (sq_nonneg ρ), mul_le_mul_of_nonneg_left small (sq_nonneg ρ), sq_nonneg ρ]

/-- The earlier claim about every transcript (Appendix A): the loss `8q/N` is enough for six rounds if `q ≤ N^(2/3)`, and for
seven rounds always. -/
theorem earlier_transcript_bound {q : ℕ} (few : 24 * q ≤ halfSize G H) {x : Fin q → G × H} (hx : Injective x) :
    (q ^ 3 ≤ halfSize G H ^ 2 → ∀ y, Injective y →
      (1 - 8 * q / halfSize G H : ℝ) / Fintype.card (G × H) ^ q ≤ transcriptProb (Ψ₆ G H) x y) ∧
    ∀ y, Injective y → (1 - 8 * q / halfSize G H : ℝ) / Fintype.card (G × H) ^ q ≤ transcriptProb (Ψ₇ G H) x y := by
  have pos : (0 : ℝ) < halfSize G H := Nat.cast_pos.2 halfSize_pos
  have ρ0 : (0 : ℝ) ≤ q / halfSize G H := div_nonneg (Nat.cast_nonneg q) pos.le
  have ρ1 : 24 * (q / halfSize G H : ℝ) ≤ 1 := by rw [← mul_div_assoc, div_le_one pos]; exact_mod_cast few
  have square := mul_le_mul_of_nonneg_left ρ1 ρ0
  refine ⟨fun cube y hy => ?_, fun y hy => le_trans ?_ (every_transcript_seven G H q few x y hx hy)⟩
  · have worst := transcriptProb_six_ge_worst_case (by rwa [Fintype.card_fin]) hx hy
    rw [Fintype.card_fin] at worst
    refine le_trans (div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)) worst
    have cube : (q ^ 3 / halfSize G H ^ 2 : ℝ) ≤ 1 := (div_le_one (pow_pos pos 2)).2 (by exact_mod_cast cube)
    have fourth : (2 * q ^ 4 / halfSize G H ^ 3 : ℝ) = 2 * (q / halfSize G H * (q ^ 3 / halfSize G H ^ 2)) := by ring
    rw [fourth, mul_div_assoc, mul_div_assoc, ← div_pow]
    nlinarith only [square, ρ0, mul_le_mul_of_nonneg_left cube ρ0]
  · refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    rw [mul_div_assoc]
    nlinarith only [square, ρ0]

end LubyRackoffSix
