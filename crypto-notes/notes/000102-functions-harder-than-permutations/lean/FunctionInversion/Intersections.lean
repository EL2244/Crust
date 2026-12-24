import FunctionInversion.Intersections.Following

/-!
# Intersections of runs on a random function

Section 7. Pick two steps of a segment, and look at the runs for the points that they query. If the later point does not
lie in the run for the earlier, then its value is still uniform, and the two runs are unlikely to meet. So runs meet
only when the segment follows, and by Lemma 7.3 a segment of small overlap rarely does.

* `Intersections/LightRuns.lean`: Equation (7.1).
* `Intersections/Collisions.lean`: Equation (7.3), the step that fails for permutations.
* `Intersections/Merging.lean` and `Intersections/Following.lean`: the two steps of Lemma 7.3.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] [Setting]

/-- A sum over the steps of a tree is a sum over the points that it queries. -/
private theorem sum_steps (T : Tree U Y) (j : ℕ) (g : U → Y) (φ : U → ℝ) :
    ∑ s : Fin j, (T.query s g).elim 0 φ = ∑ x ∈ T.first j g, φ x := by
  rw [Fin.sum_univ_eq_sum_range (fun s => (T.query s g).elim 0 φ)]
  induction j with
  | zero => simp
  | succ j ih =>
    have new : T.first (j + 1) g \ T.first j g = (T.query j g).toFinset := by ext x; simp [T.query_eq_some]
    rw [sum_range_succ, ih, ← sum_sdiff (T.first_mono j.le_succ g), new, add_comm]
    cases T.query j g <;> simp

section
variable (ρ : Assignment U Y) (e : Location)

/-! ## Both samples may use the same function -/

/-- The light run for the free point that step `s` of the segment queries, if there is one. -/
def runOfStep (s : Fin t) (g : U → Y) : Finset U := ((segmentTree ρ e).query s g).elim ∅ fun x => lightRun ρ (g x) g

/-- The fraction of the pairs of steps whose runs meet on `g`. -/
def meetingFraction (g : U → Y) : ℝ := 𝐄 s : Fin t, 𝐄 s' : Fin t, 𝟙[Meets (runOfStep ρ e s' g) (runOfStep ρ e s g)]

theorem runOfStep_piecewise (s : Fin t) (f g : U → Y) :
    runOfStep ρ e s ((σ ρ e f).piecewise f g) = (offshoot ρ e f s).first L g := by
  rw [runOfStep, offshoot,
    ((segmentTree ρ e).query_determined s).on_piecewise (C := σ ρ e f) (Tree.first_mono _ s.2.le f)]
  cases h : (segmentTree ρ e).query s f with
  | none => rfl
  | some x => simp [lightRun, (σ ρ e f).piecewise_eq_of_mem f g ((Tree.mem_first _).2 ⟨s, s.2, h⟩)]

/-- `γ` is the expected fraction of pairs that meet, given the transcript. -/
theorem γ_eq_given (f : U → Y) : γ ρ e f = given (σ ρ e) (meetingFraction ρ e) f := by
  simp only [γ, meetChance, hitChance, given, meetingFraction, runOfStep_piecewise,
    (unif (U → Y)).ex_comm (unif (Fin t))]
  exact Law.ex_congr _ fun s => Law.ex_congr _ fun s' => ((Tree.adaptive _ L).pr_meets (Tree.adaptive _ L)).symm

/-! ## Runs meet by following or by luck -/

/-- Step `s'` queries a free point of the run of step `s`. -/
def FollowsAt (s s' : Fin t) (g : U → Y) : Prop := ∃ x, (segmentTree ρ e).query s' g = some x ∧ x ∈ runOfStep ρ e s g

/-- The run of step `s'` meets that of an earlier step, which it does not follow. -/
def MeetByLuck (s s' : Fin t) (g : U → Y) : Prop :=
  s < s' ∧ ¬FollowsAt ρ e s s' g ∧ Meets (runOfStep ρ e s' g) (runOfStep ρ e s g)

theorem ex_followsAt (g : U → Y) :
    𝐄 s : Fin t, 𝐄 s' : Fin t, 𝟙[FollowsAt ρ e s s' g] = followingPairs ρ e g / t / t := by
  have inner (s : Fin t) : ∑ s', 𝟙[FollowsAt ρ e s s' g] = #(σ ρ e g ∩ runOfStep ρ e s g) := by
    rw [← filter_mem_eq_inter, ← sum_ind, σ, ← sum_steps]
    exact sum_congr rfl fun s' _ => by cases h : (segmentTree ρ e).query s' g <;> simp [FollowsAt, h]
  have outer : ∑ s, (#(σ ρ e g ∩ runOfStep ρ e s g) : ℝ) = followingPairs ρ e g :=
    (sum_congr rfl fun s _ => by cases h : (segmentTree ρ e).query s g <;> simp [runOfStep, h]).trans
      (sum_steps (segmentTree ρ e) t g fun x => #(σ ρ e g ∩ lightRun ρ (g x) g))
  simp only [ex_unif, Fintype.card_fin, ← sum_div, inner, outer]

/-- Read the segment up to a later step, and then the run of step `s`. -/
theorem adaptive_with_runOfStep {s s' : Fin t} (lt : s < s') :
    Adaptive fun g => (segmentTree ρ e).first s' g ∪ runOfStep ρ e s g := fun f g agree => by
  have segment := fun x hx => agree x (mem_union_left _ hx)
  have run := fun x hx => agree x (mem_union_right _ hx)
  refine congrArg₂ (· ∪ ·) (Tree.adaptive _ _ f g segment) ?_
  simp only [runOfStep, ((segmentTree ρ e).query_determined s).mono (Tree.first_mono _ lt.le) f g segment] at run ⊢
  cases h : (segmentTree ρ e).query s f with
  | none => rfl
  | some x =>
    simp only [h, Option.elim_some, segment x ((Tree.mem_first _).2 ⟨s, lt, h⟩)] at run ⊢
    exact lightRun_adaptive ρ _ f g run

/-- Luck is rare, because the point of the later step is still unread. -/
theorem pr_meetByLuck (s s' : Fin t) : Pr[g : U → Y | MeetByLuck ρ e s s' g] ≤ 2 / (L : ℝ) ^ 4 := by
  by_cases lt : s < s'
  swap
  · rw [Law.pr_eq_zero _ fun g (h : MeetByLuck ρ e s s' g) => lt h.1]; positivity
  have small (g : U → Y) : #((segmentTree ρ e).first s' g ∪ runOfStep ρ e s g) < 2 * L := by
    have run : #(runOfStep ρ e s g) ≤ L := by
      cases h : (segmentTree ρ e).query s g <;> simp [runOfStep, h, card_lightRun]
    have segment := ((segmentTree ρ e).card_first s' g).trans_lt (s'.2.trans_le (Nat.cast_le.1 t_le_L))
    exact (card_union_le _ _).trans_lt (by omega)
  refine le_trans (Law.pr_mono _ ?_) ((pr_lightRun_of_unread_meets ρ (adaptive_with_runOfStep ρ e lt) small
    (((segmentTree ρ e).query_determined s').mono fun _ => subset_union_left)).trans_eq (by push_cast; field_simp))
  rintro g ⟨-, not_follows, meets⟩
  cases h : (segmentTree ρ e).query s' g with
  | none => simp [runOfStep, Meets, h] at meets
  | some x =>
    rw [runOfStep, h] at meets
    exact ⟨x, rfl, notMem_union.2 ⟨((Tree.query_eq_some _).1 h).2, fun hx => not_follows ⟨x, h, hx⟩⟩,
      meets.mono (Subset.refl _) subset_union_right⟩

/-- If the runs of two steps meet, then the steps are equal, or one follows the other, or they meet by luck. -/
theorem meetingFraction_le (g : U → Y) : meetingFraction ρ e g ≤
    2 * (followingPairs ρ e g / t / t) + (1 / t + 2 * 𝐄 s : Fin t, 𝐄 s' : Fin t, 𝟙[MeetByLuck ρ e s s' g]) := by
  have cases (s s' : Fin t) : 𝟙[Meets (runOfStep ρ e s' g) (runOfStep ρ e s g)] ≤ 𝟙[s' = s] +
      (𝟙[FollowsAt ρ e s s' g] + 𝟙[MeetByLuck ρ e s s' g] + (𝟙[FollowsAt ρ e s' s g] + 𝟙[MeetByLuck ρ e s' s g])) := by
    refine (ind_le_add fun meets => ?_).trans
      (add_le_add le_rfl ((ind_le_add id).trans (add_le_add (ind_le_add id) (ind_le_add id))))
    rcases lt_trichotomy s s' with lt | same | lt
    · exact .inr (.inl (or_iff_not_imp_left.2 fun h => ⟨lt, h, meets⟩))
    · exact .inl same.symm
    · exact .inr (.inr (or_iff_not_imp_left.2 fun h => ⟨lt, h, meets_comm.1 meets⟩))
  refine (Law.ex_mono _ fun s => Law.ex_mono _ (cases s)).trans_eq ?_
  have same (s : Fin t) : 𝐄 s' : Fin t, 𝟙[s' = s] = 1 / t := by rw [ex_ind, pr_unif_eq, Fintype.card_fin]
  simp only [Law.ex_add, same, Law.ex_const]
  rw [Law.ex_comm _ _ fun s s' => 𝟙[FollowsAt ρ e s' s g], Law.ex_comm _ _ fun s s' => 𝟙[MeetByLuck ρ e s' s g],
    ex_followsAt]
  ring

end

/-! ## The bound on γ -/

/-- Up to negligible terms, `γ` is the fraction of the pairs at which the segment follows. -/
theorem γ_le_followingPairs (ρ : Assignment U Y) {m : ℕ} (e : Fin (m + 1) → Location) (a : Fin (m + 1)) :
    𝐄 g : U → Y, χ ρ e a g * γ ρ (e a) g ≤
      2 / t / t * 𝐄 g : U → Y, χ ρ e a g * followingPairs ρ (e a) g + (1 / t + 2 * (2 / (L : ℝ) ^ 4)) :=
  calc 𝐄 g : U → Y, χ ρ e a g * γ ρ (e a) g
      = 𝐄 g : U → Y, χ ρ e a g * meetingFraction ρ (e a) g := by
        simp only [γ_eq_given, (σ_adaptive ρ (e a)).ex_mul_given (χ_determined ρ e a)]
    _ ≤ 𝐄 g : U → Y, (2 / t / t * (χ ρ e a g * followingPairs ρ (e a) g) +
          (1 / t + 2 * 𝐄 s : Fin t, 𝐄 s' : Fin t, 𝟙[MeetByLuck ρ (e a) s s' g])) := by
        refine Law.ex_mono _ fun g => (mul_le_mul_of_nonneg_left (meetingFraction_le ..) (ind_nonneg _)).trans ?_
        rw [mul_add]
        refine add_le_add (le_of_eq (by rw [χ]; ring)) (ind_mul_le ?_ fun _ => le_rfl)
        exact add_nonneg (one_div_pos.2 t_pos).le (mul_nonneg two_pos.le (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _))
    _ ≤ _ := by
        simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, (unif (U → Y)).ex_comm (unif (Fin t))]
        exact add_le_add le_rfl <| add_le_add le_rfl <| mul_le_mul_of_nonneg_left
          (Law.ex_le_const _ fun s => Law.ex_le_const _ (pr_meetByLuck ρ (e a) s)) two_pos.le

private theorem γ_arithmetic :
    2 / t / t * ((P : ℝ) ^ 5 * L * √(t : ℝ)) + (1 / t + 2 * (2 / (L : ℝ) ^ 4)) ≤ 1 / (P : ℝ) ^ 81 := by
  have root : √(t : ℝ) = (P : ℝ) ^ 109 := by rw [← Real.sqrt_sq (pow_pos P_pos 109).le, ← pow_mul, cast_t]
  have third {c : ℝ} {j : ℕ} (hc : 3 * c ≤ 10 ^ 6) (hj : 81 < j) : 3 * c / (P : ℝ) ^ j ≤ 1 / (P : ℝ) ^ 81 := by
    rw [div_le_div_iff₀ (pow_pos P_pos _) (pow_pos P_pos _), one_mul]; exact mul_pow_le_pow hc hj
  calc _ = (3 * 2 / (P : ℝ) ^ 82 + 3 * 1 / (P : ℝ) ^ 218 + 3 * 4 / (P : ℝ) ^ 960) / 3 := by
        rw [root, cast_t, cast_L]; field_simp; ring
    _ ≤ (1 / (P : ℝ) ^ 81 + 1 / (P : ℝ) ^ 81 + 1 / (P : ℝ) ^ 81) / 3 := by
        gcongr (?_ + ?_ + ?_) / 3 <;> exact third (by norm_num) (by norm_num)
    _ = _ := by ring

/-- **Lemma 7.4.** On a uniform extension, few segments have both a small overlap and a large `γ`. -/
theorem small_overlap_small_γ (ρ : Assignment U Y) {m : ℕ} (many : m₀ ≤ m) (e : Fin (m + 1) → Location) :
    𝐄 a : Fin (m + 1), Pr[g : U → Y | overlap ρ e a g ≤ β ∧ 1 / (P : ℝ) ^ 74 < γ ρ (e a) g] ≤ 1 / (P : ℝ) ^ 7 := by
  -- The mean of `γ` is governed by following, which Lemma 7.3 bounds.
  have mean : 𝐄 a : Fin (m + 1), 𝐄 g : U → Y, χ ρ e a g * γ ρ (e a) g ≤ 1 / (P : ℝ) ^ 81 := by
    refine (Law.ex_mono _ (γ_le_followingPairs ρ e)).trans (le_trans ?_ γ_arithmetic)
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (few_followingPairs ρ e many) (by positivity)) le_rfl
  -- Now apply Markov's inequality.
  have nonneg (a : Fin (m + 1)) (g : U → Y) : 0 ≤ χ ρ e a g * γ ρ (e a) g := mul_nonneg (ind_nonneg _) <|
    Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  calc _ ≤ 𝐄 a : Fin (m + 1), Pr[g : U → Y | 1 / (P : ℝ) ^ 74 < χ ρ e a g * γ ρ (e a) g] :=
        Law.ex_mono _ fun a => Law.pr_mono _ fun g h => by rw [χ, ind_pos h.1, one_mul]; exact h.2
    _ ≤ (𝐄 a : Fin (m + 1), 𝐄 g : U → Y, χ ρ e a g * γ ρ (e a) g) / (1 / (P : ℝ) ^ 74) := by
        rw [← Law.ex_div_const]
        exact Law.ex_mono _ fun a => Law.pr_gt_le _ (nonneg a) (by positivity)
    _ ≤ 1 / (P : ℝ) ^ 81 / (1 / (P : ℝ) ^ 74) := div_le_div_of_nonneg_right mean (by positivity)
    _ = 1 / (P : ℝ) ^ 7 := by field_simp

end FunctionInversion
