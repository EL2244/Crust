import SemiHonest.Deterministic.Rehearsal.Distance

/-!
# Some message reveals something

This is Lemma 8.15. Suppose that in every round two random inputs of the sender are close on average. Then a quiet round is
followed by quiet rounds, so nearly every run is quiet to the end. The transcript then says little about either input, and the
protocol cannot be computing a function that takes many values.
-/

noncomputable section
namespace SemiHonest.Deterministic.Setting
open Finset

variable {Z V M X Y O : Type} (s : Setting Z V M X Y O) {t : ℕ}

/-- A random input for each party, and a run on them. -/
def joint : Law ((Bool → X × Y) × Run Z V M) :=
  s.ρ.bind fun e => s.ρ.bind fun e' => (s.P e.1 e'.2).map fun ω => (fun i => bif i then e' else e, ω)

theorem ex_joint (i : Bool) (φ : X × Y → Run Z V M → ℝ) :
    (s.joint.ex fun w => φ (w.1 i) w.2) = s.ρ.ex fun e => (given s.P s.ρ i e).ex (φ e) := by
  cases i
  · rfl
  · exact Law.ex_comm s.ρ s.ρ fun e e' => (s.P e.1 e'.2).ex (φ e')

theorem ex_random (i : Bool) (h : Run Z V M → ℝ) : s.random.ex h = s.ρ.ex fun e => (given s.P s.ρ i e).ex h :=
  s.ex_joint i fun _ => h

variable [Finite V]

/-- The average distance between two random inputs of the sender of round `t`. -/
def spread (t : ℕ) : ℝ := s.ρ.ex fun e => s.ρ.ex fun z => s.distance t e z

/-- The probability that the first `n` rounds are all quiet, if each is tested with fresh coins. -/
def allQuiet (n : ℕ) (w : (Bool → X × Y) × Run Z V M) : ℝ := ∏ t ∈ range n, s.quiet t (w.1 (speaker t)) w.2

theorem allQuiet_succ (n : ℕ) (w) : s.allQuiet (n + 1) w = s.allQuiet n w * s.quiet n (w.1 (speaker n)) w.2 :=
  prod_range_succ _ _

theorem allQuiet_nonneg (n : ℕ) (w) : 0 ≤ s.allQuiet n w := prod_nonneg fun t _ => (s.test_quiet t _).nonneg _

theorem allQuiet_le_one (n : ℕ) (w) : s.allQuiet n w ≤ 1 :=
  prod_le_one₀ (fun t _ => (s.test_quiet t _).nonneg _) fun t _ => (s.test_quiet t _).le_one _

theorem allQuiet_le {n : ℕ} (lt : t < n) (w) : s.allQuiet n w ≤ s.quiet t (w.1 (speaker t)) w.2 :=
  (prod_anti_set_of_le_one₀ (fun t => (s.test_quiet t _).nonneg _) (fun t => (s.test_quiet t _).le_one _)
    (singleton_subset_iff.2 (mem_range.2 lt))).trans_eq (prod_singleton _ _)

/-- In the first round that is not quiet, either `U` accepts, or `L` errs, or the quiet rounds before it have ruled out many
inputs. -/
theorem one_sub_allQuiet_le {n : ℕ} (le : n ≤ s.R) (w) : 1 - s.allQuiet n w ≤
    ∑ t ∈ range n, (s.allQuiet t w * s.U t (w.1 (speaker t)) w.2 + s.ζ) +
      32 * ∑ t ∈ range n, s.quiet t (w.1 (speaker t)) w.2 * s.meanD t w.2 := by
  let alarm (t) := s.allQuiet t w * s.U t (w.1 (speaker t)) w.2 + s.ζ
  let strip (t) := s.quiet t (w.1 (speaker t)) w.2 * s.meanD t w.2
  have alarm_nonneg (t) : 0 ≤ alarm t := add_nonneg (mul_nonneg (s.allQuiet_nonneg t w) ((s.test_U t _).nonneg _)) s.ζ_pos.le
  have strip_nonneg (t) : 0 ≤ strip t := mul_nonneg ((s.test_quiet t _).nonneg _) ((s.test_meanD t).nonneg _)
  show _ ≤ ∑ t ∈ range n, alarm t + 32 * ∑ t ∈ range n, strip t
  suffices 1 - s.allQuiet n w ≤ ∑ t ∈ range n, alarm t ∨ 1 ≤ ∑ t ∈ range n, alarm t + 32 * ∑ t ∈ range n, strip t by
    rcases this with h | h <;> linarith [sum_nonneg (s := range n) fun t _ => strip_nonneg t, s.allQuiet_nonneg n w]
  induction n with
  | zero => simp [allQuiet]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    rcases ih (by omega) with before | before
    swap
    · exact .inr (by linarith [alarm_nonneg n, strip_nonneg n])
    rcases le_total (s.ruledOut n w.2) (1 / 32) with few | many
    · have : 1 - s.quiet n (w.1 (speaker n)) w.2 ≤ s.U n (w.1 (speaker n)) w.2 + s.ζ := by
        unfold quiet
        linarith [s.L_accepts (by omega) few,
          mul_le_of_le_one_left ((s.test_U n (w.1 (speaker n))).nonneg w.2) ((s.test_L n).le_one w.2)]
      have : s.allQuiet n w - s.allQuiet (n + 1) w ≤ alarm n := by
        simp only [alarm, allQuiet_succ]
        linarith [mul_le_mul_of_nonneg_left this (s.allQuiet_nonneg n w),
          mul_le_of_le_one_left s.ζ_pos.le (s.allQuiet_le_one n w)]
      exact .inl (by linarith)
    · have : s.allQuiet n w * s.ruledOut n w.2 ≤ ∑ t ∈ range n, strip t := by
        rw [ruledOut, mul_sum]
        exact sum_le_sum fun t lt => mul_le_mul_of_nonneg_right (s.allQuiet_le (mem_range.1 lt) w) ((s.test_meanD t).nonneg _)
      exact .inr (by linarith [alarm_nonneg n, strip_nonneg n, mul_le_mul_of_nonneg_left many (s.allQuiet_nonneg n w)])

/-- **Equation 8.6.** A quiet round rules out few inputs, because the real input is close to the typical one, and no input is
likely to rule itself out. -/
theorem ex_quiet_meanD_le (t : ℕ) :
    (s.joint.ex fun w => s.quiet t (w.1 (speaker t)) w.2 * s.meanD t w.2) ≤ s.τ + s.spread t := by
  rw [s.ex_joint (speaker t) fun e ω => s.quiet t e ω * s.meanD t ω]
  refine le_trans (s.ρ.ex_mono (ψ := fun e => s.ρ.ex fun z => s.τ + s.distance t e z) fun e => ?_) (by simp [Law.ex_add, spread])
  simp only [meanD, ← Law.ex_const_mul]
  rw [Law.ex_comm]
  refine s.ρ.ex_mono fun z => show s.quietly t e (s.D t z) ≤ _ from ?_
  linarith [(abs_le.1 (s.le_distance ((s.test_D t z).mono (Nat.le_succ _) s.S₀_le) e z)).2,
    (s.quietly_le (s.test_D t z).nonneg).trans (s.rare_D t z)]

/-- After a quiet round, a test can hardly tell the sender's input from a random one. -/
theorem quietly_le_random {h : Run Z V M → ℝ} (test : Test (t + 2) s.S h) (e : X × Y) :
    s.quietly t e h ≤ s.random.ex h + s.ρ.ex (s.distance t e) := by
  rw [s.ex_random (speaker t), ← Law.ex_add]
  exact s.ρ.const_le_ex fun z => by linarith [(abs_le.1 (s.le_distance test e z)).2, s.quietly_le (t := t) (e := z) test.nonneg]

variable {s} (close : ∀ t < s.R, s.spread t ≤ 3 * s.τ)
include close

/-- **Equation 8.7.** After quiet rounds `U` seldom accepts. -/
theorem ex_alarm_le (lt : t < s.R) : (s.joint.ex fun w => s.allQuiet t w * s.U t (w.1 (speaker t)) w.2) ≤ 4 * s.τ := by
  rcases lt_or_ge t 2 with early | late
  · refine (s.joint.ex_mono fun w => mul_le_of_le_one_left ((s.test_U t _).nonneg _) (s.allQuiet_le_one t w)).trans ?_
    rw [s.ex_joint (speaker t) (s.U t)]
    refine s.ρ.ex_le_const fun e => ?_
    rw [s.ex_given_of_silent (s.test_U t e) (by interval_cases t <;> simp)]
    linarith [s.rare_U t e, s.τ_pos]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' late
    refine (s.joint.ex_mono fun w =>
      mul_le_mul_of_nonneg_right (s.allQuiet_le (t := t) (by omega) w) ((s.test_U _ _).nonneg _)).trans ?_
    simp only [speaker_succ, Bool.not_not]
    rw [s.ex_joint (speaker t) fun e ω => s.quiet t e ω * s.U (t + 2) e ω]
    refine (s.ρ.ex_mono fun e => (s.quietly_le_random (s.test_U (t + 2) e) e).trans (add_le_add (s.rare_U _ e) le_rfl)).trans ?_
    rw [Law.ex_add, Law.ex_const]
    exact (add_le_add le_rfl (close t (by omega))).trans_eq (by ring)

/-- **Step 2.** Nearly every run is quiet to the end. -/
theorem ex_not_allQuiet_le : (s.joint.ex fun w => 1 - s.allQuiet s.R w) ≤ 133 / 1000 := by
  refine (s.joint.ex_mono (s.one_sub_allQuiet_le le_rfl)).trans ?_
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_sum, Law.ex_sum, mul_sum, ← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ (133 * s.τ) fun t lt => ?_).trans ?_
  · rw [Law.ex_add, Law.ex_const]
    linarith [ex_alarm_le close (mem_range.1 lt), s.ex_quiet_meanD_le t, close t (mem_range.1 lt), s.ζ_le]
  · rw [card_range, nsmul_eq_mul]
    linarith [s.R_mul_τ]

/-- **Step 3.** So a test can hardly tell the sender's input from a random one, in any round. -/
theorem abs_random_sub_runs_le (lt : t < s.R) (e : X × Y) {h : Run Z V M → ℝ} (test : Test (t + 2) s.S h) :
    |s.random.ex h - (s.runs t e).ex h| ≤ s.ρ.ex (s.distance t e) + 133 / 1000 := by
  have one_side {h : Run Z V M → ℝ} (test : Test (t + 2) s.S h) :
      s.random.ex h ≤ (s.runs t e).ex h + s.ρ.ex (s.distance t e) + 133 / 1000 :=
    calc (s.joint.ex fun w => h w.2)
        ≤ s.joint.ex fun w => s.quiet t (w.1 (speaker t)) w.2 * h w.2 + (1 - s.allQuiet s.R w) := s.joint.ex_mono fun w => by
          linarith [s.allQuiet_le lt w,
            mul_le_of_le_one_right (sub_nonneg.2 ((s.test_quiet t (w.1 (speaker t))).le_one w.2)) (test.le_one w.2)]
      _ ≤ (s.ρ.ex fun z => (s.runs t e).ex h + s.distance t e z) + 133 / 1000 := by
          rw [Law.ex_add, s.ex_joint (speaker t) fun z ω => s.quiet t z ω * h ω]
          refine add_le_add (s.ρ.ex_mono fun z => show s.quietly t z h ≤ _ from ?_) (ex_not_allQuiet_le close)
          linarith [(abs_le.1 (s.le_distance test e z)).1, s.quietly_le (t := t) (e := e) test.nonneg]
      _ = _ := by rw [Law.ex_add, Law.ex_const]
  have other_side := one_side test.one_sub
  rw [Law.ex_sub, Law.ex_sub, Law.ex_const, Law.ex_const] at other_side
  exact abs_le.2 ⟨by linarith, by linarith [one_side test]⟩

omit close in
/-- **Lemma 8.15.** If no value of the function has more than half of the weight, then in some round two random inputs of the
sender are noticeably far apart. -/
theorem exists_spread (within : ∀ e ∈ s.ρ.support, e ∈ s.dom) (varied : ∀ o, (s.ρ.pr fun e => s.f e.1 e.2 = o) ≤ 1 / 2) :
    ∃ t < s.R, 3 * s.τ < s.spread t := by
  by_contra! close
  have (i : Bool) : ∃ t < s.R, s.R ≤ t + 2 ∧ speaker t = i := by
    obtain ⟨t, eq⟩ := Nat.exists_eq_add_of_le' s.two_le
    obtain rfl | rfl := i.eq_or_eq_not (speaker t)
    exacts [⟨t, by omega, by omega, rfl⟩, ⟨t + 1, by omega, by omega, speaker_succ t⟩]
  choose last lt late turn using this
  let advantage (e : X × Y) (i : Bool) := s.ρ.ex (s.distance (last i) e) + 133 / 1000
  have small (i) : s.ρ.ex (advantage · i) ≤ 3 * s.τ + 133 / 1000 :=
    (Law.ex_add _ _ _).trans_le (add_le_add (close _ (lt i)) (Law.ex_const _ _).le)
  obtain ⟨usual, must_reveal⟩ := s.rehearsable.must_reveal s.ρ
  have seldom_wrong := s.ρ.ex_mono_support fun e he => must_reveal e (within e he) (advantage e) fun i h test => by
    have := abs_random_sub_runs_le close (lt i) e (test.mono (late i) (by have := s.le_S; omega))
    rwa [runs, turn] at this
  have often_wrong : 1 / 2 ≤ s.ρ.ex fun e => usual.pr (· ≠ s.f e.1 e.2) := by
    rw [← Law.pr_prod s.ρ usual fun w => w.2 ≠ s.f w.1.1 w.1.2, Law.pr_prod']
    refine usual.const_le_ex fun o => ?_
    rw [s.ρ.pr_congr (F := fun e => ¬s.f e.1 e.2 = o) fun e => ne_comm, Law.pr_not]
    linarith [varied o]
  rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, Law.ex_const] at seldom_wrong
  linarith [small false, small true, s.τ_le]

end SemiHonest.Deterministic.Setting
