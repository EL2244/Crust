import RefutingSat.Dense.Walks.FewSolutions
import Shared.LinearAlgebra.Estimates

/-!
# Long walks exclude the mediocre solutions (Lemma 10.8)

A long sum of equations is still true for the real solution, and a walk compresses it to a short equation. An assignment
with many more violations should fail it, but its violations might cancel. We show that they can do so only if the
assignment is close to one with very few violations: averaging over the walk turns its character into a nearly invariant
function, and the signs of this function are the better assignment.

The length of the sum is random. The mean over the lengths replaces the paper's projection on eigenspaces.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Finset

variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {H : System V I} {Λ : ℕ}

/-- A long sum of the given equations, compressed by a walk. -/
def longEquation (H : System V I) (Λ : ℕ) : Law (Equation V) := (upTo (Λ ^ 30) (given H)).bind (shorten H)

/-- The mean over walks of all lengths up to `K` hardly changes under one more word. -/
theorem Reversible.cesaro (h : Reversible H) (μ : Law (Equation V)) (K : ℕ) {χ f : (I → V) → ℝ} (unit : dot χ χ = 1)
    (mean : f = smooth H (upTo K μ) χ) : dot f f ≤ 1 ∧ energy H μ f ≤ 2 / (K + 1) := by
  have bound (w) : |dot f (act H w χ)| ≤ (dot f f + 1) / 2 := by
    have := h.contracts w χ
    exact abs_le.2 ⟨by linarith [two_mul_dot_le f (act H w χ) (-1)], by linarith [two_mul_dot_le f (act H w χ) 1]⟩
  replace bound (ν : Law (Equation V)) := abs_le.1 (ν.abs_ex_le_const fun e => bound e.1)
  have self : dot f f = (upTo K μ).ex fun e => dot f (act H e.1 χ) := by rw [← dot_smooth, ← mean]
  have next : dot f (smooth H μ f) = (add μ (upTo K μ)).ex fun e => dot f (act H e.1 χ) := by
    rw [← dot_smooth, smooth_add, ← mean]
  have small : dot f f ≤ 1 := by linarith [(bound (upTo K μ)).2]
  refine ⟨small, ?_⟩
  rw [energy_eq, self, next, ex_upTo, add_upTo, Law.ex_bind, ex_unif, Fintype.card_fin, Nat.cast_succ, ← sub_div,
    Fin.sum_univ_eq_sum_range fun j => (add μ (times μ j)).ex _, sum_range_succ', sum_range_succ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [times]
  linarith [(bound nothing).2, (bound (add μ (times μ K))).1]

variable (quasi : H.Quasirandom Λ) (large : Large Λ)
include quasi large

/-- If the given equations hardly change `f`, then a letter inherits a small defect from the other two letters of most
of its equations. By expansion, this leaves far fewer letters with a large defect than the mean defect suggests. -/
theorem few_large_defects {f : (I → V) → ℝ} (unit : dot f f ≤ 1) (mean : (unif V).ex (defect H f) ≤ 1 / 3200) :
    (unif V).pr (1 / 10 < defect H f ·) ≤ 40 * energy H (given H) f + 2560000 * tiny Λ 40 := by
  have h : Reversible H := quasi.reversible
  have inherit (a b c) :
      defect H f a ≤ (dot f f - dot f (act H [a, b, c] f)) + 1 / 40 + 40 * (defect H f b + defect H f c) := by
    have signed := h.act_sub_signs [b, c] f
    have cross := two_mul_dot_le (act H [a] f) (act H [b, c] f - bitSign (total (signs H f) [b, c]) • f) (1 / 20)
    have best := defect_le H f a (total (signs H f) [b, c])
    rw [dot_sub, dot_smul, dot_comm _ f] at cross
    rw [act_cons, h.dot_act, show [a].reverse = [a] from rfl]
    rw [show (([b, c].length : ℕ) : ℝ) = 2 from Nat.cast_ofNat, total_cons (defect H f), total_cons (defect H f),
      total_nil] at signed
    linarith [h.contracts [a] f]
  have each (a) : (if 1 / 10 < defect H f a then 1 else 0) ≤
      40 * ((H.equation a).ex fun e => dot f f - dot f (act H [a, e.1, e.2.1] f)) +
        1280000 * ((((H.equation a).ex fun e => defect H f e.1) - (unif V).ex (defect H f)) ^ 2 +
          (((H.equation a).ex fun e => defect H f e.2.1) - (unif V).ex (defect H f)) ^ 2) := by
    have average := (H.equation a).const_le_ex fun e => inherit a e.1 e.2.1
    have nonneg := (H.equation a).ex_nonneg _ fun e => sub_nonneg.2 (h.dot_act_le [a, e.1, e.2.1] f)
    simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul] at average
    generalize ((H.equation a).ex fun e => defect H f e.1) = x at *
    generalize ((H.equation a).ex fun e => defect H f e.2.1) = y at *
    generalize (unif V).ex (defect H f) = m at *
    split_ifs
    · linarith [sq_nonneg (x - m - 1 / 1600), sq_nonneg (y - m - 1 / 1600)]
    · linarith [sq_nonneg (x - m), sq_nonneg (y - m)]
  have squares : tolerance Λ ^ 2 * ((unif V).ex fun a => defect H f a ^ 2) ≤ tiny Λ 40 :=
    (mul_le_of_le_one_right (sq_nonneg _) (Law.ex_le_const _ fun a =>
      pow_le_one₀ (h.defect_nonneg f a) ((defect_le_dot H f a).trans unit))).trans
      (by rw [tolerance_eq]; nlinarith [large.tiny_pos 40, large.small 40])
  have := (unif V).ex_mono each
  rw [← Law.pr_eq, Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, Law.ex_add] at this
  change _ ≤ 40 * energy H (given H) f + _ at this
  linarith [quasi.mixes_second (defect H f), quasi.mixes_third (defect H f)]

/-- So the signs of `f` violate about as few equations as change it. -/
theorem error_signs_le {f : (I → V) → ℝ} (unit : dot f f ≤ 1) (big : 9 / 10 ≤ dot f f)
    (mean : (unif V).ex (defect H f) ≤ 1 / 3200) :
    H.homogeneous.error (signs H f) ≤ 123 * energy H (given H) f + tiny Λ 39 := by
  have h : Reversible H := quasi.reversible
  have spread := load_given quasi large (g := fun a => if 1 / 10 < defect H f a then 1 else 0) (M := 1)
    (fun _ => by split_ifs <;> norm_num) fun _ => by split_ifs <;> norm_num
  have odd : H.homogeneous.error (signs H f) ≤
      3 * energy H (given H) f + load (fun a => if 1 / 10 < defect H f a then 1 else 0) (given H) := by
    rw [homogeneous_error, Law.pr_eq, energy, load, ← Law.ex_const_mul, ← Law.ex_add]
    simp only [given, Law.ex_bind, Law.ex_map]
    refine Law.ex_mono _ fun a => Law.ex_mono _ fun e => ?_
    have nonneg := h.dot_act_le [a, e.1, e.2.1] f
    by_cases odd : total (signs H f) [a, e.1, e.2.1] ≠ 0
    · have changes := h.odd_word _ f odd
      rw [ite_eq_left odd]
      simp only [total_cons, total_nil, List.length_cons, List.length_nil] at changes ⊢
      push_cast at changes
      split_ifs <;> linarith
    · rw [ite_eq_right odd]
      exact add_nonneg (by linarith) (total_nonneg (fun _ => by split_ifs <;> norm_num) _)
  rw [← Law.pr_eq] at spread
  linarith [few_large_defects quasi large unit mean, large.gap 39 40, large.tiny_pos 40]

/-- **Lemma 10.8.** An assignment that nearly always passes a long equation is close to one with very few violations. -/
theorem Near.exists_better {w : V → F2} (near : Near H Λ w)
    (passes : (longEquation H Λ).pr (total w ·.1 ≠ 0) ≤ 1 / 100000) :
    ∃ z, H.homogeneous.error z ≤ tiny Λ 29 ∧ weight (w + z) ≤ 1 / 4 := by
  have h : Reversible H := quasi.reversible
  obtain ⟨f, mean⟩ : ∃ f, f = smooth H (upTo (Λ ^ 30) (given H)) (character w) := ⟨_, rfl⟩
  have one := dot_character (I := I) w
  obtain ⟨unit, invariant⟩ := h.cesaro _ _ one mean
  have close : dot (character w) f = 1 - 2 * (longEquation H Λ).pr (total w ·.1 ≠ 0) := by
    rw [mean, dot_smooth]
    exact ex_reading H w _
  have big : 9 / 10 ≤ dot f f := by linarith [two_mul_dot_le (character w) f 1]
  -- As `f` is close to the character of `w`, most letters act on it as `w` says.
  let miss (a : V) : ℝ := dot f f - bitSign (w a) * dot f (act H [a] f)
  have follows : (unif V).ex miss ≤ 1 / 3200 := by
    have each (a) : miss a ≤ 4 * H.homogeneous.stepError w a + 1 / 5000 := by
      have correct := abs_le.1 (h.reading_true w [a])
      have difference := abs_le.1 (h.abs_dot_act_le [a] (f - character w))
      have reflected := abs_le.1 (h.abs_dot_act_le [a] (f - (2 : ℝ) • character w))
      simp only [reading, total_cons, total_nil, add_zero] at correct
      simp only [act_sub, act_smul, sub_dot, dot_sub, smul_dot, dot_smul, dot_comm f (character w)]
        at difference reflected
      simp only [miss]
      rcases bitSign_eq_or (w a) with e | e <;> rw [e] at correct ⊢ <;>
        linarith [correct.1, correct.2, difference.1, difference.2, reflected.1, reflected.2]
    have := (unif V).ex_mono each
    rw [Law.ex_add, Law.ex_const_mul, Law.ex_const] at this
    linarith [ex_stepError_le quasi large 2 near, large.small 2]
  refine ⟨signs H f, ?_, ?_⟩
  · have rate : 2 / (((Λ ^ 30 : ℕ) : ℝ) + 1) ≤ 2 * tiny Λ 30 := by
      rw [div_le_iff₀ (by positivity), Nat.cast_pow]
      linarith [large.pow_mul_tiny 30 0 30, large.tiny_pos 30, tiny_zero Λ]
    linarith [error_signs_le quasi large unit big ((Law.ex_mono _ fun a => defect_le H f a (w a)).trans follows),
      large.gap 29 30, large.gap 29 39, large.tiny_pos 29]
  · refine (Law.pr_le_ex _ (φ := fun a => 2 * miss a) (fun a => ?_) fun a differ => ?_).trans ?_
    · exact mul_nonneg zero_le_two ((h.defect_nonneg f a).trans (defect_le H f a _))
    · have flip : ∀ a b : F2, a + b ≠ 0 → a = b + 1 := by decide
      simp only [miss]
      rw [flip _ _ differ, bitSign_add, bitSign_one]
      linarith [defect_eq H f a, defect_le_dot H f a]
    · rw [Law.ex_const_mul]
      linarith

/-- Mostly, `Λ²` long equations exclude every difference of solutions that is not close to one with very few
violations. -/
theorem longEquations_exclude :
    (((longEquation H Λ).iid (Fin (Λ ^ 2))).pr fun U => ∃ τ, Near H Λ τ ∧ (∀ j, 1 / 2 ≤ reading H τ (U j).1) ∧
      ¬∃ z, H.homogeneous.error z ≤ tiny Λ 29 ∧ weight (τ + z) ≤ 12 * tiny Λ 3) ≤ 1 / 4 := by
  obtain ⟨net, few, near, covers⟩ := exists_net quasi large
  let Mediocre (w : V → F2) : Prop := ¬∃ z, H.homogeneous.error z ≤ tiny Λ 29 ∧ weight (w + z) ≤ 1 / 4
  have caught (w) (mem : w ∈ net) (mediocre : Mediocre w) :
      (longEquation H Λ).pr (0 ≤ reading H w ·.1) ≤ 1 - 1 / 200000 := by
    have fails := not_le.1 (mt ((near w mem).exists_better quasi large) mediocre)
    have nonneg := stepError_nonneg H.homogeneous w
    have misread : (longEquation H Λ).pr (0 ≤ reading H w ·.1) + (longEquation H Λ).pr (total w ·.1 ≠ 0) ≤
        (longEquation H Λ).ex fun e => 1 + 2 * total (H.homogeneous.stepError w) e.1 := by
      rw [Law.pr_eq, Law.pr_eq, ← Law.ex_add]
      refine Law.ex_mono _ fun e => ?_
      have correct := (abs_le.1 (Reversible.reading_true quasi.reversible w e.1)).2
      have := total_nonneg nonneg e.1
      split_ifs with _ odd
      · rw [F2.eq_one_of_ne_zero odd, bitSign_one] at correct
        linarith
      all_goals linarith
    have spread := load_shorten_le quasi nonneg (upTo (Λ ^ 30) (given H))
    rw [← longEquation] at spread
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← load] at misread
    linarith [large.mul_le 1 (ex_stepError_le quasi large 2 (near w mem)), large.small 1]
  have block : (1 - 1 / 200000 : ℝ) ^ Λ ≤ 1 / 16 := by
    refine (Real.one_sub_pow_le_exp_neg_mul (by norm_num) Λ).trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (Λ * (1 / 200000)), large.cast])
  calc _ ≤ ((longEquation H Λ).iid (Fin (Λ ^ 2))).pr fun U => ∃ w ∈ net, Mediocre w ∧ ∀ j, 0 ≤ reading H w (U j).1 := by
        refine Law.pr_mono _ fun U ⟨τ, hτ, passes, distant⟩ => ?_
        obtain ⟨w, mem, close⟩ := covers τ hτ
        replace close := hτ.close quasi large (near w mem) close
        refine ⟨w, mem, fun ⟨z, good, le⟩ => distant ⟨z, good, ?_⟩, fun j => ?_⟩
        · have := (near w mem).close quasi large (good.trans (by linarith [large.gap 3 29, large.tiny_pos 29])) le
          linarith [weight_triangle τ w z]
        · linarith [passes j, reading_close quasi τ w (U j).1, large.mul_le 2 close, large.small 2]
    _ ≤ net.card * (1 / 16) ^ Λ := by
        refine Law.pr_exists_mem_le_card_mul _ _ fun w mem => ?_
        by_cases mediocre : Mediocre w
        · refine (Law.pr_mono _ fun _ => And.right).trans ?_
          rw [Law.pr_iid_forall _ fun e : Equation V => 0 ≤ reading H w e.1, Fintype.card_fin, sq, pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg (Law.pr_nonneg _ _) _)
            ((pow_le_pow_left₀ (Law.pr_nonneg _ _) (caught w mem mediocre) Λ).trans block) Λ
        · exact (Law.pr_eq_zero _ fun _ h => mediocre h.1).le.trans (by positivity)
    _ ≤ 4 ^ Λ * (1 / 16) ^ Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by positivity)
    _ = (1 / 4) ^ Λ := by rw [← mul_pow]; norm_num
    _ ≤ _ := pow_le_of_le_one (by norm_num) (by norm_num) (Nat.cast_pos.1 large.pos).ne'

end RefutingSat.Dense.Walks
