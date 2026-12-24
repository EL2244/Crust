import Shared.Cryptography.OneWay.XorLemma

/-!
# Impagliazzo's hard-core lemma

If small circuits get a bit wrong with probability `δ`, then on some fraction `δ` of the outcomes they do hardly better
than guessing. Otherwise we could keep adding a circuit that does well where the earlier ones are weakest, until their
majority is almost always right. A potential function shows that this takes few rounds.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

namespace Boosting

/-- The weight of an outcome on which the right answer leads the vote by `N`. -/
def weight (N : ℝ) : ℝ := max 0 (min 1 (1 - N))

/-- The integral of the weight from `N` to infinity. -/
def potential (N : ℝ) : ℝ := weight N * (1 - N) - weight N ^ 2 / 2

theorem weight_nonneg (N : ℝ) : 0 ≤ weight N := le_max_left ..

theorem weight_le_one (N : ℝ) : weight N ≤ 1 := max_le zero_le_one (min_le_left ..)

theorem weight_of_nonpos {N : ℝ} (h : N ≤ 0) : weight N = 1 := by
  rw [weight, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem weight_nearest (N : ℝ) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : (1 - N - weight N) * (m - weight N) ≤ 0 := by
  simp only [weight, max_def, min_def]
  split_ifs <;> nlinarith

theorem potential_nonneg (N : ℝ) : 0 ≤ potential N := by
  unfold potential
  linarith [weight_nearest N le_rfl zero_le_one, sq_nonneg (weight N)]

theorem potential_add_le (N d : ℝ) : potential (N + d) ≤ potential N - weight N * d + d ^ 2 / 2 := by
  unfold potential
  linarith [weight_nearest N (weight_nonneg (N + d)) (weight_le_one (N + d)), sq_nonneg (weight (N + d) - weight N + d)]

end Boosting

open Boosting in
/-- The lemma for any class of tests, where `score C ω` is 1 if `C` is right and -1 if it is wrong. Suppose that every vote
among at most `T` tests is lost with probability `δ`. Then some weights of mean `δ` leave no test a score above `γ`. -/
theorem exists_hard_weights {Ω Test : Type} (μ : Law Ω) (score : Test → Ω → ℝ) (bounded : ∀ C ω, score C ω ^ 2 ≤ 1) {T : ℕ}
    {γ δ : ℝ} (hγ : 0 ≤ γ) (rounds : 1 < T * γ ^ 2)
    (hard : ∀ t ≤ T, ∀ C : Fin t → Test, δ ≤ μ.pr fun ω => ∑ j, score (C j) ω ≤ 0) :
    ∃ w : Ω → ℝ, (∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) ∧ δ ≤ μ.ex w ∧ ∀ C, (μ.ex fun ω => w ω * score C ω) ≤ γ := by
  by_contra! weak
  have falls (t : ℕ) (ht : t ≤ T) :
      ∃ C : Fin t → Test, (μ.ex fun ω => potential (γ * ∑ j, score (C j) ω)) ≤ (1 - t * γ ^ 2) / 2 := by
    induction t with
    | zero => exact ⟨Fin.elim0, by norm_num [potential, weight_of_nonpos le_rfl]⟩
    | succ t ih =>
      obtain ⟨C, hC⟩ := ih (Nat.le_of_succ_le ht)
      let N (ω : Ω) : ℝ := γ * ∑ j, score (C j) ω
      obtain ⟨D, hD⟩ := weak (fun ω => weight (N ω)) (fun _ => ⟨weight_nonneg _, weight_le_one _⟩)
        ((hard t (Nat.le_of_succ_le ht) C).trans (μ.pr_le_ex (fun _ => weight_nonneg _)
          fun ω h => (weight_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hγ h)).ge))
      refine ⟨Fin.cons D C, (μ.ex_mono (ψ := fun ω => potential (N ω) - γ * (weight (N ω) * score D ω) + γ ^ 2 / 2)
        fun ω => ?_).trans ?_⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [mul_add, add_comm]
        refine (potential_add_le (N ω) _).trans ?_
        linarith [mul_le_mul_of_nonneg_left (bounded D ω) (sq_nonneg γ)]
      · rw [Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const, Nat.cast_succ]
        linarith [mul_le_mul_of_nonneg_left hD.le hγ, show (μ.ex fun ω => potential (N ω)) ≤ _ from hC]
  obtain ⟨C, hC⟩ := falls T le_rfl
  linarith [(μ.ex_nonneg _ fun _ => potential_nonneg _).trans hC]

/-- **Impagliazzo's hard-core lemma.** The law `ν` has density `δ` in `μ`. -/
theorem Unpredictable.exists_hardCore {X : Type} [Bits X] {μ : Law (X × F2)} {s T : ℕ} {δ ε : ℝ}
    (hard : Unpredictable μ (T * s + (T + 2) ^ 3) (1 - δ)) (hδ : 0 < δ) (hε : 0 ≤ ε) (rounds : 1 < T * (2 * ε * δ) ^ 2) :
    ∃ ν : Law (X × F2), (∀ E, δ * ν.pr E ≤ μ.pr E) ∧ Unpredictable ν s (1 / 2 + ε) := by
  classical
  obtain ⟨w, range, dense, fools⟩ := exists_hard_weights (Test := {C : X → F2 // HasCirc C s}) μ
    (fun C p => bitSign (C.1 p.1 + p.2)) (fun _ _ => (bitSign_sq _).le) (δ := δ) (by positivity) rounds fun t ht C => by
      have wrong := hard _ (hasCirc_majority_of (fun j => (C j).2) ((Fintype.card_fin t).trans_le ht))
      refine le_trans (by rw [Law.pr_not]; linarith) (μ.pr_mono (E := fun p => ¬(majority fun j => (C j).1 p.1) = p.2)
        fun p h => ?_)
      have few := two_mul_card_le_of_majority_ne h
      have total := card_filter_add_card_filter_not (s := univ) fun j => (C j).1 p.1 = p.2
      rw [card_univ] at total
      simp only [sum_bitSign_eq, F2.add_eq_one_iff, sub_nonpos]
      exact_mod_cast (by omega : Fintype.card (Fin t) ≤ 2 * #{j | ¬(C j).1 p.1 = p.2})
  have pos := hδ.trans_le dense
  obtain ⟨ν, hν⟩ : ∃ ν : Law (X × F2), ∀ φ, ν.ex φ = (μ.ex fun p => w p * φ p) / μ.ex w := by
    refine ⟨.ofFinset μ.support (fun p => μ.mass p * w p / μ.ex w)
      (fun p _ => div_nonneg (mul_nonneg (μ.mass_nonneg p) (range p).1) pos.le)
      (by rw [← sum_div, ← Law.ex_eq_sum_support, div_self pos.ne']), fun φ => ?_⟩
    rw [Law.ex_ofFinset, μ.ex_eq_sum_support fun p => w p * φ p, sum_div]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨ν, fun E => (mul_le_mul_of_nonneg_right dense (ν.pr_nonneg E)).trans ?_, fun C hC => ?_⟩
  · rw [Law.pr_eq, Law.pr_eq, hν, mul_div_cancel₀ _ pos.ne']
    exact μ.ex_mono fun p => mul_le_of_le_one_left (by split_ifs <;> norm_num) (range p).2
  · have small : (ν.ex fun p => bitSign (C p.1 + p.2)) ≤ 2 * ε := by
      rw [hν, div_le_iff₀ pos]
      exact (fools ⟨C, hC⟩).trans (mul_le_mul_of_nonneg_left dense (by positivity))
    rw [ex_bitSign_add_eq] at small
    linarith

end Cryptography
