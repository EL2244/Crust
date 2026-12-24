import Shared.Cryptography.Indist
import Shared.Probability.Concentration.Hoeffding

/-!
# Hiding a string in two laws that are far apart but indistinguishable

Each bit of a uniform string is written as many samples from one law or the other. The samples determine the string, and
small circuits cannot find it.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

variable {Y : Type} {μ ν : Law Y} {n t S : ℕ} {δ ε : ℝ}

/-- `t` samples for each bit of a uniform string, from `μ` for a one and from `ν` for a zero, together with the string. -/
def spelledOut (μ ν : Law Y) (n t : ℕ) : Law ((Fin n → Fin t → Y) × Str n) :=
  (unif (Str n)).bind fun σ => (Law.pi fun i => (if σ i = 1 then μ else ν).iid (Fin t)).map fun y => (y, σ)

theorem exists_reads_spelledOut (hδ : 0 < δ) (far : δ ≤ statDist μ ν) (ht : 0 < t) :
    ∃ d : (Fin n → Fin t → Y) → Str n, 1 - n * (4 / (t * δ ^ 2)) ≤ (spelledOut μ ν n t).pr fun p => d p.1 = p.2 := by
  classical
  obtain ⟨E, gap⟩ : ∃ E, δ ≤ μ.pr E - ν.pr E := ⟨_, far.trans_eq (statDist_eq_pr_sub_pr μ ν)⟩
  let read (y : Fin t → Y) : F2 := if ν.pr E + δ / 2 ≤ (#{j | E (y j)} : ℝ) / t then 1 else 0
  have tail (π : Law Y) : ((π.iid (Fin t)).pr fun y => δ / 2 ≤ |(#{j | E (y j)} : ℝ) / t - π.pr E|) ≤ 4 / (t * δ ^ 2) := by
    have := Law.hoeffding_frequency (μ := π) (ι := Fin t) (ε := δ / 2) E (by positivity)
    rw [Fintype.card_fin, Real.exp_neg] at this
    calc _ ≤ 2 * (2 * t * (δ / 2) ^ 2)⁻¹ := this.trans (mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * t * (δ / 2) ^ 2)])) zero_le_two)
      _ = _ := by field_simp; ring
  have wrong (b : F2) : ((if b = 1 then μ else ν).iid (Fin t)).pr (read · ≠ b) ≤ 4 / (t * δ ^ 2) := by
    refine le_trans (Law.pr_mono _ fun y h => ?_) (tail (if b = 1 then μ else ν))
    by_contra near
    obtain ⟨above, below⟩ := abs_lt.1 (not_le.1 near)
    rcases F2.eq_zero_or_one b with rfl | rfl
    · rw [ite_eq_right zero_ne_one] at below
      exact h (ite_eq_right (by linarith))
    · rw [ite_eq_left rfl] at above
      exact h (ite_eq_left (by linarith))
  clear_value read
  refine ⟨fun y i => read (y i), ?_⟩
  simp only [spelledOut, Law.pr_bind, Law.pr_map]
  refine Law.const_le_ex _ fun σ => ?_
  rw [sub_le_comm, ← Law.pr_not]
  refine (Law.pr_mono _ (E' := fun y : Fin n → Fin t → Y => ∃ i, read (y i) ≠ σ i) fun y h => Function.ne_iff.1 h).trans
    ((Law.pr_exists_le_card_mul_const _ (p := 4 / (t * δ ^ 2)) fun i => ?_).trans_eq (by rw [Fintype.card_fin]))
  exact (Law.pr_pi_apply (fun i => (if σ i = 1 then μ else ν).iid (Fin t)) i (read · ≠ σ i)).trans_le (wrong (σ i))

theorem Indist.unpredictable_spelledOut [Bits Y] (h : μ ≈[n + S, ε] ν) :
    Unpredictable (spelledOut μ ν n t) S (1 / 2 ^ n + n * (t * ε)) := fun A hA => by
  have hidden (σ : Str n) : ((Law.pi fun i => (if σ i = 1 then μ else ν).iid (Fin t)).pr fun y => A y = σ) ≤
      (((ν.iid (Fin t)).iid (Fin n)).pr fun y => A y = σ) + n * (t * ε) := by
    have each (i : Fin n) : (if σ i = 1 then μ else ν) ≈[n + S, ε] ν := by
      split_ifs
      exacts [h, (Indist.refl ν).mono le_rfl h.nonneg]
    have := (le_abs_self _).trans (Indist.pi (fun i => Indist.pi fun _ : Fin t => each i) _
      (((hasCirc_eq_const σ).comp hA).mono (by simp)))
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact sub_le_iff_le_add'.1 this
  refine ((unif (Str n)).ex_mono hidden).trans ?_
  rw [Law.ex_add, Law.ex_const]
  refine add_le_add ((Law.ex_comm _ _ _).trans_le (Law.ex_le_const ((ν.iid (Fin t)).iid (Fin n)) fun y => ?_)) le_rfl
  exact ((unif (Str n)).pr_mono (E := (A y = ·)) fun _ => Eq.symm).trans_eq (by simp [pr_unif_eq])

end Cryptography
