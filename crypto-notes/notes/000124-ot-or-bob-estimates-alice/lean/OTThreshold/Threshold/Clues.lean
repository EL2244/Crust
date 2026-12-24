import Shared.Probability.Divergence.Hellinger
import OTThreshold.Threshold.Protocol

/-! # Clues to the noise (Section 3, and equation 10.1)

The *noise* of a sample is the XOR of its two bits. A party's view is a clue to it, and the clue is measured by the squared
Hellinger distance between the views when the noise is `0` and when it is `1`. For one sample this is at most the party's
mean-square advantage. Two clues to the same noise are worth at most their sum, and trying again after a failure costs
nothing. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity

variable {Ω Ω' V V' : Type}

/-- The noise is `some w` with probability `p w`. Given that, the view has a law `P w`, and the two laws are within squared
Hellinger distance `c`. -/
def Clue (μ : Law Ω) (noise : Ω → Attempt) (view : Ω → V) (p : F2 → ℝ) (c : ℝ) : Prop :=
  ∃ P : F2 → Law V, hellingerSq (P 0) (P 1) ≤ c ∧
    ∀ w φ, (μ.ex fun ω => if noise ω = some w then φ (view ω) else 0) = p w * (P w).ex φ

/-! ## One sample -/

/-- Two laws with the densities `(1 ± s) / (1 ± ρ)` are within squared Hellinger distance `E[s²]`. -/
theorem hellingerSq_le_of_densities {ν P Q : Law V} {s : V → ℝ} {ρ : ℝ} (hs : ∀ v, |s v| ≤ 1) (hρ : |ρ| < 1)
    (hP : ∀ v, P.mass v = ν.mass v * ((1 + s v) / (1 + ρ))) (hQ : ∀ v, Q.mass v = ν.mass v * ((1 - s v) / (1 - ρ))) :
    hellingerSq P Q ≤ ν.ex fun v => s v ^ 2 := by
  have term (v : V) : ν.mass v * (1 - s v ^ 2) ≤ √(P.mass v) * √(Q.mass v) := by
    have nonneg : 0 ≤ 1 - s v ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (hs v))
    have pos : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hρ)
    rw [← Real.sqrt_mul (P.mass_nonneg v)]
    refine Real.le_sqrt_of_sq_le ?_
    calc (ν.mass v * (1 - s v ^ 2)) ^ 2 = ν.mass v ^ 2 * ((1 - s v ^ 2) * (1 - s v ^ 2) / 1) := by ring
      _ ≤ ν.mass v ^ 2 * (1 * (1 - s v ^ 2) / (1 - ρ ^ 2)) := by
          gcongr _ * (?_ * _ / ?_) <;> exact sub_le_self _ (sq_nonneg _)
      _ = P.mass v * Q.mass v := by rw [hP, hQ, mul_mul_mul_comm, div_mul_div_comm, ← sq]; congr 2 <;> ring
  have overlap : (ν.ex fun v => 1 - s v ^ 2) ≤ bhattacharyya P Q := by
    rw [ν.ex_eq_sum_support, bhattacharyya_eq_sum_of_subset (s := ν.support) fun v hv =>
      Law.mem_support.2 (left_ne_zero_of_mul (hP v ▸ Law.mem_support.1 hv))]
    exact Finset.sum_le_sum fun v _ => term v
  rw [Law.ex_sub, Law.ex_const] at overlap
  exact sub_le_comm.1 overlap

/-- **Equation 10.1.** To a party that knows its own bit, one sample is a clue worth at most its mean-square advantage. -/
theorem clue_of_sample (μ : Law (V × F2)) (own : V → F2) {ρ : ℝ} (hρ : |ρ| < 1)
    (correlation : (μ.ex fun p => bitSign (own p.1) * bitSign p.2) = ρ) :
    Clue μ (fun p => some (own p.1 + p.2)) Prod.fst (fun w => (1 + bitSign w * ρ) / 2) (adv₂ μ) := by
  -- `s` is the party's estimate of the noise, and `P w` has the density `(1 ± s) / (1 ± ρ)`.
  let s (v : V) : ℝ := bitSign (own v) * condMean μ v
  have bounded (v : V) : |s v| ≤ 1 := by simpa [s, abs_mul] using abs_condMean_le μ v
  have estimates (φ : V → ℝ) : (μ.ex fun p => s p.1 * φ p.1) = μ.ex fun p => bitSign (own p.1) * bitSign p.2 * φ p.1 := by
    simpa only [s, mul_left_comm, mul_assoc] using (isCondMean_condMean μ fun v => bitSign (own v) * φ v).symm
  have mean : (μ.ex fun p => s p.1) = ρ := by simpa only [mul_one, correlation] using estimates fun _ => 1
  have pos (w : F2) : 0 < 1 + bitSign w * ρ := by linarith [(abs_lt.1 (show |bitSign w * ρ| < 1 by simpa [abs_mul])).1]
  have nonneg (w : F2) (v : V) : 0 ≤ 1 + bitSign w * s v := by
    linarith [(abs_le.1 (show |bitSign w * s v| ≤ 1 by simpa [abs_mul] using bounded v)).1]
  let P (w : F2) : Law V := (μ.map Prod.fst).tilt (fun v => (1 + bitSign w * s v) / (1 + bitSign w * ρ))
    (fun v => div_nonneg (nonneg w v) (pos w).le)
    (by simp only [Law.ex_map, Law.ex_div_const, Law.ex_add, Law.ex_const, Law.ex_const_mul, mean, div_self (pos w).ne'])
  refine ⟨P, ?_, fun w φ => ?_⟩
  · refine (hellingerSq_le_of_densities (ν := μ.map Prod.fst) bounded hρ (fun v => ?_) fun v => ?_).trans_eq ?_
    · simp only [P, Law.mass_tilt, bitSign_zero, one_mul]
    · simp only [P, Law.mass_tilt, bitSign_one, neg_one_mul, sub_eq_add_neg]
    · simp only [s, mul_pow, bitSign_sq, one_mul, Law.ex_map, adv₂]
  · calc _ = μ.ex fun p => (φ p.1 + bitSign w * (bitSign (own p.1) * bitSign p.2 * φ p.1)) / 2 := μ.ex_congr fun p => by
          rw [← bitSign_add]
          rcases F2.eq_zero_or_one w with rfl | rfl <;> rcases F2.eq_zero_or_one (own p.1 + p.2) with h | h <;> simp [h]
      _ = μ.ex fun p => (φ p.1 + bitSign w * (s p.1 * φ p.1)) / 2 := by
          simp only [Law.ex_div_const, Law.ex_add, Law.ex_const_mul, estimates]
      _ = _ := by
          rw [Law.ex_tilt, ← Law.ex_const_mul, Law.ex_map]
          exact μ.ex_congr fun p => by have := pos w; field_simp

/-! ## Combining samples -/

/-- An expectation, split by the value of the noise. -/
theorem ex_by_noise (μ : Law Ω) (noise : Ω → Attempt) (φ : Attempt → Ω → ℝ) : (μ.ex fun ω => φ (noise ω) ω) =
    (μ.ex fun ω => if noise ω = none then φ none ω else 0) + (μ.ex fun ω => if noise ω = some 0 then φ (some 0) ω else 0) +
      μ.ex fun ω => if noise ω = some 1 then φ (some 1) ω else 0 := by
  rw [← Law.ex_add, ← Law.ex_add]
  refine μ.ex_congr fun ω => ?_
  rcases noise ω with _ | w
  · simp
  · rcases F2.eq_zero_or_one w with rfl | rfl <;> simp

/-- The noise that two samples have in common. If they differ, the pair has failed. -/
def common (w w' : Attempt) : Attempt := if w = w' then w else none

namespace Clue
variable {μ : Law Ω} {noise : Ω → Attempt} {view : Ω → V} {p : F2 → ℝ} {c : ℝ}

theorem pr_some (h : Clue μ noise view p c) (w : F2) : μ.pr (noise · = some w) = p w := by
  obtain ⟨P, -, given⟩ := h
  simpa only [Law.pr_eq, Law.ex_const, mul_one] using given w fun _ => 1

theorem ex_noise (h : Clue μ noise view p c) (φ : Attempt → ℝ) :
    (μ.map noise).ex φ = (1 - p 0 - p 1) * φ none + p 0 * φ (some 0) + p 1 * φ (some 1) := by
  have split (φ : Attempt → ℝ) := ex_by_noise μ noise fun w _ => φ w
  simp only [Law.ex_ite, h.pr_some] at split
  linear_combination μ.ex_map noise φ + split φ - φ none * (μ.ex_const 1).symm.trans (split fun _ => 1)

theorem pr_none (h : Clue μ noise view p c) : μ.pr (noise · = none) = 1 - p 0 - p 1 := by
  simpa [Law.pr_eq] using h.ex_noise fun w => if w = none then 1 else 0

/-- A new view tells no more, if it is a function of the old one wherever the attempt succeeds. -/
theorem of_function (h : Clue μ noise view p c) {view' : Ω → V'} (f : V → V')
    (eq : ∀ ω w, noise ω = some w → view' ω = f (view ω)) : Clue μ noise view' p c :=
  let ⟨P, close, given⟩ := h
  ⟨fun w => (P w).map f, (hellingerSq_map_le ..).trans close, fun w φ =>
    (μ.ex_congr fun ω => ite_congr rfl (fun h => congrArg φ (eq ω w h)) fun _ => rfl).trans (given w fun v => φ (f v))⟩

/-- Two samples with the same noise are two independent clues to it. -/
theorem pair (h : Clue μ noise view p c) : Clue (μ.prod μ) (fun ω => common (noise ω.1) (noise ω.2))
    (fun ω => (view ω.1, view ω.2)) (fun w => p w ^ 2) (2 * c) := by
  obtain ⟨P, close, given⟩ := h
  refine ⟨fun w => (P w).prod (P w), (hellingerSq_prod_le ..).trans (by linarith), fun w φ => ?_⟩
  calc _ = μ.ex fun ω => if noise ω = some w then p w * (P w).ex fun v => φ (view ω, v) else 0 := μ.ex_congr fun ω => by
        have both : ∀ w a b, common a b = some w ↔ a = some w ∧ b = some w := by decide
        by_cases first : noise ω = some w <;> simp [both, first, ← given]
    _ = _ := by rw [given w fun u => p w * (P w).ex fun v => φ (u, v), Law.ex_const_mul, Law.ex_prod]; ring

/-- If one attempt fails, take another that has the same odds. Which of them succeeds is independent of the noise, so the
clue is a mixture of the two. -/
theorem or {μ' : Law Ω'} {noise' : Ω' → Attempt} {view' : Ω' → V'} {t : ℝ} (h : Clue μ noise view p c)
    (h' : Clue μ' noise' view' (fun w => t * p w) c) (ht : 0 ≤ t) :
    Clue (μ.prod μ') (fun ω => (noise ω.1).or (noise' ω.2)) (fun ω => (view ω.1, view' ω.2))
      (fun w => (μ.pr (noise · = none) * t + 1) * p w) c := by
  obtain ⟨P, close, given⟩ := h
  obtain ⟨P', close', given'⟩ := h'
  have total : 1 ≤ μ.pr (noise · = none) * t + 1 := le_add_of_nonneg_left (mul_nonneg (μ.pr_nonneg _) ht)
  let failed : Law V := (μ.cond (noise · = none)).map view
  refine ⟨fun w => (coin (μ.pr (noise · = none) * t + 1)⁻¹).bind fun first =>
    bif first then (P w).prod (μ'.map view') else failed.prod (P' w), ?_, fun w φ => ?_⟩
  · refine (hellingerSq_bind_le_ex ..).trans (Law.ex_le_const _ fun first => ?_)
    cases first <;> exact (hellingerSq_prod_le ..).trans (by simpa [hellingerSq_self])
  · calc _ = μ.ex fun ω => (if noise ω = some w then μ'.ex fun ω' => φ (view ω, view' ω') else 0) +
            if noise ω = none then t * p w * (P' w).ex fun v => φ (view ω, v) else 0 := by
          refine (μ.ex_prod ..).trans (μ.ex_congr fun ω => ?_)
          rcases first : noise ω with _ | w'
          · simp [first, ← given']
          · by_cases same : w' = w <;> simp [first, same]
      _ = _ := by
          rw [Law.ex_add, given w fun v => μ'.ex fun ω' => φ (v, view' ω'), ← Law.pr_mul_ex_cond, Law.ex_bind,
            ex_coin (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ total)]
          simp only [failed, Bool.cond_true, Bool.cond_false, Law.ex_prod, Law.ex_map, Law.ex_const_mul]
          have := one_pos.trans_le total
          field_simp
          ring

/-- Taking the first success among `n` attempts changes neither the odds of the noise nor the worth of the clue. -/
theorem firstSuccess (h : Clue μ noise view p c) (n : ℕ) :
    Clue (μ.iid (Fin n)) (fun s => Fin.findSome? fun i => noise (s i)) (fun s i => view (s i))
      (fun w => (∑ i ∈ Finset.range n, (1 - p 0 - p 1) ^ i) * p w) c := by
  rw [← h.pr_none]
  induction n with
  | zero =>
    obtain ⟨P, close, -⟩ := h
    exact ⟨fun w => (P w).map fun v _ => v, (hellingerSq_map_le ..).trans close, by simp⟩
  | succ n ih =>
    rw [geom_sum_succ, Law.iid, Law.pi_finCons]
    simp only [Fin.findSome?_succ]
    exact (h.or ih (Finset.sum_nonneg fun i _ => pow_nonneg (μ.pr_nonneg _) i)).of_function
      (view' := fun ω i => view (Fin.cons (α := fun _ => Ω) ω.1 ω.2 i)) (fun v => Fin.cons v.1 v.2)
      fun ω _ _ => funext (Fin.cases rfl fun _ => rfl)

end Clue
end OTThreshold.Amp
