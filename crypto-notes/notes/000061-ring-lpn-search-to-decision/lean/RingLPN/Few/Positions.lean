import RingLPN.Detector.Scores
import RingLPN.Few.Shifts
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Independence

/-!
# Finding error-free positions (Lemma 7.3)

Flip position `j` of the sample under test, and average its score over all the mixtures of `Shifts.lean`. Pairwise
independence is enough to estimate this average. It is close to `V` at most positions, and far below `V` at every position
that had an error. So a threshold passes most of the correct equations and none of the wrong ones.
-/

noncomputable section
namespace RingLPN.Few
open Complexity Finset

/-- Chebyshev's inequality for bounded estimates that are independent given `a`, and whose means are uncorrelated. -/
theorem pr_sum_far_le {A U : Type} [Fintype U] (ρ : Law A) (X : U → A → Law ℤ)
    (bounded : ∀ u a, ∀ z ∈ (X u a).support, |(z : ℝ)| ≤ 1)
    (uncorrelated : ∀ u u', u ≠ u' → (ρ.ex fun a => ((X u a).ex fun z => z) * (X u' a).ex fun z => z) =
      ((ρ.bind (X u)).ex fun z => z) * (ρ.bind (X u')).ex fun z => z) {t : ℝ} (pos : 0 < t) :
    ((ρ.bind fun a => Law.pi fun u => X u a).pr fun x => t ≤ |∑ u, (x u : ℝ) - ∑ u, (ρ.bind (X u)).ex fun z => z|) ≤
      Fintype.card U / t ^ 2 := by
  set all := ρ.bind fun a => Law.pi fun u => X u a
  have each (u : U) (g : ℤ → ℝ) : (all.ex fun x => g (x u)) = (ρ.bind (X u)).ex g :=
    ρ.ex_congr fun a => Law.ex_pi_apply (fun u => X u a) u g
  have far := all.chebyshev (fun x => ∑ u, (x u : ℝ)) pos
  rw [all.variance_sum_of_uncorrelated _ (fun u x => (x u : ℝ)) fun u _ u' _ ne => ?_] at far
  · simp only [Law.ex_sum, each _ fun z => z] at far
    refine far.trans (div_le_div_of_nonneg_right
      ((sum_le_sum (g := fun _ => 1) fun u _ => ?_).trans (by simp)) (sq_nonneg t))
    exact (all.variance_le_ex_sq _).trans ((each u fun z => (z : ℝ) ^ 2).trans_le
      (ρ.ex_le_const fun a => Law.ex_le_const_support _ fun z hz => (sq_le_one_iff_abs_le_one _).2 (bounded u a z hz)))
  · rw [each u fun z => z, each u' fun z => z, ← uncorrelated u u' ne]
    refine ρ.ex_congr fun a => (((Law.mutuallyIndep_pi fun u => X u a).indep ne).ex_mul (fun z => z) fun z => z).trans ?_
    rw [Law.ex_pi_apply (fun u => X u a) u fun z => z, Law.ex_pi_apply (fun u => X u a) u' fun z => z]

variable {n ℓ d : ℕ} [NeZero n]

/-! ## The algorithm -/

/-- Flip position `j` of sample `i` in each of the `n ^ d` mixtures, and add up one estimate of its score from each. -/
def totalScore (estimate : ZMod n → Samples n ℓ → Law ℤ) (i : Fin ℓ) (σ : F2) (j : ZMod n) (S : Fin (d + 1) → Samples n ℓ) :
    Law ℤ :=
  (Law.pi fun u : Fin d → ZMod n => (unif (Fin ℓ → F2)).bind fun z =>
    estimate j (addErrors (combine σ u z S) (errorAt i j))).map fun x => ∑ u, x u

/-- The paper's `Ĝ`: the positions whose total score reaches the threshold `θ`. -/
def positions (estimate : ZMod n → Samples n ℓ → Law ℤ) (i : Fin ℓ) (σ : F2) (θ : ℕ) (S : Fin (d + 1) → Samples n ℓ) :
    Law (Finset (ZMod n)) :=
  (Law.pi fun j => totalScore estimate i σ j S).map fun Y => univ.filter fun j => (θ : ℤ) ≤ Y j

/-! ## Its analysis -/

/-- `estimate` estimates the scores at level `k`, as in Lemma 5.6(b). -/
structure Estimates (estimate : ZMod n → Samples n ℓ → Law ℤ) (det : Detector n ℓ) (k : ℕ) : Prop where
  bounded : ∀ j S, ∀ z ∈ (estimate j S).support, |(z : ℝ)| ≤ 1
  mean : ∀ j s x, ((unif (Fin ℓ → R n)).ex fun a => (estimate j (samplesOf a s x)).ex fun z => z) = det.score k j x

/-- The hypotheses of Lemma 7.3, with "for large `n`" spelled out. The samples have errors from `P_μ`. -/
structure Suitable (det : Detector n ℓ) (k d : ℕ) (μ : ℝ) : Prop where
  valid : det.Valid
  level : k < det.K
  /-- The errors of `d + 1` samples make up one part. -/
  part : det.μ = (d + 1 : ℕ) * μ
  pos : 0 < det.V k
  /-- One more part of background hardly lengthens the fingerprints. -/
  flat : det.V (k + 1) ≤ 1.001 * det.V k
  large : 10 ^ 5 * Real.exp (-(det.μ / 3)) ≤ det.V k ^ 2
  small : 10 ^ 6 * det.μ ^ 2 + 1 ≤ n
  mixtures : 10 ^ 5 * n ≤ (n : ℝ) ^ d * det.V k ^ 2

variable (det : Detector n ℓ) (k : ℕ)

/-- The paper's `Y_j`: the score of the flipped position `j`, averaged over the mixtures of the errors `e`. -/
def meanScore (j : ZMod n) (e : Fin (d + 1) → Errors n ℓ) : ℝ :=
  (unif (Fin d → ZMod n)).ex fun u => det.score k j (mix u e + errorAt det.i j)

/-- The paper's `G`: the positions that are sure to pass. They depend only on the errors. -/
def sure (e : Fin (d + 1) → Errors n ℓ) : Finset (ZMod n) := univ.filter fun j => 3 * det.V k / 4 ≤ meanScore det k j e

variable {det k} [Fact n.Prime] {μ : ℝ} {estimate : ZMod n → Samples n ℓ → Law ℤ}

/-- Step 1: the estimates are accurate. -/
theorem pr_totalScore_far_le (h : Estimates estimate det k) (odd : Odd n) (s : R n) (e : Fin (d + 1) → Errors n ℓ)
    (j : ZMod n) {r : ℝ} (pos : 0 < r) :
    ((unif (Fin (d + 1) → Fin ℓ → R n)).ex fun a =>
      (totalScore estimate det.i s.parity j fun t => samplesOf (a t) s (e t)).pr fun Y =>
        r ≤ |Y - (n : ℝ) ^ d * meanScore det k j e|) ≤ (n : ℝ) ^ d / r ^ 2 := by
  let X (u : Fin d → ZMod n) (b : Fin ℓ → R n) : Law ℤ := estimate j (samplesOf b s (mix u e + errorAt det.i j))
  have mean (u : Fin d → ZMod n) : (((unif _).bind fun a => (unif _).bind fun z => X u (multipliers u z a)).ex fun z => z) =
      det.score k j (mix u e + errorAt det.i j) := (ex_multipliers u fun b => (X u b).ex fun z => z).trans (h.mean ..)
  have far := pr_sum_far_le (unif _) (fun u a => (unif _).bind fun z => X u (multipliers u z a))
    (fun _ _ _ hz => (Law.mem_support_bind.1 hz).elim fun _ hz => h.bounded _ _ _ hz.2)
    (fun u u' ne => by
      rw [mean, mean, ← h.mean j s, ← h.mean j s]
      exact ex_multipliers_mul odd ne (fun b => (X u b).ex fun z => z) fun b => (X u' b).ex fun z => z) pos
  have card : (Fintype.card (Fin d → ZMod n) : ℝ) = (n : ℝ) ^ d := by simp
  simp only [mean] at far
  rw [sum_eq_card_mul_ex_unif fun u : Fin d → ZMod n => det.score k j _, card] at far
  simpa only [totalScore, combine_samplesOf, addErrors_samplesOf, Law.pr_map, Law.pr_bind, Int.cast_sum, meanScore] using far

namespace Suitable
variable (h : Suitable det k d μ)
include h

omit [Fact n.Prime] in
theorem nonneg : 0 ≤ μ := nonneg_of_mul_nonneg_right (h.part ▸ zero_le_one.trans h.valid.one_le) (Nat.cast_pos.2 d.succ_pos)

omit [Fact n.Prime] in
/-- The bound on false alarms in Proposition 5.5 is tiny, even when multiplied by the number of errors. -/
theorem alarms_le : det.μ * (det.μ / (n - 1) * (det.V k * det.V (k + 1))) ≤ 1.001 / 10 ^ 6 * det.V k ^ 2 := by
  have one := h.valid.one_le
  have pos : (0 : ℝ) < n - 1 := by nlinarith only [one, h.small]
  calc det.μ * (det.μ / (n - 1) * (det.V k * det.V (k + 1)))
      = det.μ ^ 2 / (n - 1) * (det.V k * det.V (k + 1)) := by ring
    _ ≤ det.μ ^ 2 / (n - 1) * (det.V k * (1.001 * det.V k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.flat h.pos.le) (by positivity)
    _ ≤ 1 / 10 ^ 6 * (det.V k * (1.001 * det.V k)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 (by linarith [h.small])) (by nlinarith only [h.pos])
    _ = _ := by ring

/-- Step 2: most positions are sure to pass. -/
theorem pr_notMem_sure_le (j : ZMod n) : (((errors n ℓ μ).iid (Fin (d + 1))).pr fun e => j ∉ sure det k e) ≤ 1 / 30 := by
  have pos := h.pos
  have jensen : (((errors n ℓ μ).iid (Fin (d + 1))).ex fun e => (meanScore det k j e - det.V k) ^ 2) ≤
      (errors n ℓ det.μ).ex fun e => (det.score k j (e + errorAt det.i j) - det.V k) ^ 2 := calc
    _ ≤ ((errors n ℓ μ).iid (Fin (d + 1))).ex fun e => (unif (Fin d → ZMod n)).ex fun u =>
        (det.score k j (mix u e + errorAt det.i j) - det.V k) ^ 2 :=
      Law.ex_mono _ fun e => le_of_eq_of_le (by rw [Law.ex_sub, Law.ex_const, meanScore]) (Law.ex_sq_le _ _)
    _ = _ := by
      rw [Law.ex_comm, h.part]
      simp only [ex_mix h.nonneg _ fun e => (det.score k j (e + errorAt det.i j) - det.V k) ^ 2, Law.ex_const]
  have alarms := (le_mul_of_one_le_left ((Law.ex_nonneg _ _ fun _ => sq_nonneg _).trans (h.valid.false_alarms h.level j))
    h.valid.one_le).trans h.alarms_le
  have quarter : 0 < (det.V k / 4) ^ 2 := by positivity
  calc _ ≤ ((errors n ℓ μ).iid (Fin (d + 1))).pr fun e => (det.V k / 4) ^ 2 ≤ (meanScore det k j e - det.V k) ^ 2 :=
        Law.pr_mono _ fun e low => by
          have low : meanScore det k j e < 3 * det.V k / 4 := by simpa [sure] using low
          nlinarith only [low, pos]
    _ ≤ _ := Law.pr_ge_le _ (fun _ => sq_nonneg _) quarter
    _ ≤ 1 / 30 := (div_le_iff₀ quarter).2 (by
      linarith [h.valid.variance_score h.level j, h.large, mul_le_mul_of_nonneg_left h.flat pos.le])

/-- Step 3: a position with an error almost never has a high score. -/
theorem pr_error_high_le (j : ZMod n) : (((errors n ℓ μ).iid (Fin (d + 1))).pr fun e =>
    (e 0 det.i).coeff j = 1 ∧ det.V k / 4 ≤ meanScore det k j e) ≤ 1 / 200 / n := by
  have pos := h.pos
  have hn : (0 : ℝ) < n := cast_pos
  have quarter : 0 < (det.V k / 4) ^ 2 := by positivity
  have flip (u : Fin d → ZMod n) : (((errors n ℓ μ).iid (Fin (d + 1))).ex fun e =>
      if (e 0 det.i).coeff j = 1 then det.score k j (mix u e + errorAt det.i j) ^ 2 else 0) ≤
        1 / 200 / n * (det.V k / 4) ^ 2 := by
    refine (ex_mix_flip_le h.nonneg u (g := fun e => det.score k j e ^ 2) (fun _ => sq_nonneg _) det.i j).trans ?_
    have le : μ ≤ det.μ := h.part ▸ le_mul_of_one_le_left h.nonneg (by simp)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div (1 / 200), div_le_div_iff_of_pos_right hn, ← h.part]
    linarith [h.alarms_le, mul_le_mul le (h.valid.false_alarms h.level j) (Law.ex_nonneg _ _ fun _ => sq_nonneg _)
      (h.nonneg.trans le)]
  calc _ ≤ ((errors n ℓ μ).iid (Fin (d + 1))).pr fun e => (det.V k / 4) ^ 2 ≤ (unif (Fin d → ZMod n)).ex fun u =>
        if (e 0 det.i).coeff j = 1 then det.score k j (mix u e + errorAt det.i j) ^ 2 else 0 :=
      Law.pr_mono _ fun e ⟨error, high⟩ => by
        simp only [ite_eq_left error]
        exact (pow_le_pow_left₀ (by positivity) high 2).trans (Law.ex_sq_le _ _)
    _ ≤ _ := Law.pr_ge_le _ (fun _ => Law.ex_nonneg _ _ fun _ => by split_ifs <;> positivity) quarter
    _ ≤ _ := (div_le_iff₀ quarter).2 ((Law.ex_comm ..).trans_le (Law.ex_le_const _ flip))

/-- **Lemma 7.3.** With high probability the algorithm finds all the sure positions, and only error-free ones. -/
theorem pr_positions_le (estimates : Estimates estimate det k) (odd : Odd n) (s : R n) :
    (((errors n ℓ μ).iid (Fin (d + 1))).ex fun e => (unif (Fin (d + 1) → Fin ℓ → R n)).ex fun a =>
      (positions estimate det.i s.parity ⌈(n : ℝ) ^ d * (det.V k / 2)⌉₊ fun t => samplesOf (a t) s (e t)).pr fun found =>
        ¬(sure det k e ⊆ found ∧ ∀ j ∈ found, (e 0 det.i).coeff j = 0)) ≤ 1 / 100 := by
  have pos := h.pos
  have hn : (0 : ℝ) < n := cast_pos
  have power := pow_pos hn d
  have union : Fintype.card (ZMod n) * (1 / 200 / n : ℝ) = 1 / 200 := by rw [ZMod.card, mul_div_cancel₀ _ hn.ne']
  have high := Law.pr_exists_le_card_mul_const _ h.pr_error_high_le
  refine (Law.ex_le_add_pr _ (c := 1 / 200) (by norm_num) (fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
    (bad := fun e : Fin (d + 1) → Errors n ℓ => ∃ j, (e 0 det.i).coeff j = 1 ∧ det.V k / 4 ≤ meanScore det k j e)
    fun e low => ?_).trans (by linarith)
  have margin : 0 < (n : ℝ) ^ d * (det.V k / 4) := by positivity
  have rare : (n : ℝ) ^ d / ((n : ℝ) ^ d * (det.V k / 4)) ^ 2 ≤ 1 / 200 / n :=
    (div_le_div_iff₀ (pow_pos margin 2) hn).2 (by linarith [mul_le_mul_of_nonneg_left h.mixtures power.le, mul_pos power hn])
  have accurate (j : ZMod n) := (pr_totalScore_far_le estimates odd s e j margin).trans rare
  refine le_trans ?_ ((sum_le_sum (s := univ) fun j _ => accurate j).trans_eq (by simpa using union))
  rw [← Law.ex_sum]
  refine Law.ex_mono _ fun a => le_trans ?_ ((Law.pr_exists_le _ _).trans_eq (sum_congr rfl fun j _ => Law.pr_pi_apply
    (fun j => totalScore estimate det.i s.parity j fun t => samplesOf (a t) s (e t)) j _))
  rw [positions, Law.pr_map]
  refine Law.pr_mono _ fun Y wrong => ?_
  by_contra! near
  have passes (j : ZMod n) : (⌈(n : ℝ) ^ d * (det.V k / 2)⌉₊ : ℤ) ≤ Y j ↔ (n : ℝ) ^ d * (det.V k / 2) ≤ Y j := by
    rw [Int.natCast_ceil_eq_ceil (by positivity), Int.ceil_le]
  simp only [sure, subset_iff, mem_filter, mem_univ, true_and, passes] at wrong
  refine wrong ⟨fun j hj => ?_, fun j hj => (F2.eq_zero_or_one _).resolve_right fun error => low ⟨j, error, ?_⟩⟩
  · linarith [(abs_lt.1 (near j)).1, mul_le_mul_of_nonneg_left hj power.le]
  · exact le_of_mul_le_mul_left (by linarith [(abs_lt.1 (near j)).2]) power

end Suitable
end RingLPN.Few
