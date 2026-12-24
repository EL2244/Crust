import RingLPN.Hardness
import RingLPN.Sparse.HQC

/-! # The theorems in normal form, and the hardness of HQC's form (Section 9) -/

noncomputable section
namespace RingLPN
open Asymptotics Complexity Cryptography Filter

/-- Remark 9.1, followed by a reduction for uniform secrets. -/
theorem SearchToDecision.normalForm {c : ℕ} {least most most' loss : ℕ → ℝ} {count : ℕ → ℕ → ℕ}
    (reduction : SearchToDecision (c + 1) least most loss count)
    (counted : PTime enc fun p : Nat.Primes × ℕ => count p.1 (p.2 + 1)) (le : ∀ n, most' n ≤ most n) :
    SearchToNormalForm c least most' loss fun n ℓ => count n (ℓ + 1) := by
  obtain ⟨W, hW, solves⟩ := reduction
  obtain ⟨V, hV, keeps⟩ := sparse_secrets
  have efficient : ExactlyImplementable fun (p : Nat.Primes × ℕ) (D : Distinguisher p.1 p.2) =>
      (W (p.1, p.2 + 1)).run ((V (p.1, p.2)).run D) := by
    intro α e Q _ O p D S hp hD hS
    ptime [hW.oSample, hV.oSample]
  obtain ⟨W', hW', runs⟩ := efficient.exists_program (by ptime)
  refine ⟨W', hW', ?_⟩
  filter_upwards [solves, (eventually_ge_atTop 8).primes] with n solves eight ℓ w v D hℓ low high nonneg few noticeable
  rw [runs]
  refine solves (ℓ + 1) w v _ (by omega) low (high.trans (le n)) nonneg few <| le_trans ?_ <|
    (div_le_div_of_nonneg_right noticeable four_pos.le).trans (keeps n ℓ _ D (by omega))
  have one : (1 : ℝ) ≤ ℓ := mod_cast hℓ
  have large : (8 : ℝ) ≤ n := mod_cast eight
  rw [pow_succ', ← div_div, div_right_comm (ℓ : ℝ)]
  refine div_le_div_of_nonneg_right ((div_le_div_iff₀ (by linarith) four_pos).2 ?_) (by positivity)
  push_cast
  nlinarith

/-- **Remark 9.1**, applied to Theorems 1.1 and 7.1. -/
theorem normal_form_reductions : NormalFormReductions := fun c => by
  have wider (n : ℕ) : c * √n ≤ (c + 1 : ℕ) * √n := by gcongr; omega
  refine ⟨?_, fun η pos => ?_, ?_⟩
  · obtain ⟨k, reduction⟩ := logarithmic_loss (c + 1)
    exact ⟨k, reduction.normalForm (by ptime) wider⟩
  · obtain ⟨k, reduction⟩ := constant_loss (c + 1) η pos
    rw [show ((c + 1 : ℕ) + 2 : ℝ) = c + 3 by push_cast; ring] at reduction
    exact ⟨k, reduction.normalForm (by ptime) fun _ => le_rfl⟩
  · obtain ⟨C, pos, reduction⟩ := few_samples (c + 1)
    exact ⟨C, pos, reduction.normalForm (by ptime) wider⟩

open Exact Sparse in
/-- The normal form modulo `Φ` is HQC's form for a distinguisher that ignores the parities. -/
theorem normalAdvantage_reduce {n ℓ w : ℕ} [NeZero n] (odd : Odd n) (le : w ≤ n) (β : Fin ℓ → F2) (D : Distinguisher n ℓ) :
    normalAdvantage (fun S => D (reduce S)) (exactWeight n w) =
      advantage (fun S => D (reduce S)) (hqcSamples n w β) (hqcPairs n w β) := by
  rw [← normalAdvantage_lifted odd β _ le]
  exact congrArg (normalAdvantage · _) (funext fun S => congrArg D (funext fun i => by
    simp only [reduce, liftPair, modΦ_lift]))

/-- There are finitely many choices of the parities, so they may vary with `n`. -/
theorem HQCHard.of_const {N : Set Nat.Primes} {w : ℕ → ℕ} {ℓ : ℕ} (hard : ∀ β : Fin ℓ → F2, HQCHard N w fun _ => β)
    (β : ℕ → Fin ℓ → F2) : HQCHard N w β := fun D hD k => by
  have sum := tendsto_finsetSum Finset.univ fun b _ => hard b D hD k
  rw [Finset.sum_const_zero] at sum
  have nonneg (n : Nat.Primes) (b : Fin ℓ → F2) :
      0 ≤ (n : ℝ) ^ k * advantage (D n) (hqcSamples n (w n) b) (hqcPairs n (w n) b) := mul_nonneg (by positivity) (abs_nonneg _)
  exact squeeze_zero (fun n => nonneg n _) (fun n => Finset.single_le_sum (fun b _ => nonneg n b) (Finset.mem_univ _)) sum

/-- **Section 9.** A reduction with a polynomial-time distinguisher in place of its oracle is a polynomial-time solver. -/
theorem hqc_from_search : HQCFromSearch := by
  intro N w hw above order hard ℓ
  refine HQCHard.of_const fun β D hD => ?_
  obtain ⟨a, below⟩ := order.bound
  refine (superpolynomialDecay_iff_abs_isBoundedUnder _
    ((tendsto_natCast_atTop_atTop.comp tendsto_primes).mono_left inf_le_left)).2 fun c₀ =>
      isBoundedUnder_of_eventually_le (a := 1) (eventually_inf_principal.2 ?_)
  obtain ⟨C, M, pos, W, efficient, solves⟩ := hqc_form (max c₀ ⌈a⌉₊) ℓ
  obtain ⟨v, hv, few, hard⟩ := hard C M pos
  have told : PolyTime fun n : Nat.Primes => (n, w n, v n, β) := by
    have hw : PTime enc fun n : Nat.Primes => w n := hw.ptime.pull _ .self
    have hv : PTime enc fun n : Nat.Primes => v n := hv.ptime.pull _ .self
    efficient
  have fails := hard (fun n => (W (n, w n, v n, β)).run (D n)) (efficient.ppt (p := fun n => (n, w n, v n, β)) told hD)
  filter_upwards [solves, fails.eventually_cofinite_notMem, above.primes, below.primes, few.primes]
    with n solves fails low high few mem
  have one : (1 : ℝ) ≤ n := mod_cast n.2.pos
  rw [Real.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at high
  have constant : a ≤ (max c₀ ⌈a⌉₊ : ℕ) := (Nat.le_ceil a).trans (Nat.cast_le.2 (le_max_right ..))
  have small := lt_of_not_ge fun large => fails
    ⟨mem, solves _ _ β _ low (high.trans (mul_le_mul_of_nonneg_right constant (Real.sqrt_nonneg _))) few large⟩
  rw [abs_of_nonneg (by exact mul_nonneg (by positivity) (abs_nonneg _)), Function.comp_apply, ← le_div_iff₀' (by positivity)]
  exact small.le.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (le_max_left ..)))

/-- Truncation takes polynomial time, so hardness of HQC's form with two samples covers the truncated problem. -/
theorem HQCHard.truncated {N : Set Nat.Primes} {w : ℕ → ℕ} {β : ℕ → Fin 2 → F2} (hard : HQCHard N w β)
    {t : Nat.Primes → ℕ} (ht : PolyTime t) (lt : ∀ n, t n < n)
    {D : ∀ n : Nat.Primes, (R n × R n) × R n × Str (t n) → Law F2} (hD : PPT D) :
    SuperpolynomialDecay (cofinite ⊓ 𝓟 N) (fun n => (n : ℝ)) fun n =>
      advantage (D n) ((hqcSamples n (w n) (β n)).map (truncate (t n))) (hqcTruncatedPairs n (w n) (t n) (β n)) := by
  have length := ht.ptime
  simp only [truncation _ _ _ (β _) _ (lt _)]
  exact hard (fun n S => D n (truncate (t n) S)) (by unfold truncate; efficient [hD.call])

end RingLPN
