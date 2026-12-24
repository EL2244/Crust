import RingLPN.Detector.Symmetrize

/-! # Estimating a score (Lemma 5.6)

Three calls to the distinguisher give an unbiased estimate of a score, from samples whose errors we do not know. Part (a) of the
lemma, which estimates `V k`, is not needed, because the solvers guess the level. -/

noncomputable section
namespace RingLPN
open Complexity

variable {n ℓ : ℕ} [NeZero n]

/-- Add `r` parts of padding to the samples and ask `D`. The answer is the integer 0 or 1. -/
def padded (D : Distinguisher n ℓ) (μ : ℝ) (r : ℕ) (S : Samples n ℓ) : Law ℤ :=
  (errors n ℓ (r * μ)).bind fun y => (D (addErrors S y)).map fun b => if b = 1 then 1 else 0

/-- An estimate of the fingerprint of position `j` at the background `y`, from samples of our own. -/
def estimateFingerprint (D : Distinguisher n ℓ) (i : Fin ℓ) (μ : ℝ) (r : ℕ) (j : ZMod n) (y : Errors n ℓ) : Law ℤ :=
  (unif (Fin ℓ → R n)).bind fun a => (unif (ZMod n)).bind fun j' =>
    (padded D μ r (samplesOf a 0 (y + errorAt i j))).bind fun here =>
      (padded D μ r (samplesOf a 0 (y + errorAt i j'))).map fun elsewhere => here - elsewhere

/-- An estimate of the score of position `j`. Draw a background of `k` parts, add it and `r` parts of padding to the samples,
and multiply the answer by an estimate of the fingerprint at that background. -/
def estimateScore (D : Distinguisher n ℓ) (i : Fin ℓ) (K : ℕ) (μ : ℝ) (k r : ℕ) (j : ZMod n) (S : Samples n ℓ) : Law ℤ :=
  (errors n ℓ (k * μ)).bind fun y => (padded D μ r (addErrors S y)).bind fun answer =>
    (estimateFingerprint D i μ (K - k) j y).map fun mark => answer * mark

variable (D : Distinguisher n ℓ) (i : Fin ℓ) (t K : ℕ) (μ : ℝ) (k : ℕ) (j : ZMod n)

theorem abs_estimateScore_le {r : ℕ} {S : Samples n ℓ} {z : ℤ} (h : z ∈ (estimateScore D i K μ k r j S).support) :
    |(z : ℝ)| ≤ 1 := by
  simp only [estimateScore, estimateFingerprint, padded, Law.mem_support_bind, Law.mem_support_map] at h
  obtain ⟨y, -, _, ⟨_, -, b, -, rfl⟩, _, ⟨a, -, j', -, _, ⟨_, -, b', -, rfl⟩, _, ⟨_, -, b'', -, rfl⟩, rfl⟩, rfl⟩ := h
  split_ifs <;> norm_num

/-- Adding fresh samples makes the multipliers uniform, at the price of their errors. -/
theorem add_fresh_samples {β : Type} (A : Samples n ℓ → Law β) (ψ : Law (R n)) (a : Fin ℓ → R n) (s : R n) (x : Errors n ℓ) :
    ((samples ℓ ψ s).bind fun fresh => A (samplesOf a s x + fresh)) =
      (ψ.iid (Fin ℓ)).bind fun e => (unif (Fin ℓ → R n)).bind fun a => A (samplesOf a s (e + x)) := by
  have add (a' e : Fin ℓ → R n) : samplesOf a s x + samplesOf a' s e = samplesOf (a + a') s (e + x) :=
    funext fun i => Prod.ext rfl (by simp only [samplesOf, Pi.add_apply, Prod.snd_add]; ring)
  rw [samples, iid_sample, Law.bind_bind]
  refine Law.bind_congr _ fun e => ?_
  rw [law_bind]
  conv_rhs => rw [← law_add_left a, law_bind]
  simp only [add]

variable [Fact n.Prime]

theorem ex_padded (s : R n) (x : Errors n ℓ) :
    ((unif (Fin ℓ → R n)).ex fun a => (padded (symmetrized D i t) μ (K - k) (samplesOf a s x)).ex fun z => z) =
      (detector D i t K μ).F k x := by
  simp only [padded, Law.ex_bind, Law.ex_map, addErrors_samplesOf, Int.cast_ite, Int.cast_one, Int.cast_zero, ← Law.pr_eq]
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun y => ?_)
  exact (acceptance_symmetrized D i t s _).trans (acceptance_symmetrized D i t 0 _).symm

theorem ex_estimateFingerprint (y : Errors n ℓ) :
    ((estimateFingerprint (symmetrized D i t) i μ (K - k) j y).ex fun z => z) = (detector D i t K μ).fingerprint k j y := by
  simp only [estimateFingerprint, Law.ex_bind, Law.ex_map, Int.cast_sub, Law.ex_sub, Law.ex_const,
    Law.ex_comm _ (unif (ZMod n)), ex_padded]
  rfl

theorem ex_estimateScore_of_padding (k' : ℕ) (s : R n) (x : Errors n ℓ) :
    ((unif (Fin ℓ → R n)).ex fun a =>
      (estimateScore (symmetrized D i t) i K μ k (K - k') j (samplesOf a s x)).ex fun z => z) =
        (errors n ℓ (k * μ)).ex fun y => (detector D i t K μ).F k' (x + y) * (detector D i t K μ).fingerprint k j y := by
  simp only [estimateScore, Law.ex_bind, Law.ex_map, Int.cast_mul, Law.ex_const_mul, ex_estimateFingerprint,
    Law.ex_comm _ (errors n ℓ _), Law.ex_mul_const, addErrors_samplesOf, ex_padded]

/-- **Lemma 5.6(b).** Over uniform multipliers, the mean of the estimate is the score, whatever the secret. -/
theorem ex_estimateScore (s : R n) (x : Errors n ℓ) :
    ((unif (Fin ℓ → R n)).ex fun a =>
      (estimateScore (symmetrized D i t) i K μ k (K - (k + 1)) j (samplesOf a s x)).ex fun z => z) =
        (detector D i t K μ).score k j x := ex_estimateScore_of_padding ..

/-- **Lemma 5.6(c).** To ask about the same errors again, add fresh samples, whose errors take the place of one part of the
padding. The law of the estimate then does not depend on the multipliers. -/
theorem exists_law_estimateScore (hμ : 1 ≤ μ) (hk : k + 2 ≤ K) (s : R n) (x : Errors n ℓ) : ∃ Z : Law ℤ,
    (∀ a, ((samples ℓ (poisson n μ) s).bind fun fresh =>
      estimateScore (symmetrized D i t) i K μ k (K - (k + 2)) j (samplesOf a s x + fresh)) = Z) ∧
    (Z.ex fun z => z) = (detector D i t K μ).score k j x ∧ ∀ z ∈ Z.support, |(z : ℝ)| ≤ 1 := by
  refine ⟨_, fun a => add_fresh_samples _ _ a s x, ?_, fun z hz => ?_⟩
  · rw [Law.ex_bind, Law.ex_congr _ fun e => (Law.ex_bind ..).trans (ex_estimateScore_of_padding D i t K μ k j _ s _),
      Law.ex_comm]
    refine Law.ex_congr _ fun y => ?_
    rw [Law.ex_mul_const, ← (detector_valid D i t K hμ).ex_F_succ hk (x + y)]
    simp only [add_assoc, detector_μ]
  · simp only [Law.mem_support_bind] at hz
    obtain ⟨_, -, _, -, hz⟩ := hz
    exact abs_estimateScore_le _ _ _ _ _ _ hz

end RingLPN
