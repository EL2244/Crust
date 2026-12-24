import EitherKEM.LWE.Experiment
/-!
# A message under a uniform mask can only be guessed (Step 5 of Theorem 11.5)

If the vectors that mask the message of a challenge are uniform, the attacker's input does not depend on that message.
It enters the run only through the membership checks, so Lemma 11.3 applies. The stops for the other challenges are the
further stops of that lemma.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function Sum ShannonKEM.KEM
variable {L : Level} (X : L.Implementation) {J : ℕ} (B : L.LWEAttacker J)

/-- The number of queries at which a stop counts. -/
def _root_.EitherKEM.Usage.checked (u : Usage) (measured : Bool) : ℝ := if measured then u.Q else u.N + u.Nd + u.Q

/-- Give the challenge `c` the message μ. -/
def withMessage (c : Fin J) (x : Fin J → L.Point) (μ : L.Message) : Fin J → L.Point := update x c (x c ∘ inl ⧺ μ)

/-- That message may be drawn last. -/
theorem ex_withMessage (seed ζ : Seed) (c : Fin J) (φ : Choices L J → ℝ) : (choices seed ζ).ex φ =
    (choices seed ζ).ex fun ω => (unif L.Message).ex fun μ => φ { ω with point := withMessage c ω.point μ } := by
  have part : IsPart (fun x : Fin J → L.Point => x c ∘ inr) (withMessage c) :=
    ⟨fun _ _ => by simp [withMessage], fun _ => by simp [withMessage], fun _ _ _ => by simp [withMessage]⟩
  simp only [choices, Law.ex_bind, Law.ex_map]
  refine (congrArg (Law.ex · _) (part.law_eq id)).trans (Law.ex_congr (unif (Fin J → L.Point)) fun x => ?_)
  simp only [Law.ex_comm _ (unif L.Message)]
  rfl

/-- A change of the message is made up for by a shift of its mask. -/
theorem shown_withMessage (ω : Choices L J) (c μ Â v) (w : L.lwe.Challenge) :
    { ω with point := withMessage c ω.point μ }.shown Â (update v c (encode (ω.point c ∘ inr) - encode μ + w)) =
      ω.shown Â (update v c w) := by
  refine congrArg (Shown.mk _ _) (funext fun c' => ?_)
  obtain rfl | other := eq_or_ne c' c
  · simp only [withMessage, update_self, elim_comp_inl, elim_comp_inr]
    rw [add_right_comm, sub_add_cancel, add_comm w]
  · simp only [withMessage, update_of_ne other]

variable [L.Listed]

/-- One run rarely stops at a message that is independent of it. -/
theorem oneRun_rarely_stops (v : Shown L J) (Γ H key x measured) (c : Fin J) :
    (unif L.Message).ex (fun μ => (oneRun X B v Γ H key (withMessage c x μ) measured).pr (c ∈ ·)) ≤
      4 * (usage B).checked measured * (1 / 2 ^ L.lwe.m) := by
  have hidden : IsHidden (unif L.Message) (fun μ => punctures X v Γ (withMessage c x μ))
      (fun μ q => x c ∘ inl ⧺ μ = about X v.pk Γ q.kind q.input) (1 / 2 ^ L.lwe.m) := by
    refine ⟨fun μ k q => x c ∘ inl ⧺ μ = about X v.pk Γ k q, fun k q => ∃ c' ≠ c, x c' = about X v.pk Γ k q,
      fun μ k q => exists_update_iff x (fun _ y => y = about X v.pk Γ k q), fun k q => ?_, fun _ _ _ => id⟩
    refine (Law.pr_mono _ fun μ => congrArg (· ∘ inr)).trans ((pr_bits_eq (about X v.pk Γ k q ∘ inr)).trans_le ?_)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    rfl
  have stops (μ) := pr_oneRun X B v Γ H key (withMessage c x μ) measured (· = c)
  simp only [exists_eq_left, Counts, withMessage, update_self] at stops
  simp only [withMessage, stops]
  cases measured
  · simpa [Usage.checked, withMessage] using hidden.rarely_stops B _ (input X v key)
  · simpa [Usage.checked, withMessage] using hidden.rarely_stops_superposed B _ (input X v key)

/-- **If the key and the challenge `c` are uniform, the experiment rarely stops for `c`.** -/
theorem uniform_rarely_stops (seed ζ : Seed) (measured : Bool) (c : Fin J) :
    (L.lwe.uniformAt (experiment X B seed ζ measured) c).pr (c ∈ ·) ≤
      4 * (usage B).checked measured * (1 / 2 ^ L.lwe.m) := by
  simp only [OneInstance.Parameters.uniformAt, OneInstance.Parameters.withChallenge, experiment, Law.pr_bind]
  refine Law.ex_le_const _ fun Â => ?_
  simp only [Law.ex_comm (unif L.lwe.Challenge)]
  refine Law.ex_le_const _ fun v => (ex_withMessage seed ζ c _).trans_le (Law.ex_le_const _ fun ω => ?_)
  -- Shift the mask, so that the attacker is shown the same for every message.
  rw [Law.ex_congr _ fun μ => (ex_unif_comp (law_add_left (encode (ω.point c ∘ inr) - encode μ)) _).symm]
  simp only [Choices.run, Law.pr_bind, shown_withMessage]
  simp only [Law.ex_comm (unif L.Message)]
  exact Law.ex_le_const _ fun w => Law.ex_le_const _ fun Γ => Law.ex_le_const _ fun H =>
    oneRun_rarely_stops X B _ Γ (ω.hash Â Γ H) _ ω.point measured c

end EitherKEM.LWE
