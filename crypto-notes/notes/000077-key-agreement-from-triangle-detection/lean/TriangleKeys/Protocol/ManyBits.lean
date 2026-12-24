import TriangleKeys.Protocol.Drawing
import TriangleKeys.Protocol.Hybrid
import TriangleKeys.Protocol.Withstanding

/-!
# Alice's message as a public key (Corollary 8.11)

The eavesdropper of the hybrid argument plays Bob `t` times. A protocol that withstands polynomially more than Bob's cost
leaves room for this when `t` is a small power of `n`.
-/

namespace TriangleKeys
open Filter
set_option synthInstance.maxSize 1024

/-- Agreement on all the bits follows from a union bound. -/
theorem Protocol.abs_errorOfMany_le {Message Secret Answer : Type} (P : Protocol Message Secret Answer) (t : ℕ) :
    |P.errorOfMany t| ≤ t * P.error := by
  rw [errorOfMany, abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..), error, ← Law.ex_const_mul]
  refine P.alice.ex_mono fun (message, secret) => ?_
  simpa using Law.pr_exists_le_card_mul_const _ fun j : Fin t =>
    (Law.pr_pi_apply (fun _ => P.bob message) j fun run => P.aliceBit (secret, run.1) ≠ run.2).le

variable {Message Secret Answer : ℕ → Type} [∀ n, Written (Message n)] [∀ n, Written (Answer n)] {m : Model} {sizes : Sizes}
  {P : ∀ n, Protocol (Message n) (Secret n) (Answer n)} {ν σ σ' w a b c : ℝ} {t : ℕ → ℕ}

open Classical in
/-- Eve pays for `t` runs of Bob and one run of the test. -/
theorem Hybrid.samples_eve [Sized Message ν] [Sized Answer ν] [Param t c]
    {test : ∀ n, (Message n × (Fin (t n) → Answer n)) × Str (t n) → Law F2} (bob : Implemented m ν fun n => (P n).bob)
    (testing : Implemented m w test) (le : c + ν ≤ w) : Samples m w fun n => eve (P n) (test n) := by
  have bob : Samples m ν fun n => (P n).bob := bob.samples
  have testing : Samples m w test := testing.samples
  have playing : Samples m ν fun n (x : Message n × Prop) => play (P n) x.1 x.2 :=
    ((bob.call fun n (x : Message n × Prop) => x.1).prod .unif).step
      fun _ (_, real) (run, coin) => (run.1, if real then run.2 else coin)
  have hybrids : Samples m w fun n (x : (Message n × Answer n) × Fin (t n + 1)) => hybrid (P n) (t n) x.1.1 x.2 :=
    playing.each fun n (x : (Message n × Answer n) × Fin (t n + 1)) (i : Fin (t n)) => (x.1.1, i.val < x.2.val)
  refine .bind .unif_fin (hybrids.bind (.bind .unif ?_))
  exact (testing.call (a := w) fun n ((((message, answer), (j : Fin (t n + 1))), runs), guess) =>
    view message (replace runs j (answer, guess))).step fun _ (_, guess) verdict => if verdict = 1 then guess else guess + 1

/-- **Corollary 8.11,** for any protocol that withstands more than the cost of its parties. -/
theorem Withstands.encryptsManyBits [∀ n, Written (Secret n)] [hM : Sized Message a] [hA : Sized Answer b]
    (h : Withstands m sizes P σ') (works : Works m P ν) (parties : ν < σ') (tests : σ < σ')
    (messages : max a b ≤ ν := by exponents) : EncryptsManyBits m sizes P σ := by
  have := hM.mono (le_of_max_le_left messages)
  have := hA.mono (le_of_max_le_right messages)
  obtain ⟨w, above, below⟩ := exists_between (max_lt parties tests)
  obtain ⟨parties, tests⟩ := max_lt_iff.1 above
  obtain ⟨ξ, positive, secure⟩ := h.implemented below
  refine ⟨min (w - ν) (ξ / 2), lt_min (sub_pos.2 parties) (half_pos positive), fun ζ pos small => ?_⟩
  obtain ⟨cheap, few⟩ := lt_min_iff.1 small
  have runs := Param.size.floor_rpow pos.le
  refine ⟨(works.error.poly_mul runs.polyBounded).of_le (.of_forall fun n => (P n).abs_errorOfMany_le _),
    fun test cost => ?_⟩
  have eve := Hybrid.samples_eve works.bob (cost.hasExponent.mono tests.le).implemented (by linarith)
  replace pos : (0 : ℝ) < ζ := by exact_mod_cast pos
  have loss : ∀ᶠ n : ℕ in atTop, (⌊(n : ℝ) ^ (ζ : ℝ)⌋₊ + 1) * (n : ℝ) ^ (-ξ) < (n : ℝ) ^ (-(ζ : ℝ)) := by growth
  refine (secure _ eve.implemented).mp (loss.mono fun n loss bound => ?_)
  rw [Hybrid.advantageOfMany_eq_mul]
  exact (mul_le_mul_of_nonneg_left bound.le (by positivity)).trans_lt loss

end TriangleKeys
