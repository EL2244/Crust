import OneInstance.Definitions.Challenges
import Shared.Probability.Basic

/-!
# Eavesdropping as an experiment on syndromes (Section 4.1)

The public key can be read off `Â`, and a ciphertext is a list of syndromes under `Â` with the message added. If the
syndromes were uniform, the message would be perfectly hidden.
-/

noncomputable section
namespace OneInstance.Parameters
open Matrix Cryptography

variable (P : Parameters) {N : ℕ}

/-- The public key whose matrix is `Â`. -/
def keyOf (Â : P.TestMatrix) : P.PublicKey := (Â.toRows₁ᵀ, Â.toRows₂.row)

/-- The vectors `(0, 4096 μ j)` that carry the message. -/
def encode (μ : P.Message) : P.Challenge := fun j => Sum.elim 0 fun i => if μ j i then 4096 else 0

/-- Splits each vector into its parts `z j` and `b j`. -/
def ciphertextOf (v : P.Challenge) : P.Ciphertext := fun j => (v j ∘ .inl, v j ∘ .inr)

/-- The experiment masks a uniform message with its one challenge, and reports whether the eavesdropper finds it. -/
def game (E : P.Eavesdropper N) : P.Experiment 1 Bool := fun Â v =>
  (unif P.Message).bind fun μ =>
    (E (P.keyOf Â, P.ciphertextOf (v 0 + P.encode μ))).map fun guess => decide (∃ k, guess k = μ)

/-- A position is one of the `ℓA` vectors of the public key, or one of the `ℓB` syndromes that mask the message. -/
abbrev Position := Fin P.ℓA ⊕ Fin ℓB

/-- The test that inserts its input at a position, and accepts if the eavesdropper finds the message. -/
def messageTest : P.Position → P.Eavesdropper N → P.Test
  | .inl i, E => P.keyTest (P.game E) (· = true) i
  | .inr j, E => P.challengeTest (P.game E) (· = true) 0 j

/-- Encryption adds the message to the syndromes of the sender's secret vectors. -/
theorem enc_eq (key : P.PublicKey) (μ : P.Message) : P.scheme.enc key μ =
    ((P.sample.map (syndrome (P.keyMatrix key))).iid _).map fun v => P.ciphertextOf (v + P.encode μ) := by
  rw [Law.iid, Law.pi_map, Law.map_map]
  refine Law.map_congr (P.sample.iid (Fin ℓB)) fun secret =>
    funext fun j => Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (add_zero _).symm
  · exact congrArg (· + _) (zero_add _).symm

/-- With an honest key and an honest challenge, this is the eavesdropper's real task. -/
theorem real_game (E : P.Eavesdropper N) : (P.real (P.game E)).pr (· = true) = P.finds E := by
  simp only [real, withKey, game, finds, Encryption.view, enc_eq, Law.pr_bind, Law.pr_map, Law.ex_bind, Law.ex_map,
    decide_eq_true_eq]
  rw [Law.ex_comm (unif P.Message)]
  refine Law.ex_congr _ fun keys => ?_
  rw [Law.ex_comm (P.challenges 1 _)]
  exact Law.ex_congr _ fun μ => Law.ex_pi_apply (A := fun _ => P.Challenge) _ (0 : Fin 1) fun v : P.Challenge =>
    (E (keys.1, P.ciphertextOf (v + P.encode μ))).pr fun guess => ∃ k, guess k = μ

/-- With a uniform challenge her view is independent of the message, so only a lucky guess succeeds. -/
theorem uniformAt_game (E : P.Eavesdropper N) (c : Fin 1) : (P.uniformAt (P.game E) c).pr (· = true) ≤ N / 2 ^ P.m := by
  obtain rfl := Subsingleton.elim 0 c
  simp only [uniformAt, withChallenge, game, Function.update_self, Law.pr_bind, Law.pr_map, Law.ex_const, decide_eq_true_eq]
  refine Law.ex_le_const _ fun Â => ?_
  let wins (v : P.Challenge) (μ : P.Message) := (E (P.keyOf Â, P.ciphertextOf v)).pr fun guess => ∃ k, guess k = μ
  have lucky (guess : Fin N → P.Message) : ((unif P.Message).pr fun μ => ∃ k, guess k = μ) ≤ N / 2 ^ P.m := by
    have one (k) : ((unif P.Message).pr fun μ => guess k = μ) ≤ 1 / 2 ^ P.m := by
      rw [Law.pr_congr _ fun _ => eq_comm, pr_unif_eq]
      simp [m, pow_mul]
    simpa only [Fintype.card_fin, mul_one_div] using Law.pr_exists_le_card_mul_const _ one
  calc ((unif P.Challenge).ex fun v => (unif P.Message).ex fun μ => wins (v + P.encode μ) μ)
      = (unif P.Challenge).ex fun v => (unif P.Message).ex fun μ => wins v μ := by
        rw [Law.ex_comm, Law.ex_comm (unif P.Challenge)]
        exact Law.ex_congr _ fun μ => ex_unif_comp (law_add_right _) (wins · μ)
    _ ≤ _ := Law.ex_le_const _ fun v => (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ lucky)

end OneInstance.Parameters
