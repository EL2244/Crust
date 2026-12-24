import ShannonKEM.ClassicalSecurity.ManyCiphertexts.HitsAreRare
/-!
# An eavesdropper on the pre-keys

The theorem with corruptions ends with an attacker who makes no decapsulation queries. The three steps of
`pre_keys_look_uniform` apply to her too, and the second has no term for decryption failures.
-/
noncomputable section
set_option exponentiation.threshold 1000

namespace ShannonKEM.Transform.Corruptions
open Classical
open Function (Injective)
variable {U S lm : ℕ} {P : Encryption lm} (dest : Fin S → Fin U) (who : Empty → Fin U)
  (E : InnerAttacker lm Empty P.Ciphertext (P.InnerInput U S)) (sizes : CountersFit P)
include sizes

/-- Without decapsulation queries, only a hit separates the game from the simulated run. -/
theorem eavesdropper_sameOutput (seed sk points preKeys z H) (distinct : Injective points)
    (noHit : ¬ ScoresHit P dest who E seed sk points preKeys (fun s => tag (z (s, 0)))
      (fun s j => z (s, j.succ)) H) :
    SameOutput P dest who E seed sk points preKeys z H := by
  obtain ⟨-, -, encryption, publicKeys⟩ :=
    scheme_eq_of_coins_changed seed sk sizes (changes_only_coins dest seed points sizes z H)
  simp only [SameOutput, AcceptsRelabelled, encryption, publicKeys,
    coins_of_challenge dest seed points sizes z H distinct]
  refine run_iff_run_from_table (bad' := NoEvent) (answer_of_not_challengeQuery dest seed points sizes z H)
    (·.elim) (·.elim) (·.elim) (·.elim) (·.elim) E _ _ _ (EntriesSatisfy.of_empty_table _ _) noHit (fun never => ?_) (·.elim)
  exact (runReaches_exists (q := fun (_ : Empty) _ => False) (ok := fun _ => True) (fun _ => False.elim) E _ _ _
    never).elim (·.elim)

attribute [local irreducible] avg

/-- Her advantage is at most the probability of a hit, or of a collision of two points. -/
theorem eavesdropper_advantage_le_hits [Fintype P.Sk] [Nonempty P.Sk] (long : 64 ≤ lm) :
    P.advantageUniformKeys dest who E ≤ P.hitProb dest who E + S ^ 2 / 2 ^ 320 := by
  have given (seed sk points) : Near (acceptGivenPoints P dest who E seed sk points True)
      (acceptGivenPoints P dest who E seed sk points False)
      (simulatedProb P (ScoresHit P dest who E seed sk points) + ind (¬ Injective points)) :=
    have range := acceptGivenPoints_mem_unit P dest who E seed sk points
    near_add_ind_not _ (range _) (range _) (simulatedProb_mem_unit P _).1 fun distinct =>
      near_of_sameOutput dest who E seed sk points sizes distinct _ fun preKeys z H =>
        eavesdropper_sameOutput dest who E sizes seed sk points preKeys z H distinct
  have total := near_avg fun seed => near_avg fun sk => near_avg (given seed sk)
  simp only [avg_add, avg_const] at total
  exact (abs_sub_le_iff.2 total).trans (add_le_add le_rfl (pr_points_collide long))

end ShannonKEM.Transform.Corruptions

namespace ShannonKEM.Scheme
open Transform
attribute [local irreducible] avg
variable [Coding] {R : Parameters} {C : Constants} {n r G Φa Φb W W' U S T h : ℕ}

/-- **The pre-keys look uniform to an eavesdropper.** The bound is `boundOnHits`, written out, with two
small terms for collisions and guessed key seeds. -/
theorem eavesdropper_advantage_le (p : Weights) (setting : ReductionSetting R C n r G Φa Φb W W') (dest : Fin S → Fin U)
    (who : Empty → Fin U)
    (E : InnerAttacker R.lm Empty R.encryption.withLongTag.Ciphertext (R.encryption.withLongTag.InnerInput U S))
    (hashCost : 2 ^ 14 ≤ h) (cost : E.cost h 0 ≤ T) :
    |R.encryption.withLongTag.innerGameProb id dest who E True - R.encryption.withLongTag.innerGameProb id dest who E False| ≤
      (T + G + 4 + S * (2 ^ C.s - R.chainLength * 2 ^ 13) + U * 2 ^ C.u : ℕ) *
        (U * p.lossForKey Φa / W +
          S * (p.lossForCiphertext Φb + p.lossForGuess Φb * (T / h * (16385 / 16384 * (R.chainLength : ℚ)⁻¹) / 2 ^ R.lm)) / W' +
          U / 2 ^ 317) +
      T / h * (16385 / 16384 * (R.chainLength : ℚ)⁻¹ *
        (p.factorForGuess * (U * (1 + S * (S * S) / 2 ^ 256) + S * p.excessForGuess) / 2 ^ R.lm)) +
      3 * (S * S) / 2 ^ 320 := by
  have fit := simulationFits_of_costsFit setting.costs
  have keys_from_seeds := advantage_le_advantageUniformKeys (φ := id) dest who E setting.blockNumbersFit
    setting.keyBlocksFit (fun _ => rfl) (by omega) cost
  have needs_a_hit :=
    Transform.Corruptions.eavesdropper_advantage_le_hits dest who E setting.blockNumbersFit fit.message.1
  have few_hits := hits_are_rare p setting dest who E hashCost nofun cost
  have coincidences := coincidences_le (G := G) (U := U) (S := S) (T := T) fit hashCost
  have unused : 0 ≤ triesPerQuery R * (T / h) * (U / 2 ^ 312) + (S + T * U) / 2 ^ 448 +
      U ^ 2 / 2 ^ 320 + S ^ 2 / 2 ^ 321 := by positivity
  simp only [boundOnHits, hitSources, blindGuess, costOfTrial, triesPerQuery] at few_hits coincidences unused
  linear_combination keys_from_seeds + needs_a_hit + few_hits + coincidences + unused

end ShannonKEM.Scheme
