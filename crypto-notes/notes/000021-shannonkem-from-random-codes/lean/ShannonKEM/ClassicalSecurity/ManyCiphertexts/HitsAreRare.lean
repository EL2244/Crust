import ShannonKEM.ClassicalSecurity.ManyCiphertexts.AdvantagePerStep
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.ProgrammingTheMatrix
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.UnionBound
import ShannonKEM.DecryptionFailures.Decapsulation.KeysAgree
/-!
# Hits are rare if decoding is hard

A solver can carry out the simulated run and watch for a hit, since it has chosen the messages and needs
no secret key. So the run is a test on the syndromes. If these were uniform strings, they would hide the
messages, and a hit would be a lucky guess. By the square-root bound, applied to each key and then to
each ciphertext, real syndromes give few more hits than that. This is `hits_are_rare`.
-/
noncomputable section
namespace ShannonKEM.Scheme
open Classical Sum Basic Transform ShannonKEM.Search Basic.Search
open Function (Injective)
attribute [local irreducible] avg
set_option exponentiation.threshold 1000

/-! ## The bound -/

/-- Trying a message takes a whole chain, so a hash query counts as about `1 / R.chainLength` of a
try. -/
abbrev triesPerQuery (R : Parameters) : ℚ := 16385 / 16384 * (R.chainLength : ℚ)⁻¹

/-- A bound on the probability that `queries` hash queries find a message about which she knows
nothing. -/
def blindGuess (R : Parameters) (queries : ℚ) : ℚ := queries * triesPerQuery R / 2 ^ R.lm

/-- The cost of one trial of the solver: the attacker's cost `T`, the overhead `G`, and the work of
preparing `S` ciphertexts and `U` keys. The theorem allows `2 ^ C.s` steps for a ciphertext and `2 ^ C.u`
for a key. Of the former, 2^13 for each link of the chain are set aside for the game with corruptions. -/
def costOfTrial (R : Parameters) (C : Constants) (G U S T : ℕ) : ℕ :=
  T + G + 4 + S * (2 ^ C.s - R.chainLength * 2 ^ 13) + U * 2 ^ C.u

/-- The three sources of hits, if a trial has the given `cost`, a message is guessed with probability
`guess`, and on average `sharing` challenges have the same salt. The weights `p` take the place of the
square roots. -/
def hitSources (p : Weights) (Φa Φb W W' U S : ℕ) (cost guess sharing : ℚ) : ℚ :=
  -- decoding a syndrome of one of the keys
  cost * (U * p.lossForKey Φa / W) +
  -- decoding a syndrome of one of the ciphertexts
  cost * (S * (p.lossForCiphertext Φb + p.lossForGuess Φb * guess) / W') +
  -- guessing a message
  guess * (p.factorForGuess * (U * sharing + S * p.excessForGuess))

/-- The bound on hits, for an attacker of cost `T` who pays `h` for a hash query. -/
def boundOnHits (R : Parameters) (C : Constants) (p : Weights) (G Φa Φb W W' U S T h : ℕ) : ℚ :=
  hitSources p Φa Φb W W' U S (costOfTrial R C G U S T) (blindGuess R (T / h)) (1 + S ^ 3 / 2 ^ 256)

variable {R : Parameters} {C : Constants} {n r G Φa Φb W W' U S T h d : ℕ} (p : Weights)

/-- The five coefficients of `hitSources` are not negative. -/
theorem hitSources_coefficients_nonneg (Φa Φb : ℕ) :
    0 ≤ p.lossForKey Φa ∧ 0 ≤ p.lossForCiphertext Φb ∧ 0 ≤ p.lossForGuess Φb ∧
      0 ≤ p.factorForGuess ∧ 0 ≤ p.excessForGuess := by
  obtain ⟨k, ν, κ, ⟨-, -, k_pos, ν_pos, κ_pos⟩, key, ciphertext, cross, guess, spare⟩ := p.exists_ratios Φa Φb
  exact ⟨le_trans (by positivity) key, le_trans (by positivity) ciphertext,
    le_trans (by positivity) cross, le_trans (by positivity) guess, by linarith only [spare, κ_pos]⟩

theorem hitSources_mono {cost cost' guess guess' sharing sharing' : ℚ} (cost_nonneg : 0 ≤ cost')
    (guess_nonneg : 0 ≤ guess) (sharing_nonneg : 0 ≤ sharing) (costs : cost ≤ cost')
    (guesses : guess ≤ guess') (sharings : sharing ≤ sharing') :
    hitSources p Φa Φb W W' U S cost guess sharing ≤ hitSources p Φa Φb W W' U S cost' guess' sharing' := by
  obtain ⟨_, _, _, _, _⟩ := hitSources_coefficients_nonneg p Φa Φb
  have := guess_nonneg.trans guesses
  unfold hitSources
  gcongr

theorem blindGuess_nonneg {queries : ℚ} (nonneg : 0 ≤ queries) : 0 ≤ blindGuess R queries := by
  unfold blindGuess
  positivity

theorem boundOnHits_nonneg : 0 ≤ boundOnHits R C p G Φa Φb W W' U S T h := by
  obtain ⟨_, _, _, _, _⟩ := hitSources_coefficients_nonneg p Φa Φb
  unfold boundOnHits hitSources blindGuess
  positivity

/-! ## The hypotheses -/

/-- The syndromes of a public key: ℓ_A of them, under a square matrix. -/
abbrev keySyndromes (R : Parameters) : Dimensions := ⟨R.k1, 0, R.k2, R.ta, R.la⟩

/-- The syndromes of a ciphertext: ℓ_B of them, under a matrix with ℓ_A more rows. -/
abbrev ciphertextSyndromes (R : Parameters) : Dimensions := ⟨R.k2, R.la, R.k1, R.tb, R.lb⟩

/-- The conditions on the numbers that the simulation needs. -/
structure SimulationFits (R : Parameters) (C : Constants) : Prop where
  /-- The matrix is not empty. -/
  matrix : 0 < R.k1 ∧ 0 < R.k2
  /-- The message has between 8 and 40 bytes. -/
  message : 64 ≤ R.lm ∧ R.lm ≤ 320
  /-- The allowance for a key pays for programming its matrix and slot strings, at 2306 steps a block. -/
  perKey : (R.k1 + R.slots) * ((R.k2 + R.la + 1087) / 1088) * 2306 ≤ 2 ^ C.u
  /-- The allowance for a ciphertext pays for its masks, its chain and its syndromes. -/
  perCiphertext : (R.maskBlocks + R.chainLength) * 2306 + 1162 + R.lb * (R.k2 + R.la) * (R.tb + 1) ≤
    2 ^ C.s - R.chainLength * 2 ^ 13
  /-- The chain has no shortcut, unless one of its links is guessed. -/
  chain : (1 : ℚ) / R.chainLength + R.chainLength / 2 ^ 207 ≤ triesPerQuery R
  /-- A crude bound that serves for the small terms. -/
  tries : triesPerQuery R ≤ 2

theorem simulationFits_of_costsFit (costs : CostsFit R C G Φa Φb) : SimulationFits R C :=
  { costs with tries := costs.tries.trans one_le_two }

/-- The collisions and lucky guesses of the inner game add up to very little. -/
theorem coincidences_le (fit : SimulationFits R C) (hashCost : 2 ^ 14 ≤ h) :
    2 * U * (T / h + U) / 2 ^ 320 + triesPerQuery R * (T / h) * (U / 2 ^ 312) + (S + T * U) / 2 ^ 448 +
      2 * (U ^ 2 / 2 ^ 320 + S ^ 2 / 2 ^ 320) ≤
    costOfTrial R C G U S T * (U / 2 ^ 317) + 5 * S ^ 2 / 2 ^ 321 := by
  have keys_nonneg : (0 : ℚ) ≤ U := U.cast_nonneg
  have steps : (T : ℚ) ≤ costOfTrial R C G U S T := Nat.cast_le.2 (by unfold costOfTrial; omega)
  have keys : (U : ℚ) ≤ costOfTrial R C G U S T :=
    Nat.cast_le.2 (le_add_left (Nat.le_mul_of_pos_right U (Nat.two_pow_pos C.u)))
  have queries : (T / h : ℚ) ≤ T / 2 ^ 14 :=
    div_le_div_of_nonneg_left T.cast_nonneg (by positivity) (mod_cast hashCost)
  have tries := mul_le_mul fit.tries queries (by positivity) zero_le_two
  have ciphertexts : (S : ℚ) ≤ S * S := mod_cast Nat.le_mul_self S
  linarith only [mul_le_mul_of_nonneg_left steps keys_nonneg, mul_le_mul_of_nonneg_left keys keys_nonneg,
    mul_le_mul_of_nonneg_left queries keys_nonneg, mul_le_mul_of_nonneg_left tries keys_nonneg,
    ciphertexts, sq_nonneg (U : ℚ), sq_nonneg (S : ℚ)]

variable [Coding]

/-- What the reduction from decoding rests on. -/
structure ReductionSetting (R : Parameters) (C : Constants) (n r G Φa Φb W W' : ℕ) : Prop where
  /-- The vectors of a key and those of a sender are nearly uniform. -/
  vectors : VectorsNearlyUniform R (101 / 100) (1 + 1 / 2 ^ 100)
  /-- The square-root bound for the syndromes of a key, with the loss `Φa` and the overhead `G`. -/
  keys : RootBound (keySyndromes R) n r Φa G (2 ^ C.lgWmax)
  /-- The same for those of a ciphertext, with the loss `Φb`. -/
  ciphertexts : RootBound (ciphertextSyndromes R) n r Φb G (2 ^ C.lgWmax)
  /-- The numbers of all blocks fit into a hash input. -/
  sizes : SizesFit R
  /-- The losses and overheads are within the constants `C`. -/
  costs : CostsFit R C G Φa Φb
  /-- The assumed cost for a key is in the range of the square-root bound, ... -/
  keyCost : 0 < W ∧ W ≤ 2 ^ C.lgWmax
  /-- ... and so is that for a ciphertext. -/
  ciphertextCost : 0 < W' ∧ W' ≤ 2 ^ C.lgWmax
  /-- Decoding is hard at the cost `W` for the weight of a key's vectors, and at `W'` for a sender's. -/
  hard : R.Assumption n r W W'

theorem ReductionSetting.blockNumbersFit (setting : ReductionSetting R C n r G Φa Φb W W') :
    Transform.CountersFit R.encryption.withLongTag :=
  setting.sizes.counters

theorem ReductionSetting.keyBlocksFit (setting : ReductionSetting R C n r G Φa Φb W W') :
    R.keyBlocks + 1 < 2 ^ 56 := setting.sizes.keyBlocks

/-! ## The proof -/

/-- A trial programs the hash function, computes the ciphertexts, runs the attacker and pays the
overhead. -/
theorem steps_le_costOfTrial (fit : SimulationFits R C) :
    T + 1 + (U * R.encryption.matrixBlocks + S * R.encryption.maskBlocks) * 2306 +
      S * (R.chainLength * 2306 + 1162) + S * (R.lb * (R.k2 + R.la)) * (R.tb + 1) + 3 + G ≤
    costOfTrial R C G U S T := by
  have keys : U * (R.encryption.matrixBlocks * 2306) ≤ U * 2 ^ C.u := Nat.mul_le_mul_left U fit.perKey
  have ciphertexts := Nat.mul_le_mul_left S fit.perCiphertext
  rw [costOfTrial, show R.encryption.maskBlocks = R.maskBlocks from rfl]
  linarith only [keys, ciphertexts]

variable {K : Type} (setting : ReductionSetting R C n r G Φa Φb W W') (dest : Fin S → Fin U)
  (who : K → Fin U)
  (E : InnerAttacker R.lm K R.encryption.withLongTag.Ciphertext (R.encryption.withLongTag.InnerInput U S))
  (hashCost : 2 ^ 14 ≤ h) (charged : K → R.encryption.withLongTag.Charged h d) (cost : E.cost h d ≤ T)
include setting hashCost charged cost

/-- The bound holds for all seeds, pre-keys and tags that can be programmed. -/
theorem hitProbGivenTags_le (seed preKeys tags)
    (distinct : Injective (programmedInput R.encryption.withLongTag seed tags)) :
    hitProbGivenTags R.encryption.withLongTag dest who E seed preKeys tags ≤
      boundOnHits R C p G Φa Φb W W' U S T h := by
  have fit := simulationFits_of_costsFit setting.costs
  obtain ⟨keyVectors, senderVectors, keysDrawn, sendersDrawn, keyBias, senderBias⟩ := setting.vectors
  let bound := hitSources p Φa Φb W W' U S (costOfTrial R C G U S T) (blindGuess R (T / h))
  -- Fix the salts, and in `τ` the last bits of the tags and the bytes that fill up the ciphertexts. One
  -- query serves several challenges only if they have the same salt.
  unfold hitProbGivenTags honestHitProb
  refine (Scheme.avg_split_coins R _).trans_le <|
    (avg_le (g := fun salts : Fin S → Fin 256 → Bit => bound (1 + S * ind (¬ Injective salts)))
      fun salts => avg_le_const fun τ => ?givenSalts).trans ?overSalts
  case overSalts =>
    have linear : (avg fun salts : Fin S → Fin 256 → Bit => bound (1 + S * ind (¬ Injective salts))) =
        bound (1 + S * Pr fun salts : Fin S → Fin 256 → Bit => ¬ Injective salts) := by
      simp only [bound, hitSources, Pr, avg_add, avg_mul, avg_const]
    refine linear.trans_le (hitSources_mono p (Nat.cast_nonneg _) (blindGuess_nonneg (by positivity))
      (add_nonneg zero_le_one (mul_nonneg S.cast_nonneg (pr_mem_unit _).1)) le_rfl le_rfl ?_)
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (Pr_collision_le (S := S) (φ := fun x : Fin 256 → Bit => x) fun _ => rfl) S.cast_nonneg).trans_eq ?_)
    rw [cast_card_bits]
    ring
  -- The simulated run is now a test on the syndromes (`hitTestOf`), and we count the queries that carry
  -- the salt of each challenge. The two square-root bounds apply to both.
  have saltCounts := Scheme.saltCountOf R dest who E fit.message.2 hashCost charged cost
    setting.blockNumbersFit fit.chain seed preKeys tags distinct salts τ
  obtain ⟨k, ν, κ, positive, key, ciphertext, cross, guess, spare⟩ := p.exists_ratios Φa Φb
  have roots := hit_le_of_rootBounds (k := k) (ν := ν) (κ := κ)
    (hitTestOf R dest who E fit.message.2 hashCost charged cost seed preKeys tags distinct salts τ)
    (by positivity) saltCounts dest
    (fun θ s μ => R.encode (fun j i => θ.1 (dest s) (j, i)) (θ.2 s) μ) keyBias senderBias
    setting.keys setting.ciphertexts setting.hard.1 setting.hard.2
    ⟨⟨setting.keyCost.1, setting.keyCost.2, setting.ciphertextCost.1, setting.ciphertextCost.2,
      fit.matrix⟩, positive⟩
  refine le_of_eq_of_le ?sameExperiment (roots.trans ?arithmetic)
  case sameExperiment =>
    -- Reorder the random choices, and draw each matrix apart from the rest of its blocks.
    refine Eq.trans (avg_congr fun sk : Fin U → R.encryption.Sk => ?_) (avg_comm _)
    rw [avg_comm, avg_congr fun M => avg_comm (β := Fin S → Fin R.encryption.coinBlocks → Block) _,
      avg_comm (β := Fin S → Fin R.encryption.coinBlocks → Block)]
    refine avg_congr fun coins => ?_
    rw [avg_congr fun M => avg_comm (β := Fin S → Fin R.lm → Bit) _,
      avg_comm (β := Fin S → Fin R.lm → Bit)]
    refine avg_congr fun messages => ((unif_programMatrix R).pi _).symm.trans ?_
    rw [avg_zip]
    refine avg_congr fun M => ?_
    rw [avg_prod]
    refine avg_congr fun rest => avg_congr fun masks => congr (congrArg _ (funext fun u => ?_))
      (funext fun s => congrArg (Sum.elim (τ s ∘ inl)) ?_)
    · exact (publicKey_eq_pub keysDrawn sendersDrawn _ _).trans (by rw [A_programMatrix]; rfl)
    · exact (encrypt_eq_enc keysDrawn sendersDrawn _ _ _ (τ s ∘ inr) (coins s) _).trans
        (by rw [A_programMatrix]; erw [encode_programMatrix]; rfl)
  case arithmetic =>
    -- She makes at most `T / h` hash queries, and a trial costs at most `costOfTrial`.
    have sharing_nonneg : (0 : ℚ) ≤ 1 + S * ind (¬ ∀ s s', salts s = salts s' → s = s') :=
      add_nonneg zero_le_one (mul_nonneg S.cast_nonneg (ind_nonneg _))
    have guess_nonneg := blindGuess_nonneg (R := R) (T / h).cast_nonneg
    refine le_trans ?_ (hitSources_mono p (Nat.cast_nonneg _) guess_nonneg sharing_nonneg
      (Nat.cast_le.2 (steps_le_costOfTrial fit)) (by unfold blindGuess; gcongr; exact Nat.cast_div_le)
      le_rfl)
    -- The weights bound the factors that stand for the square roots.
    clear roots saltCounts
    obtain ⟨-, -, k_pos, ν_pos, κ_pos⟩ := positive
    obtain ⟨_, _, _, _, _⟩ := hitSources_coefficients_nonneg p Φa Φb
    unfold hitSources
    grw [← key, ← ciphertext, ← cross, ← guess, ← spare]
    rw [blindGuess, Nat.cast_add _ G, show R.shape.lm = R.lm from rfl]
    apply le_of_eq
    ring

/-- **Hits are rare if decoding is hard.** The last two terms are for collisions of seeds and of tags. -/
theorem hits_are_rare :
    R.encryption.withLongTag.hitProb dest who E ≤
      boundOnHits R C p G Φa Φb W W' U S T h + (U ^ 2 / 2 ^ 320 + S ^ 2 / 2 ^ 320) :=
  hitProb_le_of_givenTags dest who E setting.blockNumbersFit
    (simulationFits_of_costsFit setting.costs).message.1 (boundOnHits_nonneg p)
    (hitProbGivenTags_le p setting dest who E hashCost charged cost)

end ShannonKEM.Scheme
