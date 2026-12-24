import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.BadEvents
/-!
# An advantage needs a hit

Encrypting a salt and message, here called a *point*, hashes it to a pre-key, a tag and the sender's
coins. In the *simulated run* these three are drawn independently of the hash function for each
challenge, and decapsulation queries are answered from the table of hash queries. So the simulated run
does not depend on whether the pre-keys are real.

The attacker scores a *hit* if she hashes the point of a challenge with the value of its chain. Unless
she does, or meets one of three mishaps, the real game has the same output as the simulated run. This
gives `advantage_le_hits_add_failures`. The last section prepares the bound on hits, by programming the
matrices and the masks into the hash function.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
open Function (Injective extend)
set_option exponentiation.threshold 1000
variable {K : Type} {U S h d T lm : ℕ}

/-! ## Probabilities and collisions -/

theorem pr_either_le {α : Type} (A B : α → Prop) : (Pr fun a => A a ∨ B a) ≤ Pr A + Pr B :=
  (avg_le fun _ => ind_or id).trans_eq (avg_add ..)

theorem pr_mem_unit {α : Type} [Finite α] [Nonempty α] (A : α → Prop) : 0 ≤ Pr A ∧ Pr A ≤ 1 :=
  avg_01 fun _ => ind_01 _

/-- Two probabilities differ by at most 1, so a condition can be traded for its indicator. -/
theorem near_add_ind_not {a b c : ℚ} (condition : Prop) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c) (close : condition → Near a b c) : Near a b (c + ind (¬ condition)) := by
  by_cases holds : condition
  · exact (close holds).le (le_add_of_nonneg_right (ind_nonneg _))
  · rw [ind_pos holds]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- The birthday bound for `S` uniform strings of at least 320 bits. -/
theorem pr_long_strings_collide {α β : Type} [Fintype α] [Fintype β] [Nonempty α] {φ : α → β}
    (uniform : Unif φ) (large : (2 : ℚ) ^ 320 ≤ Nat.card β) :
    (Pr fun x : Fin S → α => ¬ Injective fun s => φ (x s)) ≤ S ^ 2 / 2 ^ 320 := by
  refine (Pr_collision_le uniform).trans ?_
  rw [inv_mul_eq_div, sq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) large

theorem pr_seeds_collide : (Pr fun seed : Fin U → Bytes40 => ¬ Injective seed) ≤ U ^ 2 / 2 ^ 320 :=
  pr_long_strings_collide (φ := fun x : Bytes40 => x) (fun _ => rfl) (cast_card_bits 320).ge

theorem pr_points_collide (long : 64 ≤ lm) :
    (Pr fun points : Fin S → SaltAndMessage lm → Bit => ¬ Injective points) ≤ S ^ 2 / 2 ^ 320 :=
  pr_long_strings_collide (φ := fun x : SaltAndMessage lm → Bit => x) (fun _ => rfl)
    ((cast_card_bits 320).ge.trans (cast_card_le (zeroPad (lm := lm)) fun _ _ => zeroPad_inj long))

/-- The first 80 bytes of a tag, from which the masks are hashed. -/
def maskSeedOf (τ : Fin 768 → Bit) : Bytes40 × Bytes40 :=
  (fun i => τ ⟨i, by omega⟩, fun i => τ ⟨320 + i, by omega⟩)

theorem pr_maskSeeds_collide :
    (Pr fun tags : Fin S → Fin 768 → Bit => ¬ Injective fun s => maskSeedOf (tags s)) ≤
      S ^ 2 / 2 ^ 320 :=
  pr_long_strings_collide (unif_twoPieces (a := 320) (b := 320) (n := 768) (by decide))
    (by rw [cast_card_prod, cast_card_bits]; norm_num)

/-- Uniform blocks split into a uniform pre-key, tag and coins. This is still so if the pre-key is
replaced by a fresh string. -/
theorem avg_split_coin_blocks {n : ℕ} (real : Prop)
    (f : (Fin S → Bytes40) → (Fin S → Fin 768 → Bit) → (Fin S → Fin n → Block) → ℚ) :
    (avg fun fresh : Fin S → Bytes40 => avg fun z : Fin S × Fin (n + 1) → Block =>
      f (fun s => if real then first40 (z (s, 0)) else fresh s) (fun s => tag (z (s, 0)))
        fun s j => z (s, j.succ)) =
      avg fun preKeys => avg fun tags => avg fun coins => f preKeys tags coins := by
  have uniform : Unif fun z : Fin (n + 1) → Block =>
      ((first40 (z 0), tag (z 0)), fun j : Fin n => z j.succ) := fun g => by
    rw [avg_cons, avg_comm, avg_prod]
    exact unif_twoPieces (a := 320) (b := 768) (n := 1088) (by decide) fun p => avg fun rest => g (p, rest)
  have splits (g : (Fin S → Bytes40) → (Fin S → Fin 768 → Bit) → (Fin S → Fin n → Block) → ℚ) :
      (avg fun z : Fin S × Fin (n + 1) → Block =>
        g (fun s => first40 (z (s, 0))) (fun s => tag (z (s, 0))) fun s j => z (s, j.succ)) =
      avg fun preKeys => avg fun tags => avg fun coins => g preKeys tags coins := by
    refine (avg_inv (fun (z : Fin S × Fin (n + 1) → Block) s j => z (s, j)) (fun z p => z p.1 p.2)
      (fun _ => rfl) (fun _ => rfl)
      fun z => g (fun s => first40 (z s 0)) (fun s => tag (z s 0)) fun s j => z s j.succ).trans ?_
    refine (uniform.pi fun y : Fin S → _ =>
      g (fun s => (y s).1.1) (fun s => (y s).1.2) fun s => (y s).2).trans ?_
    rw [avg_zip, avg_zip]
  by_cases isReal : real
  · simp only [ite_eq_left isReal, splits, avg_const]
  · simp only [ite_eq_right isReal]
    exact avg_congr fun fresh => (splits fun _ => f fresh).trans (avg_const _)

/-! ## The game, the simulated run and the hit

Challenge `s` encrypts `points s` for the key `dest s`, and oracle `k` decapsulates under the key
`who k`. -/

variable (P : Encryption lm) (dest : Fin S → Fin U) (who : K → Fin U)
  (E : InnerAttacker lm K P.Ciphertext (P.InnerInput U S))
  (seed : Fin U → Bytes40) (sk : Fin U → P.Sk) (points : Fin S → SaltAndMessage lm → Bit)
  (preKeys : Fin S → Bytes40) (tags : Fin S → Fin 768 → Bit)
  (coins : Fin S → Fin P.coinBlocks → Block)

/-- The probability that she accepts, for given keys and points. -/
def acceptGivenPoints (real : Prop) : ℚ :=
  avg fun fresh => Pr fun H => P.InnerAccepts H dest who E real seed sk points fresh

/-- The probability that she accepts, if the seeds and the secret keys are uniform. -/
def Encryption.acceptUniformKeys (real : Prop) : ℚ :=
  avg fun seed => avg fun sk => avg fun points => acceptGivenPoints P dest who E seed sk points real

/-- Her advantage in that game. -/
def Encryption.advantageUniformKeys : ℚ :=
  |P.acceptUniformKeys dest who E True - P.acceptUniformKeys dest who E False|

/-- The query `q` asks for the pre-key, the tag or the coins of a challenge. The simulated run looks at
each query after `addChainSum` has added the true value of its chain to the field for that value. So this
field of `q` is zero exactly if she has supplied the right value. -/
def IsChallengeQuery (q : HashInput lm → Bit) : Prop := ∃ s, EndsChain (seed (dest s), points s) q

/-- **A hit**: she makes such a query in the simulated run. -/
def ScoresHit (H : Hash lm) : Prop :=
  observesOnChallenges P dest who E seed preKeys tags sk coins points H
    (hashes := IsChallengeQuery dest seed points) (stop := NoEvent) (submits := NoEvent) (outputs := NoEvent)

/-- She accepts in the simulated run. -/
def AcceptsSimulated (H : Hash lm) : Prop :=
  observesOnChallenges P dest who E seed preKeys tags sk coins points H
    (hashes := NoEvent) (stop := NoEvent) (submits := NoEvent) (outputs := (· = 1))

/-- The three ways in which the table may answer a decapsulation query wrongly. -/
def Mishap (H : Hash lm) : Prop :=
  -- She hashes a point whose ciphertext fails to decrypt, or whose tag is not unique.
  observesOnChallenges P dest who E seed preKeys tags sk coins points H
    (hashes := IsBadQuery P seed sk H) (stop := NoEvent) (submits := NoEvent) (outputs := NoEvent) ∨
  -- She submits a tag before she has hashed its point.
  (∃ g, observesOnChallenges P dest who E seed preKeys tags sk coins points H
    (hashes := NoEvent) (stop := (· = coinInput seed g 0))
    (submits := (· ∘ inl = headerOf g.2 (H (coinInput seed g 0)))) (outputs := NoEvent)) ∨
  -- Some message has the salt and the tag of a challenge.
  ∃ p : Fin S × (Fin lm → Bit),
    tag (H (coinInput seed (dest p.1, Sum.elim (points p.1 ∘ inl) p.2) 0)) = tags p.1

/-- An event of the simulated run depends on the pre-keys, tags and coins, and on the hash function. -/
abbrev SimulatedEvent (S : ℕ) : Type :=
  (Fin S → Bytes40) → (Fin S → Fin 768 → Bit) → (Fin S → Fin P.coinBlocks → Block) → Hash lm → Prop

/-- The probability of such an event. -/
def simulatedProb (event : SimulatedEvent P S) : ℚ :=
  avg fun preKeys => avg fun tags => avg fun coins => Pr (event preKeys tags coins)

/-- **The probability of a hit**, for uniform keys and points. -/
def Encryption.hitProb : ℚ :=
  avg fun seed => avg fun sk => avg fun points => simulatedProb P (ScoresHit P dest who E seed sk points)

theorem simulatedProb_mem_unit (event : SimulatedEvent P S) :
    0 ≤ simulatedProb P event ∧ simulatedProb P event ≤ 1 :=
  avg_01 fun _ => avg_01 fun _ => avg_01 fun _ => pr_mem_unit _

theorem acceptGivenPoints_mem_unit (real : Prop) :
    0 ≤ acceptGivenPoints P dest who E seed sk points real ∧
      acceptGivenPoints P dest who E seed sk points real ≤ 1 :=
  avg_01 fun _ => pr_mem_unit _

/-! ## The game has the output of the simulated run -/

/-- The game after a relabelling of the hash function. The scheme now hashes a point without its chain,
and it is the attacker's queries that are shifted by the value of the chain. -/
def AcceptsRelabelled (H : Hash lm) : Prop :=
  let ct := fun s => P.encryptWith H (seed (dest s)) (publicKeysOf P seed sk H (dest s))
    (P.directCoins H (seed (dest s)) (points s)) (points s)
  E.run (unchained P.chainLength H)
    (fun k c => if ∃ s, dest s = who k ∧ ct s = c then fun _ => 0
      else P.directDecrypt H (seed (who k)) (sk (who k)) c)
    (Sum.elim (fun (u, i) => Sum.elim (seed u) (publicKeysOf P seed sk H u) i)
      fun (s, i) => Sum.elim (ct s) (preKeys s) i) (fun _ => []) = 1

/-- The relabelled hash function is still uniform, so she accepts with the same probability. -/
theorem pr_game_eq_relabelled (real : Prop) (fresh : Fin S → Bytes40) :
    (Pr fun H => P.InnerAccepts H dest who E real seed sk points fresh) =
      Pr fun H => AcceptsRelabelled P dest who E seed sk points
        (fun s => if real then first40 (P.directCoins H (seed (dest s)) (points s) 0) else fresh s) H := by
  rw [Pr, avg_unchained P.chainLength]
  refine avg_congr fun H => congrArg ind ?_
  rw [Encryption.InnerAccepts, (direct_scheme_unchained P H).1, (direct_scheme_unchained P H).2.2.1, (real_scheme_unchained P H).1, (real_scheme_unchained P H).2]
  rfl

/-- The hash input for block `p.2` of the randomness of challenge `p.1`. -/
def challengeInput (p : Fin S × Fin (P.coinBlocks + 1)) : HashInput lm → Bit :=
  coinInput seed (dest p.1, points p.1) p.2

/-- The game in which the challenges hash to the blocks `z` has the same output as the simulated run
with the tags and coins of `z`. -/
def SameOutput (z : Fin S × Fin (P.coinBlocks + 1) → Block) (H : Hash lm) : Prop :=
  AcceptsRelabelled P dest who E seed sk points preKeys (extend (challengeInput P dest seed points) z H) ↔
    AcceptsSimulated P dest who E seed sk points preKeys (fun s => tag (z (s, 0)))
      (fun s j => z (s, j.succ)) H

section
variable {P} (sizes : CountersFit P) (z : Fin S × Fin (P.coinBlocks + 1) → Block) (H : Hash lm)
include sizes

theorem coinBlock_lt (j : Fin (P.coinBlocks + 1)) : j.1 < 2 ^ 56 := Nat.lt_trans j.2 sizes.streams.2

theorem challengeInput_injective (distinct : Injective points) :
    Injective (challengeInput P dest seed points) := fun p q equal =>
  let ⟨_, block, _, point⟩ := streamInput_inj (by decide) (coinBlock_lt sizes p.2) (coinBlock_lt sizes q.2) equal
  Prod.ext (distinct point) (Fin.ext block)

/-- Fixing the randomness of the challenges changes only the hash function for a sender's randomness. -/
theorem changes_only_coins (q) (changed : extend (challengeInput P dest seed points) z H q ≠ H q) :
    ∃ j < 2 ^ 56, ∃ a v, q = Sum.elim (streamLabel 5 j a) v := by
  by_contra other
  exact changed (extend_off (fun p equal => other ⟨_, coinBlock_lt sizes p.2, _, _, equal.symm⟩) _ _)

theorem coins_of_challenge (distinct : Injective points) (s : Fin S) :
    P.directCoins (extend (challengeInput P dest seed points) z H) (seed (dest s)) (points s) =
      fun j => z (s, j) :=
  funext fun j => extend_on (challengeInput_injective dest seed points sizes distinct) H z (s, j)

theorem coins_of_other_point {u x} (other : ¬ ∃ s, seed (dest s) = seed u ∧ points s = x) :
    P.directCoins (extend (challengeInput P dest seed points) z H) (seed u) x = P.directCoins H (seed u) x :=
  funext fun j => extend_off (fun p equal =>
    other ⟨p.1, (streamInput_inj (by decide) (coinBlock_lt sizes p.2) (coinBlock_lt sizes j) equal).2.2⟩) _ _

/-- A hash query that is not a hit has the same answer in both runs. -/
theorem answer_of_not_challengeQuery (q)
    (noHit : ¬ IsChallengeQuery dest seed points (addChainSum P.chainLength H q)) :
    unchained P.chainLength (extend (challengeInput P dest seed points) z H) q = H (addChainSum P.chainLength H q) := by
  rw [unchained, chain_eq_of_coins_changed (changes_only_coins dest seed points sizes z H)]
  exact extend_off (fun p equal => noHit ⟨p.1, equal ▸ endsChain_streamLabel⟩) _ _

/-- Without a hit or a mishap, the game and the simulated run have the same output. -/
theorem sameOutput_of_no_hit (seeds : Injective seed) (distinct : Injective points)
    (noHit : ¬ ScoresHit P dest who E seed sk points preKeys (fun s => tag (z (s, 0)))
      (fun s j => z (s, j.succ)) H)
    (noMishap : ¬ Mishap P dest who E seed sk points preKeys (fun s => tag (z (s, 0)))
      (fun s j => z (s, j.succ)) H) :
    SameOutput P dest who E seed sk points preKeys z H := by
  obtain ⟨matrices, masks, encryption, publicKeys⟩ :=
    scheme_eq_of_coins_changed seed sk sizes (changes_only_coins dest seed points sizes z H)
  have ownCoins := coins_of_challenge dest seed points sizes z H distinct
  have otherCoins (u x) := coins_of_other_point dest seed points sizes z H (u := u) (x := x)
  simp only [Mishap, _root_.not_or] at noMishap
  obtain ⟨noFailure, noGuessedTag, noSharedTag⟩ := noMishap
  simp only [SameOutput, AcceptsRelabelled, Encryption.directDecrypt, matrices, masks, encryption, publicKeys,
    ownCoins]
  refine run_iff_run_from_table (answer_of_not_challengeQuery dest seed points sizes z H) (fun _ => clearSum_streamLabel)
    (fun _ _ => rfl)
    (fun k x q usual label sameTag => byContradiction fun other =>
      usual ⟨(who k, x), .inr (tagOfOtherInput_of_query seed label sameTag other), rfl⟩)
    (fun k x notHit usual => ?valid) (fun k c notFormed => ?invalid) E _ _ _ (EntriesSatisfy.of_empty_table _ _) noHit noFailure
    fun k x => .inr fun guess => noGuessedTag ⟨(who k, x), guess⟩
  case valid =>
    -- The ciphertext of a point `x` that she has hashed is no challenge, and decrypts to `x`.
    have unchanged := otherCoins (who k) x fun ⟨s, key, point⟩ =>
      notHit ⟨s, ⟨key.symm, point.symm⟩, endsChain_streamLabel.2⟩
    have decrypts := decrypt_eq_of_unique_tag P seed sk (H := H) (H' := extend (challengeInput P dest seed points) z H)
      (u := who k) (w := x) (z := P.directCoins H (seed (who k)) x) rfl (by rw [unchanged]) <| by
      refine fun trouble => usual ⟨(who k, x), trouble.imp_right fun ⟨ν, different, sameTag⟩ => ?_, rfl⟩
      -- A second message `ν` with the same tag is no challenge either.
      refine tagOfOtherInput_of_message seed ⟨ν, different, sameTag.trans (congrArg tag
        (congrFun (otherCoins (who k) (Sum.elim (x ∘ inl) ν) fun ⟨s, key, point⟩ => ?_) 0))⟩
      refine noSharedTag ⟨(s, x ∘ inr), ?_⟩
      have block := congrFun (ownCoins s) 0
      dsimp only [coinInput]
      rw [key, point] at block ⊢
      exact (congrArg (fun v => tag (P.directCoins H (seed (who k)) v 0)) (Sum.elim_comp_inl_inr x)).trans
        (sameTag.trans (congrArg tag block))
    rw [ite_eq_right, decrypts, unchanged]
    · exact ite_eq_left rfl
    rintro ⟨s, key, equal⟩
    obtain ⟨salt, sameTag⟩ := Sum.elim_eq_iff.1 (Sum.elim_eq_iff.1 equal).1
    have input : (dest s, Sum.elim (points s ∘ inl) (x ∘ inr)) = (who k, x) :=
      Prod.ext key ((congrArg (Sum.elim · (x ∘ inr)) salt).trans (Sum.elim_comp_inl_inr x))
    exact noSharedTag ⟨(s, x ∘ inr), (congrArg (fun g => tag (H (coinInput seed g 0))) input).trans sameTag.symm⟩
  case invalid =>
    -- Any other ciphertext passes the re-encryption check only if it is a challenge, which is barred.
    split
    · rfl
    rename_i notChallenge
    refine ite_eq_right fun passes => ?_
    generalize Sum.elim _ (P.decrypt _ _ _ _ _) = x at passes
    by_cases challenge : ∃ s, seed (dest s) = seed (who k) ∧ points s = x
    · obtain ⟨s, key, rfl⟩ := challenge
      rw [← seeds key, ownCoins] at passes
      exact notChallenge ⟨s, seeds key, passes⟩
    · exact notFormed x (otherCoins _ _ challenge ▸ passes)

attribute [local irreducible] avg

/-- If the outputs are the same outside an event of the simulated run, then its probability bounds the
advantage: real or not, she accepts at least when the simulated run does without that event, and at most
when it does or the event occurs. -/
theorem near_of_sameOutput (distinct : Injective points) (event : SimulatedEvent P S)
    (agree : ∀ preKeys z H, ¬ event preKeys (fun s => tag (z (s, 0))) (fun s j => z (s, j.succ)) H →
      SameOutput P dest who E seed sk points preKeys z H) :
    Near (acceptGivenPoints P dest who E seed sk points True)
      (acceptGivenPoints P dest who E seed sk points False) (simulatedProb P event) := by
  let cleanly (preKeys tags coins) := Pr fun H =>
    AcceptsSimulated P dest who E seed sk points preKeys tags coins H ∧ ¬ event preKeys tags coins H
  have between (real) :
      (avg fun preKeys => avg fun tags => avg fun coins => cleanly preKeys tags coins) ≤
        acceptGivenPoints P dest who E seed sk points real ∧
      acceptGivenPoints P dest who E seed sk points real ≤ avg fun preKeys => avg fun tags =>
        avg fun coins => cleanly preKeys tags coins + Pr (event preKeys tags coins) := by
    simp only [acceptGivenPoints, pr_game_eq_relabelled]
    rw [← avg_split_coin_blocks real, ← avg_split_coin_blocks real]
    constructor
    -- Draw the blocks `z` of the challenges before the rest of the hash function.
    all_goals
      refine avg_le fun fresh => ?_
      rw [Pr, avg_extend (challengeInput_injective dest seed points sizes distinct),
        avg_comm (α := Hash lm)]
      refine avg_le fun z => ?_
      simp only [fun H => coins_of_challenge dest seed points sizes z H distinct]
    · exact avg_le fun H => ind_le fun clean => (agree _ z H clean.2).2 clean.1
    · refine le_trans (avg_le fun H => ind_le fun accepts => ?_) (pr_either_le _ _)
      exact (Classical.em _).symm.imp_left fun clean => ⟨(agree _ z H clean).1 accepts, clean⟩
  have real := between True
  have random := between False
  simp only [avg_add] at real random
  unfold simulatedProb
  constructor <;> linarith only [real.1, real.2, random.1, random.2]

end

/-! ## Mishaps are rare -/

/-- A bound on the probability of a mishap, if a message fails with probability at most `δ`. Each
attempt takes a whole chain, so her `T / h` hash queries count only with the factor `θ`. -/
def mishapBound (lm U S T h : ℕ) (θ δ : ℚ) : ℚ :=
  -- hashing a point that fails to decrypt, or whose tag belongs to another input too
  θ * (T / h) * (257 / 256 * δ + U / 2 ^ 312 + 2 ^ lm / 2 ^ 559) +
  -- a message that has the tag of a challenge, or a guessed tag
  (S + T * U) / 2 ^ 448

section
attribute [local irreducible] avg
variable {P} {θ δ : ℚ} (sizes : CountersFit P) (message : 64 ≤ lm ∧ lm ≤ 320)
  (chain : (1 : ℚ) / P.chainLength + P.chainLength / 2 ^ 207 ≤ θ)
  (hashCost : 0 < h) (decapsCost : K → h ≤ d) (cost : E.cost h d ≤ T)
include sizes message chain hashCost decapsCost cost

/-- Mishaps are rare, if the seeds differ and no key fails with probability above `δ`. -/
theorem pr_mishap_le (seeds : Injective seed) (nonneg : 0 ≤ δ)
    (failures : ∀ u A μ, P.failureProb (sk u) A μ ≤ δ) :
    Pr (Mishap P dest who E seed sk points preKeys tags coins) ≤ mishapBound lm U S T h θ δ := by
  have failing := Pr_badQuery_le dest who E seed preKeys tags sk coins points sizes message nonneg chain
    (le_trans (by positivity) chain) hashCost cost seeds failures
  have guessing := Pr_guessedTag_le dest who E seed preKeys tags sk coins points sizes hashCost decapsCost cost
  refine (pr_either_le _ _).trans (add_le_add failing <| (pr_either_le _ _).trans <|
    (add_le_add guessing (union _ (fun _ => id) fun p : Fin S × (Fin lm → Bit) =>
      Pr_tag_eq_le _ (fun _ => tags p.1) fun _ _ => rfl)).trans ?_)
  -- The first part of a tag has 768 bits, and there are at most 2^320 messages.
  have few : (2 : ℚ) ^ lm ≤ 2 ^ 320 := pow_le_pow_right₀ one_le_two message.2
  have scaled := mul_le_mul_of_nonneg_left few (show (0 : ℚ) ≤ S + T * U by positivity)
  simp only [cast_card_prod, cast_card_bits, Nat.card_fin]
  linarith only [scaled]

/-- **The advantage is at most the probability of a hit, plus that of a failure or a coincidence.** -/
theorem advantage_le_hits_add_failures [Fintype P.Sk] [Nonempty P.Sk]
    (failures : P.WorstKeyFailure U δ) :
    P.advantageUniformKeys dest who E ≤
      P.hitProb dest who E + mishapBound lm U S T h θ δ + S ^ 2 / 2 ^ 320 + U ^ 2 / 2 ^ 320 := by
  obtain ⟨worst, worst_nonneg, bounded, mean⟩ := failures
  have θ_nonneg : 0 ≤ θ := le_trans (by positivity) chain
  -- First fix the keys and the points.
  have given (seed sk points) : Near (acceptGivenPoints P dest who E seed sk points True)
      (acceptGivenPoints P dest who E seed sk points False)
      (simulatedProb P (ScoresHit P dest who E seed sk points) + mishapBound lm U S T h θ (worst sk) +
        ind (¬ Injective points) + ind (¬ Injective seed)) := by
    have range := acceptGivenPoints_mem_unit P dest who E seed sk points
    have nonneg := add_nonneg (simulatedProb_mem_unit P (ScoresHit P dest who E seed sk points)).1
      (show 0 ≤ mishapBound lm U S T h θ (worst sk) by
        have := worst_nonneg sk
        unfold mishapBound
        positivity)
    refine near_add_ind_not _ (range _) (range _) (add_nonneg nonneg (ind_nonneg _)) fun seeds =>
      near_add_ind_not _ (range _) (range _) nonneg fun distinct => ?_
    refine (near_of_sameOutput dest who E seed sk points sizes distinct
      (fun preKeys tags coins H => ScoresHit P dest who E seed sk points preKeys tags coins H ∨
        Mishap P dest who E seed sk points preKeys tags coins H)
      fun preKeys z H neither => sameOutput_of_no_hit dest who E seed sk points preKeys sizes z H
        seeds distinct (mt .inl neither) (mt .inr neither)).le ?_
    refine (avg_le fun preKeys => avg_le fun tags => avg_le fun coins =>
      (pr_either_le _ _).trans (add_le_add le_rfl (pr_mishap_le dest who E seed sk points preKeys tags
        coins sizes message chain hashCost decapsCost cost seeds (worst_nonneg sk) (bounded sk)))).trans_eq ?_
    simp only [simulatedProb, avg_add, avg_const]
  -- Then take the mean.
  have total := near_avg fun seed => near_avg fun sk => near_avg (given seed sk)
  simp only [avg_add, avg_const] at total
  have mishaps : (avg fun sk => mishapBound lm U S T h θ (worst sk)) ≤ mishapBound lm U S T h θ δ := by
    simp only [mishapBound, avg_add, avg_mul, avg_const]
    gcongr
  exact (abs_sub_le_iff.2 total).trans
    (add_le_add (add_le_add (add_le_add le_rfl mishaps) (pr_points_collide message.1)) pr_seeds_collide)

end

/-! ## Hits, as the solver sees them

The solver is given a matrix, and has to make a seed expand to it. -/

/-- The hash inputs for the blocks of the `U` matrices and for the masks of the `S` challenges. -/
def programmedInput : Fin U × Fin P.matrixBlocks ⊕ Fin S × Fin P.maskBlocks → HashInput lm → Bit :=
  Sum.elim (fun p => Sum.elim (streamLabel 1 (P.blockNumber p.2) (seed p.1)) fun _ => 0)
    fun p => Sum.elim (streamLabel 2 p.2 fun i => tags p.1 ⟨i, by omega⟩)
      (zeroPad fun i => tags p.1 ⟨320 + i, by omega⟩)

/-- The probability of a hit on one of the `selected` challenges, if the matrices `A` and the masks `g`
are programmed into the hash function, and she is shown any strings `pk` and `ct` as public keys and
ciphertexts. -/
def programmedHitProb (salts : Fin S → Fin 256 → Bit) (messages : Fin S → Fin lm → Bit) (selected : Fin S → Prop)
    (A : Fin U → Fin P.matrixBlocks → Block) (g : Fin S → Fin P.maskBlocks → Block)
    (pk : Fin U → P.Pk → Bit) (ct : Fin S → P.Ct → Bit) : ℚ :=
  Pr fun H => observesOnKeys P who E seed preKeys (fun s => Sum.elim (salts s) (tags s))
    (extend (programmedInput P seed tags) (Sum.elim (fun p => A p.1 p.2) fun p => g p.1 p.2) H) pk ct
    (fun q => ∃ s, selected s ∧ EndsChain (seed (dest s), Sum.elim (salts s) (messages s)) q) NoEvent NoEvent NoEvent

/-- The same for any of the challenges, if the keys and the ciphertexts are honest. -/
def honestHitProb (salts : Fin S → Fin 256 → Bit) (messages : Fin S → Fin lm → Bit) : ℚ :=
  avg fun A => avg fun g => programmedHitProb P dest who E seed preKeys tags salts messages (fun _ => True) A g
    (fun u => P.publicKey (A u) (sk u))
    fun s => P.encrypt (A (dest s)) (P.publicKey (A (dest s)) (sk (dest s))) (g s) (coins s) (messages s)

/-- The probability of a hit, once the seeds, the pre-keys and the tags are fixed. -/
def hitProbGivenTags : ℚ :=
  avg fun sk => avg fun salts => avg fun messages => avg fun coins =>
    honestHitProb P dest who E seed sk preKeys tags coins salts messages

variable {P}

/-- Programming uniform values at distinct inputs changes nothing. -/
theorem pr_scoresHit_eq (distinct : Injective (programmedInput P seed tags)) (salts : Fin S → Fin 256 → Bit)
    (messages : Fin S → Fin lm → Bit) :
    Pr (ScoresHit P dest who E seed sk (fun s => Sum.elim (salts s) (messages s)) preKeys tags coins) =
      honestHitProb P dest who E seed sk preKeys tags coins salts messages := by
  have curried {a b : ℕ} (f : (Fin a × Fin b → Block) → ℚ) :
      avg f = avg fun A : Fin a → Fin b → Block => f fun p => A p.1 p.2 :=
    (avg_inv (fun (A : Fin a → Fin b → Block) p => A p.1 p.2) (fun x i j => x (i, j))
      (fun _ => rfl) (fun _ => rfl) f).symm
  rw [Pr, avg_extend distinct, avg_comm, avg_elim]
  refine (curried _).trans (avg_congr fun A => (curried _).trans (avg_congr fun g => avg_congr fun H => ?_))
  have matrices (u) : P.matrix
      (extend (programmedInput P seed tags) (Sum.elim (fun p => A p.1 p.2) fun p => g p.1 p.2) H) (seed u) = A u :=
    funext fun j => extend_on distinct H _ (inl (u, j))
  have masks (s) : P.masks
      (extend (programmedInput P seed tags) (Sum.elim (fun p => A p.1 p.2) fun p => g p.1 p.2) H) (tags s) = g s :=
    funext fun j => extend_on distinct H _ (inr (s, j))
  unfold ScoresHit IsChallengeQuery observesOnChallenges publicKeysOf
  simp only [matrices, masks, true_and]
  rfl

/-- The inputs are distinct unless two seeds or two tags collide. -/
theorem programmed_inputs_injective (sizes : CountersFit P) (long : 64 ≤ lm) (seeds : Injective seed)
    (maskSeeds : Injective fun s => maskSeedOf (tags s)) : Injective (programmedInput P seed tags) := by
  have matrixBlock := sizes.matrix.1
  have maskBlock (j : Fin P.maskBlocks) := Nat.lt_trans j.2 sizes.streams.1
  rintro (p | p) (q | q) equal
  · obtain ⟨-, block, key, -⟩ := streamInput_inj (by decide) (matrixBlock p.2) (matrixBlock q.2) equal
    rw [Prod.ext (seeds key) (sizes.matrix.2 _ _ block)]
  · exact absurd (streamInput_inj (by decide) (matrixBlock p.2) (maskBlock q.2) equal).1 (by decide)
  · exact absurd (streamInput_inj (by decide) (maskBlock p.2) (matrixBlock q.2) equal).1 (by decide)
  · obtain ⟨-, block, low, high⟩ := streamInput_inj (by decide) (maskBlock p.2) (maskBlock q.2) equal
    have challenge : p.1 = q.1 := maskSeeds (Prod.ext low (zeroPad_inj long high))
    rw [Prod.ext challenge (Fin.ext block)]

attribute [local irreducible] avg

theorem avg_salts_messages (f : (Fin S → SaltAndMessage lm → Bit) → ℚ) :
    avg f = avg fun salts : Fin S → Fin 256 → Bit => avg fun messages : Fin S → Fin lm → Bit =>
      f fun s => Sum.elim (salts s) (messages s) :=
  (avg_inv (fun (p : (Fin S → Fin 256 → Bit) × (Fin S → Fin lm → Bit)) s => Sum.elim (p.1 s) (p.2 s))
    (fun x => (fun s => x s ∘ inl, fun s => x s ∘ inr)) (fun _ => rfl)
    (fun x => funext fun s => Sum.elim_comp_inl_inr (x s)) f).symm.trans (avg_prod _)

/-- It is enough to bound the hits for fixed seeds, pre-keys and tags without collisions. -/
theorem hitProb_le_of_givenTags [Fintype P.Sk] [Nonempty P.Sk] (sizes : CountersFit P) (long : 64 ≤ lm)
    {b : ℚ} (nonneg : 0 ≤ b) (bound : ∀ seed preKeys tags, Injective (programmedInput P seed tags) →
      hitProbGivenTags P dest who E seed preKeys tags ≤ b) :
    P.hitProb dest who E ≤ b + (U ^ 2 / 2 ^ 320 + S ^ 2 / 2 ^ 320) := by
  have given (seed preKeys tags) :
      (avg fun sk => avg fun points => avg fun coins =>
        Pr (ScoresHit P dest who E seed sk points preKeys tags coins)) ≤
      b + (ind (¬ Injective seed) + ind (¬ Injective fun s => maskSeedOf (tags s))) := by
    by_cases distinct : Injective (programmedInput P seed tags)
    · simp only [avg_salts_messages (S := S) (lm := lm),
        pr_scoresHit_eq dest who E seed _ preKeys tags _ distinct]
      exact le_add_of_le_of_nonneg (bound seed preKeys tags distinct)
        (add_nonneg (ind_nonneg _) (ind_nonneg _))
    · refine le_add_of_nonneg_of_le nonneg <| avg_le_const fun _ => avg_le_const fun _ =>
        avg_le_const fun _ => avg_le_const fun _ => ind_or fun _ => not_and_or.1 fun both => ?_
      exact distinct (programmed_inputs_injective seed tags sizes long both.1 both.2)
  have total := avg_le fun seed => avg_le fun preKeys => avg_le (given seed preKeys)
  simp only [avg_add, avg_const] at total
  refine le_of_eq_of_le (avg_congr fun seed => ?_)
    (total.trans (add_le_add le_rfl (add_le_add pr_seeds_collide pr_maskSeeds_collide)))
  -- Draw the pre-keys and the tags first.
  unfold simulatedProb
  rw [avg_congr fun sk => avg_comm _, avg_comm]
  refine avg_congr fun preKeys => ?_
  rw [avg_congr fun sk => avg_comm _, avg_comm]

end ShannonKEM.Transform
