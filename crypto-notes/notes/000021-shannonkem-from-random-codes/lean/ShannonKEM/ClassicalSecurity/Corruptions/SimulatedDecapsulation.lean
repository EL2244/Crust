import ShannonKEM.ClassicalSecurity.Corruptions.GameAsTree
/-!
# Decapsulation needs no secret keys

The simulated run answers a decapsulation query by looking up its tag among the attacker's hash queries.
It differs from the real run only if she hashes a message that fails to decrypt, or submits a tag that
she has not hashed. We draw all keys first, so it does not matter which of them she holds. Each message
then costs her a whole hash chain, and she learns whether it fails only at the end of that chain. So the
two runs rarely differ (`pr_runs_differ_le`).

The last section bounds two collisions, of the seeds of the matrices and of the final hash queries.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Corruptions
open Classical Sum Cca
variable {lm n U S : ℕ} {B : Type} {P : Encryption lm} [P.RelabelPositions] {X : FixedDraws P B n U S}
  {H H' : Hash lm} {k : Fin U → RequestAnswer → Bit} {r : Prop} {fr : Fin S → SharedKey}

/-! ## When the two runs differ

Throughout, `g` is a user together with a salt and a message. The arguments `k`, `r` and `fr` fix the answers
to the attacker's requests, as in `requestAnswers`. -/

/-- One of the given ciphertexts is the encryption of `g`. -/
def FixedDraws.IsChallenge (X : FixedDraws P B n U S) (g : Fin U × (SaltAndMessage lm → Bit)) : Prop :=
  ∃ s, (X.dest s, X.w s) = g

/-- The queries of the simulated run. -/
def FixedDraws.simulatedQueries (X : FixedDraws P B n U S) (H : Hash lm) (k : Fin U → RequestAnswer → Bit) (r : Prop)
    (fr : Fin S → SharedKey) :=
  (X.simulatedRun H (X.requestAnswers H k r fr)).2

/-- She asks for a block of the coins of `g`, which is not a challenge. -/
def FixedDraws.HashesMessage (X : FixedDraws P B n U S) (k : Fin U → RequestAnswer → Bit) (r : Prop)
    (fr : Fin S → SharedKey) (seed : Fin U → Bytes40) (H : Hash lm)
    (g : Fin U × (SaltAndMessage lm → Bit)) : Prop :=
  ¬ X.IsChallenge g ∧
    QueriedBefore (fun q => ∃ j : Fin (P.coinBlocks + 1), coinInput seed g j = addChainSum P.chainLength H q) NoEvent NoEvent
      (X.simulatedQueries H k r fr)

/-- She submits the salt of `g` with the tag `τ` before she has hashed `g`, which is not a challenge. -/
def FixedDraws.GuessesTag (X : FixedDraws P B n U S) (k : Fin U → RequestAnswer → Bit) (r : Prop)
    (fr : Fin S → SharedKey) (seed : Fin U → Bytes40) (H : Hash lm)
    (g : Fin U × (SaltAndMessage lm → Bit)) (τ : Fin 768 → Bit) : Prop :=
  ¬ X.IsChallenge g ∧
    QueriedBefore NoEvent (fun q => addChainSum P.chainLength H q = coinInput seed g 0) (· ∘ inl = Sum.elim (g.2 ∘ inl) τ)
      (X.simulatedQueries H k r fr)

/-- With the coins that `H0` gives it, `g` fails to decrypt, or another hash input has the same tag. -/
def FailsOrCollides (P : Encryption lm) (seed : Fin U → Bytes40) (sk : Fin U → P.Sk) (H H0 : Hash lm)
    (g : Fin U × (SaltAndMessage lm → Bit)) : Prop :=
  FailsToDecrypt P seed sk H g (P.directCoins H0 (seed g.1) g.2) ∨ TagOfOtherInput seed H0 g (tag (P.directCoins H0 (seed g.1) g.2 0))

theorem not_isChallenge_of_mayDecapsulate {u μ} (allowed : MayDecapsulate P X.nu X.dest (X.ciphertext H) (X.nu u)
    (P.encryptWith H (X.matrixSeed H u) (X.publicKey H u) (P.directCoins (unchained P.chainLength H) (X.matrixSeed H u) μ) μ)) :
    ¬ X.IsChallenge (u, μ) := by
  obtain ⟨-, -, -, -, coins, -⟩ := direct_scheme_unchained P H
  rintro ⟨s, ⟨⟩⟩
  exact allowed.2 ⟨s, rfl, by rw [coins]; rfl⟩

/-- The secret keys decrypt every ciphertext that she may submit, but for failures and collisions. -/
theorem trueDecaps_inverts (inj : ∀ u u', X.nu u = X.nu u' → u = u') :
    InvertsExceptAt (X.trueDecaps H) (MayDecapsulate P X.nu X.dest (X.ciphertext H))
      (fun x => streamLabel 5 0 (named X.nu (X.matrixSeed H) x))
      (fun x μ => P.encryptWith H (named X.nu (X.matrixSeed H) x) (named X.nu (X.publicKey H) x)
        (P.directCoins (unchained P.chainLength H) (named X.nu (X.matrixSeed H) x) μ) μ)
      (unchained P.chainLength H)
      fun q => ∃ g, ¬ X.IsChallenge g ∧
        FailsOrCollides P (X.matrixSeed H) (X.secretKey H) H (unchained P.chainLength H) g ∧ coinInput (X.matrixSeed H) g 0 = q where
  label _ := clearSum_streamLabel
  header _ _ := rfl
  unique x μ q allowed good same_label same_header := by
    obtain ⟨u, rfl⟩ := allowed.1
    simp only [named_apply_name inj] at allowed good same_label same_header ⊢
    by_contra other
    exact good ⟨(u, μ), not_isChallenge_of_mayDecapsulate allowed,
      .inr (tagOfOtherInput_of_query _ same_label same_header other), rfl⟩
  accepts x μ allowed good := by
    obtain ⟨u, rfl⟩ := allowed.1
    simp only [named_apply_name inj] at allowed good ⊢
    have decrypts := decrypt_eq_of_unique_tag P (X.matrixSeed H) (X.secretKey H) (H := H) (H' := unchained P.chainLength H) (u := u)
      (y := P.encryptWith H (X.matrixSeed H u) (X.publicKey H u) (P.directCoins (unchained P.chainLength H) (X.matrixSeed H u) μ) μ) rfl rfl
      fun trouble => good ⟨(u, μ), not_isChallenge_of_mayDecapsulate allowed,
        trouble.imp_right (tagOfOtherInput_of_message _), rfl⟩
    obtain ⟨-, -, -, -, coins, -⟩ := direct_scheme_unchained P H
    rw [FixedDraws.trueDecaps, named_apply_name inj, ite_eq_right fun ⟨s, user, same⟩ => allowed.2 ⟨s, congrArg X.nu user, same⟩,
      Encryption.decryptAndCheck, ← coins, decrypts]
    exact ite_eq_left rfl
  rejects x c no_encryption := by
    by_cases in_use : ∃ u, X.nu u = x
    case neg => exact dite_eq_right in_use
    obtain ⟨u, rfl⟩ := in_use
    obtain ⟨-, -, -, -, coins, -⟩ := direct_scheme_unchained P H
    simp only [named_apply_name inj, coins] at no_encryption
    rw [FixedDraws.trueDecaps, named_apply_name inj]
    split_ifs with barred
    · rfl
    · exact ite_eq_right (no_encryption ⟨⟨u, rfl⟩, fun ⟨s, user, same⟩ => barred ⟨s, inj _ _ user, same⟩⟩ _)

/-- The two runs agree unless she finds a failure or guesses a tag. -/
theorem realRun_eq_simulatedRun (inj : ∀ u u', X.nu u = X.nu u' → u = u')
    (no_failure : ¬ ∃ g, X.HashesMessage k r fr (X.matrixSeed H) H g ∧
      FailsOrCollides P (X.matrixSeed H) (X.secretKey H) H (unchained P.chainLength H) g)
    (no_guess : ¬ ∃ g, X.GuessesTag k r fr (X.matrixSeed H) H g (tag (unchained P.chainLength H (coinInput (X.matrixSeed H) g 0)))) :
    X.realRun H (X.requestAnswers H k r fr) = X.simulatedRun H (X.requestAnswers H k r fr) := by
  obtain ⟨-, -, -, -, coins, -⟩ := direct_scheme_unchained P H
  unfold FixedDraws.realRun FixedDraws.simulatedRun decapsFromTable
  rw [← coins]
  refine runTree_eq_run_from_table (trueDecaps_inverts inj) (fun _ => unchained_addChainSum.symm) _ _ (EntriesSatisfy.of_empty_table _ _)
    (fun bad_query => ?_) fun x μ allowed => .inr fun guess => ?_
  · obtain ⟨q, asked, g, fresh, failure, its_input⟩ := (queriedBefore_iff_exists _).1 bad_query
    rw [coins] at asked
    exact no_failure ⟨g, ⟨fresh, (queriedBefore_iff_exists _).2 ⟨q, asked, 0, its_input⟩⟩, failure⟩
  · obtain ⟨u, rfl⟩ := allowed.1
    simp only [named_apply_name inj] at allowed guess
    rw [coins] at guess
    exact no_guess ⟨(u, μ), not_isChallenge_of_mayDecapsulate allowed, guess⟩

/-! ## What the simulated run depends on

The coins have the use 5, and the links of the chains the use 6. -/

/-- The keys do not depend on the coins or the chains. -/
theorem keys_congr_of_other_uses (same : ∀ q, ¬ HasUse 5 q → ¬ HasUse 6 q → H' q = H q) :
    X.matrixSeed H' = X.matrixSeed H ∧ X.secretKey H' = X.secretKey H ∧ X.publicKey H' = X.publicKey H := by
  obtain ⟨matrix, -, -, expansion⟩ := public_parts_congr (P := P) same
  unfold FixedDraws.publicKey FixedDraws.secretKey FixedDraws.matrixSeed
  rw [matrix, expansion]
  exact ⟨rfl, rfl, rfl⟩

/-- Change the coins and the chains, but not the coins of a challenge. Then the attacker has the same
input, and her requests have the same answers. -/
theorem simulatedQueries_unchained (same : ∀ q, ¬ HasUse 5 q → ¬ HasUse 6 q → H' q = H q)
    (challenges : ∀ s, P.directCoins H' (X.matrixSeed H (X.dest s)) (X.w s) = P.directCoins H (X.matrixSeed H (X.dest s)) (X.w s)) :
    X.simulatedQueries (unchained P.chainLength H') k r fr =
      (runTree (addChainSum P.chainLength H') (unchained P.chainLength H')
        (lookUpIf (MayDecapsulate P X.nu X.dest (X.ciphertext (unchained P.chainLength H)))
          (fun x => streamLabel 5 0 (named X.nu (X.matrixSeed H) x))
          fun x μ => P.encryptWith H' (named X.nu (X.matrixSeed H) x) (named X.nu (X.publicKey H) x)
            (P.directCoins H' (named X.nu (X.matrixSeed H) x) μ) μ)
        (X.requestAnswers (unchained P.chainLength H) k r fr) (X.queryTree (unchained P.chainLength H)) fun _ _ => 0).2 := by
  have same' (q) (no_coin : ¬ HasUse 5 q) (no_link : ¬ HasUse 6 q) :
      unchained P.chainLength H' q = unchained P.chainLength H q := by
    rw [unchained_of_not_hasUse no_coin, unchained_of_not_hasUse no_coin, same q no_coin no_link]
  obtain ⟨seed', -, public'⟩ := keys_congr_of_other_uses (X := X) same'
  obtain ⟨seed, -, public_key⟩ :=
    keys_congr_of_other_uses (X := X) (H := H) (H' := unchained P.chainLength H) fun _ no_coin _ => unchained_of_not_hasUse no_coin
  have coins : X.senderCoins (unchained P.chainLength H') = X.senderCoins (unchained P.chainLength H) := funext fun s => by
    rw [FixedDraws.senderCoins, FixedDraws.senderCoins, seed', seed, (real_scheme_unchained P H).1, (real_scheme_unchained P H').1, challenges]
  have ciphertexts : X.ciphertext (unchained P.chainLength H') = X.ciphertext (unchained P.chainLength H) := by
    obtain ⟨-, -, encrypt, -⟩ := public_parts_congr (P := P) same'
    unfold FixedDraws.ciphertext
    rw [seed', public', coins, encrypt]
  have shared_keys : X.sentKey (unchained P.chainLength H') = X.sentKey (unchained P.chainLength H) := by
    unfold FixedDraws.sentKey FixedDraws.finalQuery
    rw [seed', public', coins, ciphertexts]
    refine congrArg keysOfBlocks (funext fun s => same' _ ?_ ?_) <;>
      exact fun use => absurd ((hasUse_hashInput (d := 20) (by decide)).1 use) (by decide)
  unfold FixedDraws.simulatedQueries FixedDraws.simulatedRun FixedDraws.queryTree FixedDraws.requestAnswers decapsFromTable
  obtain ⟨-, -, encrypt, -⟩ := direct_scheme_unchained P H'
  rw [seed', public', ciphertexts, shared_keys, seed, public_key, addChainSum_unchained, (real_scheme_unchained P H').1, encrypt]
  rfl

section
variable (ok : CountersFit P) (distinct : ∀ u u', X.matrixSeed H u = X.matrixSeed H u' → u = u')
  (g : Fin U × (SaltAndMessage lm → Bit)) (fresh : ¬ X.IsChallenge g)
include ok distinct fresh

/-- Let `Z` be some of the inputs that give the coins of `g`, the first among them. Until she hashes one of
these, her run does not depend on their values. -/
theorem queriedBefore_simulated_congr {Z : (HashInput lm → Bit) → Prop}
    (p stop : (HashInput lm → Bit) → Prop) {w} (first : Z (coinInput (X.matrixSeed H) g 0))
    (decisive : ∀ q, Z q → p q ∨ stop q)
    (of_coins : ∀ q, Z q → ∃ j : Fin (P.coinBlocks + 1), coinInput (X.matrixSeed H) g j = q)
    (same : ∀ q, ¬ Z q → H' q = H q) :
    QueriedBefore (fun q => p (addChainSum P.chainLength (unchained P.chainLength H') q))
        (fun q => stop (addChainSum P.chainLength (unchained P.chainLength H') q)) w
        (X.simulatedQueries (unchained P.chainLength H') k r fr) ↔
      QueriedBefore (fun q => p (addChainSum P.chainLength (unchained P.chainLength H) q))
        (fun q => stop (addChainSum P.chainLength (unchained P.chainLength H) q)) w
        (X.simulatedQueries (unchained P.chainLength H) k r fr) := by
  have small (j : Fin (P.coinBlocks + 1)) : j.1 < 2 ^ 56 := j.2.trans ok.2.2
  have other_uses (q) (no_coin : ¬ HasUse 5 q) : H' q = H q := same q fun inside => by
    obtain ⟨j, rfl⟩ := of_coins q inside
    exact no_coin endsChain_streamLabel.2.1
  have chains : addChainSum P.chainLength H' = addChainSum P.chainLength H := addChainSum_congr fun q link =>
    other_uses q fun coin => absurd (hasUse_unique (by decide) link coin) (by decide)
  have other_coins (seed μ) (other : ¬ (X.matrixSeed H g.1 = seed ∧ g.2 = μ)) :
      P.directCoins H' seed μ = P.directCoins H seed μ := funext fun j => same _ fun inside => by
    obtain ⟨i, same_input⟩ := of_coins _ inside
    exact other (streamInput_inj (by decide) (small i) (small j) same_input).2.2
  obtain ⟨-, -, encrypt, -⟩ := public_parts_congr (P := P) (H := H) (H' := H') fun q no_coin _ => other_uses q no_coin
  rw [simulatedQueries_unchained (H := H) (H' := H') (fun q no_coin _ => other_uses q no_coin)
      fun s => other_coins _ _ fun equal => fresh ⟨s, Prod.ext (distinct _ _ equal.1).symm equal.2.symm⟩,
    simulatedQueries_unchained (H := H) (H' := H) (fun _ _ _ => rfl) fun _ => rfl,
    addChainSum_unchained, addChainSum_unchained, chains, encrypt]
  exact queriedBefore_congr (Z := fun q => Z (addChainSum P.chainLength H q)) (Z' := Z) (fun _ => id)
    (fun q outside => by rw [unchained, unchained, chains, same _ outside])
    (fun x μ outside => congrArg (P.encryptWith H _ _ · μ)
      (other_coins _ _ fun equal => outside (equal.1 ▸ equal.2 ▸ first)))
    (fun q => decisive _) _ _ (EntriesSatisfy.of_empty_table _ _)

/-- She rarely ends the chain of `g` without computing its step `j`. -/
theorem fewEarlyHits_simulated {j : ℕ} (step : j < P.chainLength) :
    FewEarlyHits (X.matrixSeed H g.1, g.2) j (fun _ => True) fun t =>
      hashQueriesIn (addChainSum P.chainLength (shiftedHash (X.matrixSeed H g.1, g.2) P.chainLength j t H))
        (X.simulatedQueries (unchained P.chainLength (shiftedHash (X.matrixSeed H g.1, g.2) P.chainLength j t H)) k r fr) :=
  (fewEarlyHits_runTree step ok.3.2
    (fun _ x μ => encryptWith_shiftedHash P (named X.nu (X.matrixSeed H) x) (named X.nu (X.publicKey H) x) μ) _ _ _ (EntriesSatisfy.of_empty_table _ _)).congr
    fun _ _ => congrArg (hashQueriesIn _) <|
      simulatedQueries_unchained (H := H) (fun _ => shiftedHash_of_other_use) fun s => funext fun _ =>
        shiftedHash_of_other_point fun equal => fresh ⟨s, Prod.ext (distinct _ _ equal.1) equal.2⟩

end

/-! ## Drawing the keys first -/

/-- The hash inputs whose values give the seed and the secret key of some user. -/
def FixedDraws.IsKeyInput (X : FixedDraws P B n U S) (q : HashInput lm → Bit) : Prop :=
  ∃ u, ∃ j : Fin (n + 1), Sum.elim (streamLabel 4 j (X.a u)) (zeroPad (X.b u)) = q

/-- A hash function that takes the keys from `H1` and the rest from `H`, which gives the coins of a message
without a chain. -/
abbrev FixedDraws.withKeysFrom (X : FixedDraws P B n U S) (H1 H : Hash lm) : Hash lm :=
  unchained P.chainLength (replaceOn X.IsKeyInput H1 H)

theorem not_hasUse_of_isKeyInput {d q} (other : d < 256 ∧ d ≠ 4) (key : X.IsKeyInput q) : ¬ HasUse d q := by
  obtain ⟨_, _, rfl⟩ := key
  exact fun use => other.2 ((hasUse_hashInput (d := 4) (v := fun _ => 0) ⟨by decide, other.1⟩).1 use).symm

theorem replaceOn_keys_of_other_use (H1 H : Hash lm) (d j a u v) (other : d < 256 ∧ d ≠ 4) :
    replaceOn X.IsKeyInput H1 H (hashInput d j a u v) = H (hashInput d j a u v) :=
  ite_eq_right fun key => not_hasUse_of_isKeyInput other key ((hasUse_hashInput ⟨other.1, other.1⟩).2 rfl)

theorem matrixSeed_replaceOn (H1 H : Hash lm) : X.matrixSeed (replaceOn X.IsKeyInput H1 H) = X.matrixSeed H1 :=
  funext fun u => congrArg first40 (ite_eq_left ⟨u, 0, rfl⟩)

theorem matrixSeed_withKeysFrom (H1 H : Hash lm) : X.matrixSeed (X.withKeysFrom H1 H) = X.matrixSeed H1 :=
  (keys_congr_of_other_uses fun _ no_coin _ => unchained_of_not_hasUse no_coin).1.trans (matrixSeed_replaceOn H1 H)

theorem secretKey_withKeysFrom (H1 H : Hash lm) : X.secretKey (X.withKeysFrom H1 H) = X.secretKey H1 :=
  (keys_congr_of_other_uses (H := replaceOn X.IsKeyInput H1 H) fun _ no_coin _ => unchained_of_not_hasUse no_coin).2.1.trans <|
    funext fun u => congrArg X.φ (funext fun j => ite_eq_left ⟨u, j.succ, rfl⟩)

attribute [local irreducible] avg
set_option exponentiation.threshold 1000

/-- If `H1` and `H` are uniform, so is this hash function. -/
theorem pr_eq_withKeysFrom (X : FixedDraws P B n U S) (E : Hash lm → Prop) :
    Pr E = avg fun H1 => Pr fun H => E (X.withKeysFrom H1 H) := by
  simp only [Pr]
  rw [avg_unchained P.chainLength, avg_replaceOn (fun _ => X.IsKeyInput) fun _ _ => rfl]

/-- Distinct key seeds give independent uniform secret keys. -/
theorem unif_secretKeys [Fintype P.Sk] (short : n + 1 < 2 ^ 56) (uniform : Unif X.φ)
    (distinct : ∀ u u', X.a u = X.a u' → u = u') : Unif X.secretKey := by
  let input (p : Fin U × Fin n) : HashInput lm → Bit :=
    Sum.elim (streamLabel 4 p.2.succ (X.a p.1)) (zeroPad (X.b p.1))
  have blocks : Unif fun (H : Hash lm) p => H (input p) := unif_restrict fun i j same => by
    obtain ⟨-, block, seed, -⟩ := streamInput_inj (by decide) (i.2.succ.2.trans short) (j.2.succ.2.trans short) same
    exact Prod.ext (distinct _ _ seed) (Fin.succ_inj.1 (Fin.ext block))
  have by_user : Unif (Function.curry : (Fin U × Fin n → Block) → _) :=
    avg_inv _ Function.uncurry (fun _ => rfl) fun _ => rfl
  exact (uniform.pi.comp (by_user.comp blocks) :)

/-! ## Failures and guesses are rare -/

section
variable (ok : CountersFit P) {H1 : Hash lm} (distinct : ∀ u u', X.matrixSeed H1 u = X.matrixSeed H1 u' → u = u') {θ m : ℚ}
  (queries : ∀ H, (numQueries (X.simulatedQueries H k r fr) : ℚ) ≤ m)
include ok distinct queries

/-- With `m` queries she hashes at most `m θ` messages on average, where `θ` is about one over the length of
the chain. This remains true under any weight `W` that ignores the coins and the chains. -/
theorem mean_hashed_messages_le (hθ : (1 : ℚ) / P.chainLength + P.chainLength / 2 ^ 207 ≤ θ)
    (W : Hash lm → ℚ) (nonneg : ∀ H, 0 ≤ W H)
    (ignores : ∀ H H', (∀ q, ¬ HasUse 5 q → ¬ HasUse 6 q → H' q = H q) → W H' = W H) :
    (avg fun H => (∑ g, ind (X.HashesMessage k r fr (X.matrixSeed H1) (X.withKeysFrom H1 H) g)) * W H) ≤
      m * θ * avg W := by
  have seed (H) := matrixSeed_replaceOn (X := X) H1 H
  let asked (H : Hash lm) :=
    hashQueriesIn (addChainSum P.chainLength (replaceOn X.IsKeyInput H1 H)) (X.simulatedQueries (X.withKeysFrom H1 H) k r fr)
  -- To hash a message she has to end its chain, ...
  have ends_chain (H g) (hashes : X.HashesMessage k r fr (X.matrixSeed H1) (X.withKeysFrom H1 H) g) :
      ¬ X.IsChallenge g ∧ OccursBefore (EndsChain (X.matrixSeed H1 g.1, g.2)) NoEvent (asked H) := by
    have occurs := occursBefore_hashQueriesIn
      (p := fun q => ∃ j : Fin (P.coinBlocks + 1), coinInput (X.matrixSeed H1) g j = q) _ hashes.2
    rw [FixedDraws.withKeysFrom, addChainSum_unchained] at occurs
    exact ⟨hashes.1, occursBefore_mono (by rintro q ⟨j, rfl⟩; exact endsChain_streamLabel) _ occurs⟩
  -- ... and for that she needs every link.
  have every_link := mean_hits_le_mean_queries (r := fun _ => True) ok.3 hθ
    (fun g : Fin U × (SaltAndMessage lm → Bit) => (X.matrixSeed H1 g.1, g.2)) (fun g => ¬ X.IsChallenge g)
    (fun _ _ same => Prod.ext (distinct _ _ (Prod.mk.inj same).1) (Prod.mk.inj same).2) asked
    (fun g fresh j step H => by
      have few := fewEarlyHits_simulated (k := k) (r := r) (fr := fr) ok (seed H ▸ distinct) g fresh step
      simp only [seed, shiftedHash_replaceOn fun q (key : X.IsKeyInput q) =>
        ⟨not_hasUse_of_isKeyInput (by decide) key, not_hasUse_of_isKeyInput (by decide) key⟩] at few
      exact few)
    (fun _ _ _ => trivial) W nonneg ignores
  calc _ ≤ _ := avg_le fun H =>
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun g _ => ind_le (ends_chain H g)) (nonneg H)
    _ ≤ θ * avg fun H => countQueries (fun _ => True) (asked H) * W H := every_link
    _ ≤ θ * avg fun H => m * W H := mul_le_mul_of_nonneg_left
        (avg_le fun H => mul_le_mul_of_nonneg_right
          ((countQueries_hashQueriesIn_le _).trans (queries _)) (nonneg H))
        (le_trans (by positivity) hθ)
    _ = _ := by rw [avg_mul]; ring

/-- Each of these messages fails with about the probability `δ` of the worst key. -/
theorem pr_hashes_failure_le [Fintype P.Sk] {δ : ℚ} (length : 64 ≤ lm ∧ lm ≤ 320)
    (hθ : (1 : ℚ) / P.chainLength + P.chainLength / 2 ^ 207 ≤ θ) (messages : 0 ≤ m * θ) (nonneg : 0 ≤ δ)
    (worst : ∀ u A μ, P.failureProb (X.secretKey H1 u) A μ ≤ δ) :
    (Pr fun H => ∃ g, X.HashesMessage k r fr (X.matrixSeed H1) (X.withKeysFrom H1 H) g ∧
        FailsOrCollides P (X.matrixSeed H1) (X.secretKey H1) H H g) ≤
      m * θ * (257 / 256 * δ + U / 2 ^ 312 + 2 ^ lm / 2 ^ 559) := by
  have seed (H) := matrixSeed_replaceOn (X := X) H1 H
  refine Pr_exists_badAttempt_le (X.matrixSeed H1) (X.secretKey H1) ok length nonneg messages
    (fun H => X.HashesMessage k r fr (X.matrixSeed H1) (X.withKeysFrom H1 H))
    (fun H g z => and_congr_right fun fresh => ?_) (mean_hashed_messages_le ok distinct queries hθ) worst
  -- Whether she hashes `g` does not depend on its coins.
  exact queriedBefore_simulated_congr ok (seed H ▸ distinct) g fresh
    (Z := fun q => ∃ j : Fin (P.coinBlocks + 1), coinInput (X.matrixSeed H1) g j = q)
    (fun q => ∃ j : Fin (P.coinBlocks + 1), coinInput (X.matrixSeed H1) g j = q) NoEvent
    (seed H ▸ ⟨0, rfl⟩) (fun _ => .inl) (fun _ inside => seed H ▸ inside)
    fun _ outside => congrArg (ite _ _) (extend_off (not_exists.1 outside) _ _)

/-- A decapsulation query guesses the tag of at most 2^320 messages for each user. -/
theorem pr_guesses_tag_le (length : lm ≤ 320) :
    (Pr fun H => ∃ g, X.GuessesTag k r fr (X.matrixSeed H1) (X.withKeysFrom H1 H) g (tag (H (coinInput (X.matrixSeed H1) g 0)))) ≤
      m * U / 2 ^ 448 := by
  have seed (H) := matrixSeed_replaceOn (X := X) H1 H
  refine (pr_guessed_tag_le (X.matrixSeed H1) (n := m)
    (fun H => X.GuessesTag k r fr (X.matrixSeed H1) (X.withKeysFrom H1 H))
    (fun H g z τ => and_congr_right fun fresh => ?_) fun H u μ => ?_).trans ?_
  · -- Her guesses for the tag of `g` do not depend on that tag.
    exact queriedBefore_simulated_congr ok (seed H ▸ distinct) g fresh (Z := (· = coinInput (X.matrixSeed H1) g 0))
      NoEvent (· = coinInput (X.matrixSeed H1) g 0) (seed H ▸ rfl) (fun _ => .inr) (fun _ same => ⟨0, seed H ▸ same.symm⟩)
      fun _ other => congrArg (ite _ _) (Function.update_of_ne other ..)
  · -- A query has only one salt and one tag.
    refine (Finset.sum_le_sum fun _ _ => ind_le And.right).trans (le_trans ?_ (queries (X.withKeysFrom H1 H)))
    exact sum_queriedBefore_le (I := (Fin 256 → Bit) × (Fin 768 → Bit))
      (stop := fun i q => addChainSum P.chainLength (X.withKeysFrom H1 H) q = coinInput (X.matrixSeed H1) (u, Sum.elim i.1 μ) 0)
      (fun _ => NoEvent) (fun i => (· ∘ inl = Sum.elim i.1 i.2)) (fun _ _ _ => False.elim)
      (fun _ _ _ first second => Prod.ext_iff.2 (Sum.elim_eq_iff.1 (first.symm.trans second))) _
  · have : 0 ≤ m := (Nat.cast_nonneg _).trans (queries H1)
    rw [cast_card_prod, Nat.card_fin, cast_card_bits]
    calc _ ≤ m * ((2 : ℚ) ^ 768)⁻¹ * (2 ^ 320 * U) := by gcongr; norm_num
      _ = _ := by ring

end

/-- Once the keys are drawn, the two runs differ only by one of these two events. -/
theorem failure_or_guess_of_runs_differ (inj : ∀ u u', X.nu u = X.nu u' → u = u') {H1 : Hash lm}
    (differ : X.realRun (X.withKeysFrom H1 H) (X.requestAnswers (X.withKeysFrom H1 H) k r fr) ≠
      X.simulatedRun (X.withKeysFrom H1 H) (X.requestAnswers (X.withKeysFrom H1 H) k r fr)) :
    (∃ g, X.HashesMessage k r fr (X.matrixSeed H1) (X.withKeysFrom H1 H) g ∧
        FailsOrCollides P (X.matrixSeed H1) (X.secretKey H1) H H g) ∨
      ∃ g, X.GuessesTag k r fr (X.matrixSeed H1) (X.withKeysFrom H1 H) g (tag (H (coinInput (X.matrixSeed H1) g 0))) := by
  -- The keys come from `H1`, and everything else from `H`.
  have rest := replaceOn_keys_of_other_use (X := X) H1 H
  have matrix : P.matrix (X.withKeysFrom H1 H) = P.matrix H :=
    (direct_scheme_unchained P _).1.trans (funext₂ fun _ _ => rest 1 _ _ _ _ (by decide))
  have masks : P.masks (X.withKeysFrom H1 H) = P.masks H :=
    (direct_scheme_unchained P _).2.1.trans (funext₂ fun _ _ => rest 2 _ _ _ _ (by decide))
  have encrypt : P.encryptWith (X.withKeysFrom H1 H) = P.encryptWith H := by
    unfold Encryption.encryptWith
    rw [matrix, masks]
  have coins : P.directCoins (replaceOn X.IsKeyInput H1 H) = P.directCoins H := funext₃ fun _ _ _ => rest 5 _ _ _ _ (by decide)
  have tags (a u v) := rest 5 0 a u v (by decide)
  have own_tag (g) : replaceOn X.IsKeyInput H1 H (coinInput (X.matrixSeed H1) g 0) = H (coinInput (X.matrixSeed H1) g 0) := tags _ _ _
  have direct : unchained P.chainLength (X.withKeysFrom H1 H) = replaceOn X.IsKeyInput H1 H := by
    simp only [FixedDraws.withKeysFrom, unchained_unchained]
  by_contra neither
  refine differ (realRun_eq_simulatedRun inj (fun failure => neither (.inl ?_)) fun guess => neither (.inr ?_))
  · simpa only [FailsOrCollides, FailsToDecrypt, TagOfOtherInput, publicKeysOf, direct, matrixSeed_withKeysFrom, secretKey_withKeysFrom,
      matrix, masks, encrypt, coins, tags] using failure
  · simpa only [direct, matrixSeed_withKeysFrom, own_tag] using guess

/-- **The simulated run is almost always the real one.** The attacker makes at most `m` queries, and `δ`
bounds the mean failure probability of the worst key. -/
theorem pr_runs_differ_le (ok : CountersFit P) (short : n + 1 < 2 ^ 56) [Fintype P.Sk] {δ θ m T : ℚ}
    (length : 64 ≤ lm ∧ lm ≤ 320) (hθ : (1 : ℚ) / P.chainLength + P.chainLength / 2 ^ 207 ≤ θ)
    (θ_nonneg : 0 ≤ θ) (uniform : Unif X.φ) (failures : P.WorstKeyFailure U δ)
    (inj : ∀ u u', X.nu u = X.nu u' → u = u') (key_seeds : ∀ u u', X.a u = X.a u' → u = u')
    (queries : ∀ H, (numQueries (X.simulatedQueries H k r fr) : ℚ) ≤ m) (le_cost : m ≤ T) :
    (Pr fun H => (∀ u u', X.matrixSeed H u = X.matrixSeed H u' → u = u') ∧
        X.realRun H (X.requestAnswers H k r fr) ≠ X.simulatedRun H (X.requestAnswers H k r fr)) ≤
      m * (θ * (257 / 256 * δ + U / 2 ^ 312 + 2 ^ lm / 2 ^ 559)) + T * U / 2 ^ 448 := by
  have messages : 0 ≤ m * θ := mul_nonneg ((Nat.cast_nonneg _).trans (queries fun _ _ => 0)) θ_nonneg
  obtain ⟨worst, worst_nonneg, le_worst, mean_worst⟩ := failures
  rw [pr_eq_withKeysFrom X]
  calc _ ≤ avg fun H1 =>
        m * θ * (257 / 256 * worst (X.secretKey H1) + U / 2 ^ 312 + 2 ^ lm / 2 ^ 559) + T * U / 2 ^ 448 :=
        avg_le fun H1 => ?_
    _ ≤ _ := by
      simp only [avg_add, avg_mul, avg_const, unif_secretKeys short uniform key_seeds worst]
      rw [← mul_assoc m θ]
      gcongr
  -- Now the keys are fixed.
  simp only [matrixSeed_withKeysFrom]
  by_cases distinct : ∀ u u', X.matrixSeed H1 u = X.matrixSeed H1 u' → u = u'
  · refine (avg_le fun H => ind_or fun event => failure_or_guess_of_runs_differ inj event.2).trans ?_
    rw [avg_add]
    exact add_le_add
      (pr_hashes_failure_le ok distinct queries length hθ messages (worst_nonneg _) (le_worst _))
      (pr_guesses_tag_le ok distinct (fun H => (queries H).trans le_cost) length.2)
  · have := worst_nonneg (X.secretKey H1)
    have : 0 ≤ T := ((Nat.cast_nonneg _).trans (queries H1)).trans le_cost
    exact avg_le_const fun H => (ind_neg fun event => distinct event.1).trans_le (by positivity)

/-! ## Collisions -/

theorem unif_first40_of_block : Unif first40 :=
  unif_restrict (X := Bit) (e := fun i : Fin 320 => (⟨i, by omega⟩ : Fin 1088))
    fun _ _ same => Fin.ext (congrArg Fin.val same :)

/-- The birthday bound for the first 40 bytes of the hashes of distinct inputs. -/
theorem pr_first40_collide_le {N : ℕ} (input : Fin N → HashInput lm → Bit)
    (distinct : ∀ i j, input i = input j → i = j) :
    (Pr fun H : Hash lm => ¬ ∀ i j, first40 (H (input i)) = first40 (H (input j)) → i = j) ≤
      (Nat.card Bytes40 : ℚ)⁻¹ * (N * N) :=
  (unif_restrict (X := Block) distinct fun y => ind (¬ ∀ i j, first40 (y i) = first40 (y j) → i = j)).trans_le
    (Pr_collision_le unif_first40_of_block)

/-- Distinct key seeds almost always give distinct matrices. -/
theorem pr_matrixSeeds_collide_le (key_seeds : ∀ u u', X.a u = X.a u' → u = u') :
    (Pr fun H => ¬ ∀ u u', X.matrixSeed H u = X.matrixSeed H u' → u = u') ≤ (Nat.card Bytes40 : ℚ)⁻¹ * (U * U) :=
  pr_first40_collide_le (fun u => Sum.elim (streamLabel 4 0 (X.a u)) (zeroPad (X.b u)))
    fun _ _ same => key_seeds _ _ (streamInput_inj (by decide) (by decide) (by decide) same).2.2.1

/-- Distinct messages almost always have distinct pre-keys, and so distinct final hash queries. -/
theorem pr_finalQueries_collide_le (messages : ∀ s s', X.w s = X.w s' → s = s') :
    (Pr fun H => ¬ X.FinalQueriesDistinct H) ≤ (Nat.card Bytes40 : ℚ)⁻¹ * (S * S) := by
  rw [pr_eq_withKeysFrom X]
  refine avg_le_const fun H1 => ?_
  let input (s : Fin S) : HashInput lm → Bit := Sum.elim (streamLabel 5 0 (X.matrixSeed H1 (X.dest s))) (X.w s)
  refine le_trans ?_ (pr_first40_collide_le input fun _ _ same => messages _ _ (Sum.elim_eq_iff.1 same).2)
  refine avg_le fun H => ind_le fun collide pre_keys => collide fun s s' same => pre_keys s s' ?_
  have first_block (s) : X.senderCoins (X.withKeysFrom H1 H) s 0 = H (input s) := by
    rw [FixedDraws.senderCoins, matrixSeed_withKeysFrom, FixedDraws.withKeysFrom, (real_scheme_unchained P _).1]
    exact replaceOn_keys_of_other_use H1 H 5 0 _ _ _ (by decide)
  rw [← first_block, ← first_block]
  exact (Sum.elim_eq_iff.1 (Sum.elim_eq_iff.1 (Sum.elim_eq_iff.1 same).1).1).2

end ShannonKEM.Transform.Corruptions
