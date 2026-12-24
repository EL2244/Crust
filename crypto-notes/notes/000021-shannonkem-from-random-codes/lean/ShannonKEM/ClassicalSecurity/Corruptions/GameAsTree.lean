import ShannonKEM.ClassicalSecurity.Corruptions.Runs
import ShannonKEM.ClassicalSecurity.Corruptions.GuessedTags
/-!
# To notice a real shared key, she has to hash its pre-key

We write the game with corruptions as the run of a tree. Then we exchange the shared keys of the tested
ciphertexts with the uniform strings that the other case of the game shows in their place. A fair run
neither has these keys revealed nor corrupts their recipients, so it goes exactly as before unless it
makes the final hash query of a tested ciphertext (`pr_wins_le_of_exchange`).
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Corruptions
open Classical Sum Cca
variable {lm n U S : ℕ} {B I O : Type}

/-! ## Names and answers -/

theorem named_apply_name {nm : I → Name} (inj : ∀ i j, nm i = nm j → i = j) (f : I → O → Bit) (i) :
    named nm f (nm i) = f i :=
  have in_use : ∃ j, nm j = nm i := ⟨i, rfl⟩
  (dite_eq_left in_use).trans (congrArg f (inj _ _ in_use.choose_spec))

theorem named_congr {nm : I → Name} {f g : I → O → Bit} {x} (same : ∀ i, nm i = x → f i = g i) :
    named nm f x = named nm g x := by
  unfold named
  split_ifs with in_use
  exacts [same _ in_use.choose_spec, rfl]

/-- The answer to a request depends only on the entry that it names. -/
theorem answerRequest_congr {nu : Fin U → Name} {ns : Fin S → Name} {a a' b b' c c' k x}
    (corrupt : k = .corrupt → ∀ v, nu v = x → a v = a' v)
    (reveal : k = .reveal → ∀ s, ns s = x → b s = b' s)
    (test : k = .test → ∀ s, ns s = x → c s = c' s) :
    answerRequest nu ns a b c k x = answerRequest nu ns a' b' c' k x := by
  cases k <;> simp only [answerRequest]
  · exact named_congr (corrupt rfl)
  · exact named_congr fun s name => by rw [reveal rfl s name]
  · exact named_congr fun s name => by rw [test rfl s name]

/-- A shared key is the start of a block. -/
def keysOfBlocks (Z : Fin S → Block) (s : Fin S) : SharedKey := fun i => Z s ⟨i, by omega⟩

theorem unif_keysOfBlocks : Unif (keysOfBlocks (S := S)) :=
  (unif_restrict (X := Bit) (e := fun i : Fin keyBits => (⟨i, by omega⟩ : Fin 1088))
    fun _ _ same => Fin.ext (congrArg Fin.val same :)).pi

/-! ## The game, as a function of the hash function -/

/-- Everything that is fixed before the hash function is drawn. The fields are named as in
`corruptionGame`. -/
structure FixedDraws (P : Encryption lm) (B : Type) (n U S : ℕ) where
  /-- The secret key that `n` blocks of hash output give. -/
  φ : (Fin n → Block) → P.Sk
  /-- The hashes of the public key and the ciphertext. -/
  dig : P.Digest
  /-- The second random function. -/
  G : LongHash B
  /-- The names of the users. -/
  nu : Fin U → Name
  /-- The names of the ciphertexts. -/
  ns : Fin S → Name
  /-- The recipient of each ciphertext. -/
  dest : Fin S → Fin U
  /-- The ciphertexts that she may test. -/
  can : Fin S → Prop
  /-- The attacker. -/
  E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S)
  /-- The two halves of each user's key seed. -/
  (a b : Fin U → Bytes40)
  /-- The secrets for implicit rejection. -/
  z : Fin U → Bytes40
  /-- The salt and the message of each ciphertext. -/
  w : Fin S → SaltAndMessage lm → Bit

variable {P : Encryption lm} [P.RelabelPositions] (X : FixedDraws P B n U S) (H H' : Hash lm)

/-- The seed of a user's matrix. -/
def FixedDraws.matrixSeed (u : Fin U) : Bytes40 := first40 (hashStream H 4 (n + 1) (X.a u) (zeroPad (X.b u)) 0)

def FixedDraws.secretKey (u : Fin U) : P.Sk := X.φ fun j => hashStream H 4 (n + 1) (X.a u) (zeroPad (X.b u)) j.succ

def FixedDraws.publicKey (u : Fin U) : P.Pk → Bit := P.publicKey (P.matrix H (X.matrixSeed H u)) (X.secretKey H u)

/-- The pre-key, the tag and the coins of ciphertext `s`. -/
def FixedDraws.senderCoins (s : Fin S) := P.coins H (X.matrixSeed H (X.dest s)) (X.w s)

def FixedDraws.ciphertext (s : Fin S) : P.Ciphertext → Bit :=
  P.encryptWith H (X.matrixSeed H (X.dest s)) (X.publicKey H (X.dest s)) (X.senderCoins H s) (X.w s)

/-- The hash query whose answer is the shared key of ciphertext `s`. -/
def FixedDraws.finalQuery (s : Fin S) : HashInput lm → Bit :=
  finalInput (first40 (X.senderCoins H s 0)) (X.w s ∘ inl)
    (X.dig (Sum.elim (X.matrixSeed H (X.dest s)) (Sum.elim (X.publicKey H (X.dest s)) (X.ciphertext H s))))

/-- The shared keys. -/
def FixedDraws.sentKey : Fin S → SharedKey := keysOfBlocks fun s => H (X.finalQuery H s)

/-- What the attacker learns by corrupting a user. -/
def FixedDraws.keySeed (u : Fin U) : RequestAnswer → Bit := Sum.elim (X.a u) (X.b u)

/-- The answers to her requests. A corruption returns `k`. A test returns the shared key if `r` holds, and
otherwise the string `fr`. -/
def FixedDraws.requestAnswers (k : Fin U → RequestAnswer → Bit) (r : Prop) (fr : Fin S → SharedKey) :=
  answerRequest X.nu X.ns k (X.sentKey H) fun s => if r then X.sentKey H s else fr s

/-- Decapsulation with the secret keys. A user rejects the ciphertexts that were sent to it. -/
def FixedDraws.trueDecaps (x : Name) (c : P.Ciphertext → Bit) : InnerAnswer :=
  named X.nu (fun u =>
    if ∃ s, X.dest s = u ∧ X.ciphertext H s = c then fun _ => 0
    else P.decryptAndCheck H (X.matrixSeed H u) (X.secretKey H u) c) x

/-- Her tree, for these keys and ciphertexts. -/
def FixedDraws.queryTree : QueryTree lm P.Ciphertext := attackerTree P X.dig X.G X.nu X.dest X.E (X.matrixSeed H) (X.publicKey H) X.z (X.ciphertext H)

/-- Her run, if requests are answered by `A` and decapsulation queries with the secret keys. -/
def FixedDraws.realRun (A) := runTree (addChainSum P.chainLength H) H (fun _ => X.trueDecaps H) A (X.queryTree H) fun _ _ => 0

/-- The same, if decapsulation queries are answered from her hash queries. -/
def FixedDraws.simulatedRun (A) :=
  runTree (addChainSum P.chainLength H) H (decapsFromTable P H X.nu X.dest (X.matrixSeed H) (X.publicKey H) (X.ciphertext H)) A (X.queryTree H) fun _ _ => 0

/-- Every tested ciphertext is a target, its key is not revealed, and its recipient is not corrupted. -/
def FixedDraws.IsFair (l : List (QueryMade lm P.Ciphertext)) : Prop :=
  ∀ s, .ask .test (X.ns s) ∈ l →
    X.can s ∧ .ask .reveal (X.ns s) ∉ l ∧ .ask .corrupt (X.nu (X.dest s)) ∉ l

/-- She accepts, in a fair run. -/
def FixedDraws.Wins (r : Prop) (fr : Fin S → SharedKey) : Prop :=
  (X.realRun H (X.requestAnswers H X.keySeed r fr)).1 = 1 ∧ X.IsFair (X.realRun H (X.requestAnswers H X.keySeed r fr)).2

/-- No two ciphertexts get their shared keys from the same hash query. -/
def FixedDraws.FinalQueriesDistinct : Prop := ∀ s s', X.finalQuery H s = X.finalQuery H s' → s = s'

/-- The final hash queries are distinct, and a fair run makes that of a tested ciphertext. -/
def FixedDraws.QueriesTestedKey (r : Prop) (fr : Fin S → SharedKey) : Prop :=
  X.FinalQueriesDistinct H ∧ X.IsFair (X.realRun H (X.requestAnswers H X.keySeed r fr)).2 ∧
    ∃ s, .ask .test (X.ns s) ∈ (X.realRun H (X.requestAnswers H X.keySeed r fr)).2 ∧
      .call (X.finalQuery H s) ∈ (X.realRun H (X.requestAnswers H X.keySeed r fr)).2

/-- The set of the ciphertexts that she tests. -/
def FixedDraws.Tests (r : Prop) (fr : Fin S → SharedKey) (s : Fin S) : Prop :=
  .ask .test (X.ns s) ∈ (X.realRun H (X.requestAnswers H X.keySeed r fr)).2

attribute [local irreducible] avg

/-- The decapsulation oracle of the game relabels, decrypts, and makes the final hash. -/
theorem decapsOracle_factors (inj : ∀ u u', X.nu u = X.nu u' → u = u') (v : Name) (y) :
    named X.nu (fun u => P.decapsOracle X.dig H (X.matrixSeed H u) (X.secretKey H u) (X.z u)
      (∃ s, X.dest s = u ∧ X.ciphertext H s = X.dig.relabel (X.matrixSeed H u) (X.publicKey H u) y)
      (X.dig.relabel (X.matrixSeed H u) (X.publicKey H u) y)) v =
    let c := relabelFor P X.dig X.nu (X.matrixSeed H) (X.publicKey H) v y
    decapsAnswerFor X.nu v (X.trueDecaps H v c) (H (finalInputFor P X.dig X.nu (X.matrixSeed H) (X.publicKey H) X.z v c (X.trueDecaps H v c))) := by
  by_cases in_use : ∃ u, X.nu u = v
  case neg => exact (dite_eq_right in_use).trans (funext fun _ => (ite_eq_right in_use).symm)
  obtain ⟨u, rfl⟩ := id in_use
  simp only [relabelFor, named_apply_name inj]
  generalize X.dig.relabel (X.matrixSeed H u) (X.publicKey H u) y = c
  unfold decapsAnswerFor finalInputFor FixedDraws.trueDecaps Encryption.decapsOracle Encryption.decaps Cca.preKeyOrSecret bit
  simp only [named_apply_name inj, ite_eq_left in_use]
  by_cases barred : ∃ s, X.dest s = u ∧ X.ciphertext H s = c
  · simp only [barred, _root_.not_true, false_and, ite_true, ite_false, zero_ne_one]
    rfl
  · simp only [barred, not_false_iff, true_and, ite_false]
    rfl

/-- The game with corruptions is the run of the attacker's tree. -/
theorem corruptionGame_eq_avg_wins (dig : LongHash B → P.Digest) (φ : (Fin n → Block) → P.Sk) {nu : Fin U → Name}
    (inj : ∀ u u', nu u = nu u' → u = u') (ns dest can)
    (E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S)) (r) :
    P.corruptionGame dig φ nu ns dest can E r =
      avg fun G => avg fun a => avg fun b => avg fun z => avg fun w => avg fun Z => Pr fun H =>
        FixedDraws.Wins ⟨φ, dig G, G, nu, ns, dest, can, E, a, b, z, w⟩ H r (keysOfBlocks Z) := by
  refine avg_congr fun G => avg_congr fun a => avg_congr fun b => avg_congr fun z =>
    avg_congr fun w => ?_
  let X : FixedDraws P B n U S := ⟨φ, dig G, G, nu, ns, dest, can, E, a, b, z, w⟩
  refine Eq.trans (avg_congr fun fr => avg_congr fun H => ind_congr ?_)
    (unif_keysOfBlocks fun fr => Pr fun H => X.Wins H r fr).symm
  obtain ⟨same_output, same_requests⟩ := run_eq_runTree (ρ := addChainSum P.chainLength H) (H := H) (G := G)
    (A := X.requestAnswers H X.keySeed r fr) (un := relabelFor P (dig G) nu (X.matrixSeed H) (X.publicKey H))
    (pt := finalInputFor P (dig G) nu (X.matrixSeed H) (X.publicKey H) z) (say := decapsAnswerFor nu) (D := X.trueDecaps H)
    (funext₂ (decapsOracle_factors X H inj)) E
    (Sum.elim (fun (u, i) => Sum.elim (X.matrixSeed H u) (Sum.elim (X.publicKey H u) (z u)) i)
      fun (s, i) => (dig G).relabel (X.matrixSeed H (dest s)) (X.publicKey H (dest s)) (X.ciphertext H s) i)
    (fun _ => []) fun _ _ => 0
  refine and_congr same_output.congr_left (forall_congr' fun s => imp_congr (same_requests ..) ?_)
  exact and_congr .rfl (and_congr (not_congr (same_requests ..)) (not_congr (same_requests ..)))

/-! ## Exchanging the shared keys -/

variable {X H H'} (ok : CountersFit P) (hn : n + 1 < 2 ^ 56)

/-- The final hash has the use 20, so new shared keys leave all other uses alone. -/
theorem overwriteAt_of_not_final (A Z y) (not_final : ¬ HasUse 20 y) : overwriteAt (X.finalQuery H) A H Z y = H y := by
  refine overwriteAt_of_ne ?_
  rintro ⟨s, -, rfl⟩
  exact not_final ((hasUse_hashInput (d := 20) (by decide)).2 rfl)

include ok hn

/-- Only the shared keys depend on the final hash. -/
theorem unchanged_by_final_hash (same : ∀ y, ¬ HasUse 20 y → H' y = H y) :
    X.matrixSeed H' = X.matrixSeed H ∧ X.publicKey H' = X.publicKey H ∧ X.senderCoins H' = X.senderCoins H ∧ X.ciphertext H' = X.ciphertext H ∧ X.finalQuery H' = X.finalQuery H ∧
      X.trueDecaps H' = X.trueDecaps H ∧ X.queryTree H' = X.queryTree H ∧ decapsFromTable (U := U) (S := S) P H' = decapsFromTable P H ∧
      addChainSum P.chainLength H' = addChainSum P.chainLength H := by
  obtain ⟨matrix, coins, encrypt, decrypt⟩ := scheme_eq_of_hash_agree ok fun d j a v w use _ => same _ fun final => by
    have := (hasUse_hashInput (by omega)).1 final
    omega
  have keys : hashStream H' 4 (n + 1) = hashStream H 4 (n + 1) := funext₃ fun _ _ _ =>
    same _ fun final => absurd ((hasUse_hashInput (d := 4) (v := fun _ => 0) (by decide)).1 final) (by decide)
  have chains : addChainSum P.chainLength H' = addChainSum P.chainLength H := addChainSum_congr fun y link =>
    same y fun final => absurd (hasUse_unique (by decide) link final) (by decide)
  unfold FixedDraws.queryTree FixedDraws.trueDecaps FixedDraws.finalQuery FixedDraws.ciphertext FixedDraws.senderCoins FixedDraws.publicKey FixedDraws.secretKey FixedDraws.matrixSeed decapsFromTable
  rw [matrix, coins, encrypt, decrypt, keys]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, chains⟩

/-- Take a fair run that makes the final hash query of no tested ciphertext. Exchange the shared keys of
the tested ciphertexts with the uniform strings, and go over to the other case `r'` of the game. Then all
her queries get the same answers as before. -/
theorem realRun_exchanged {r r' : Prop} (opposite : r' ↔ ¬ r) {Z : Fin S → Block} {A : Fin S → Prop}
    (tested : X.Tests H r (keysOfBlocks Z) = A) (distinct : X.FinalQueriesDistinct H) (wins : X.Wins H r (keysOfBlocks Z))
    (unnoticed : ¬ X.QueriesTestedKey H r (keysOfBlocks Z)) :
    X.realRun (overwriteAt (X.finalQuery H) A H Z)
        (X.requestAnswers (overwriteAt (X.finalQuery H) A H Z) X.keySeed r' (keysOfBlocks fun s => if A s then H (X.finalQuery H s) else Z s)) =
      X.realRun H (X.requestAnswers H X.keySeed r (keysOfBlocks Z)) := by
  have in_set (s) : A s ↔ X.Tests H r (keysOfBlocks Z) s := by rw [tested]
  obtain ⟨-, -, -, -, same_final, same_decaps, same_tree, -, same_chains⟩ :=
    unchanged_by_final_hash (X := X) ok hn (overwriteAt_of_not_final (X := X) (H := H) A Z)
  rw [FixedDraws.realRun, same_decaps, same_tree, same_chains]
  refine runTree_congr _ _ _ (fun q asked => overwriteAt_of_ne ?_) fun k x asked =>
    answerRequest_congr (fun _ _ _ => rfl) ?_ ?_
  · -- She hashes none of the exchanged inputs.
    rintro ⟨s, chosen, rfl⟩
    exact unnoticed ⟨distinct, wins.2, s, (in_set s).1 chosen, asked⟩
  · -- A revealed key is not that of a tested ciphertext.
    rintro rfl s rfl
    have untested : ¬ A s := fun chosen => (wins.2 s ((in_set s).1 chosen)).2.1 asked
    funext j
    simp only [FixedDraws.sentKey, keysOfBlocks, same_final, overwriteAt_apply distinct, ite_eq_right untested]
  · -- For a test, the two changes cancel.
    rintro rfl s rfl
    funext j
    by_cases real : r <;>
      simp only [FixedDraws.sentKey, keysOfBlocks, same_final, overwriteAt_apply distinct, ite_eq_left ((in_set s).2 asked), opposite,
        real, _root_.not_true, not_false_iff, ite_true, ite_false]

/-- **She wins about as often in both cases of the game**, unless two final hash queries coincide or she
makes that of a tested ciphertext. -/
theorem pr_wins_le_of_exchange {r r' : Prop} (opposite : r' ↔ ¬ r) :
    (avg fun Z => Pr fun H => X.Wins H r (keysOfBlocks Z)) ≤
      (avg fun Z => Pr fun H => X.Wins H r' (keysOfBlocks Z)) +
        ((Pr fun H => ¬ X.FinalQueriesDistinct H) + avg fun Z => Pr fun H => X.QueriesTestedKey H r (keysOfBlocks Z)) := by
  let Quiet (A H Z) :=
    X.FinalQueriesDistinct H ∧ X.Wins H r (keysOfBlocks Z) ∧ X.Tests H r (keysOfBlocks Z) = A ∧ ¬ X.QueriesTestedKey H r (keysOfBlocks Z)
  let Other (A H Z) := X.Wins H r' (keysOfBlocks Z) ∧ X.Tests H r' (keysOfBlocks Z) = A
  -- For each set of tested ciphertexts, the exchange turns a quiet win into a win in the other case.
  have exchanged (A) : (avg fun Z => Pr fun H => Quiet A H Z) ≤ avg fun Z => Pr fun H => Other A H Z := by
    refine pr_le_of_exchange X.finalQuery A (fun H Z => ?_) (Quiet A) (Other A) (fun _ _ => And.left) ?_
    · obtain ⟨-, -, -, -, same_final, -⟩ := unchanged_by_final_hash (X := X) ok hn (overwriteAt_of_not_final (X := X) (H := H) A Z)
      exact same_final
    · rintro H Z ⟨distinct, wins, tested, unnoticed⟩
      unfold Other FixedDraws.Wins FixedDraws.Tests
      rw [realRun_exchanged ok hn opposite tested distinct wins unnoticed]
      exact ⟨wins, tested⟩
  -- Every run tests exactly one set.
  have some_set (Z H) : ind (X.Wins H r (keysOfBlocks Z)) ≤
      ∑ A, ind (Quiet A H Z) + (ind (¬ X.FinalQueriesDistinct H) + ind (X.QueriesTestedKey H r (keysOfBlocks Z))) := by
    refine (ind_or fun wins => or_iff_not_imp_right.2 fun neither => ?_).trans
      (add_le_add (ind_exists_le_sum _) (ind_or id))
    rw [not_or, Classical.not_not] at neither
    exact ⟨_, neither.1, wins, rfl, neither.2⟩
  have one_set (Z H) : ∑ A, ind (Other A H Z) ≤ ind (X.Wins H r' (keysOfBlocks Z)) :=
    (Fintype.sum_eq_single (X.Tests H r' (keysOfBlocks Z)) fun A different =>
      ind_neg fun other => different other.2.symm).trans_le (ind_le And.left)
  have first := avg_le fun Z => avg_le (some_set Z)
  have second := Finset.sum_le_sum (s := .univ) fun A _ => exchanged A
  have third := avg_le fun Z => avg_le (one_set Z)
  simp only [Pr, avg_add, avg_sum, avg_const] at first second third ⊢
  exact first.trans (add_le_add (second.trans third) le_rfl)

end ShannonKEM.Transform.Corruptions
