import ShannonKEM.ClassicalSecurity.Corruptions.SimulatedDecapsulation
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.Sums
/-!
# Corruptions: one key at a time

To gain an advantage, the attacker has to query the final hash of a ciphertext on which she is tested.
Its recipient `u` is never corrupted, so she does this without the key seed of `u`
(`exists_queriesTarget`). Until that query the shared keys of the targets of `u` look uniform, so she
finds one of their pre-keys without them too (`pr_queriesTarget_le`).

Such a run needs no secret of `u`. We fix all other keys and build them into a program, which is then an
eavesdropper on the single key `u`. It is given real or uniform pre-keys, and accepts if she asks for one
of them, as she almost never does if they are uniform. So she finds a pre-key hardly more often than an
eavesdropper's advantage allows (`pr_findsPreKey_le`).
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Corruptions
open Classical Sum Cca Scheme
open Function (extend update)
variable {lm n U S N : ℕ} {B : Type} {P : Encryption lm}
attribute [local irreducible] avg
set_option exponentiation.threshold 1000

/-! ## A run without the secrets of one key -/

section
variable [P.RelabelPositions] {X : FixedDraws P B n U S} {H : Hash lm} {real : Prop}
  {fresh : Fin S → SharedKey}

/-- Ciphertext `s` is a possible target, and is sent to the key `u`. -/
def FixedDraws.IsTargetOf (X : FixedDraws P B n U S) (u : Fin U) (s : Fin S) : Prop := X.can s ∧ X.dest s = u

/-- No two seeds or inputs of the final hash collide, and the attacker queries the final hash of a target
of `u`, in the run in which a corruption of `u` would be answered with zeros. -/
def FixedDraws.QueriesTarget (X : FixedDraws P B n U S) (u : Fin U) (H : Hash lm) (real : Prop)
    (fresh : Fin S → SharedKey) : Prop :=
  (∀ u u', X.matrixSeed H u = X.matrixSeed H u' → u = u') ∧ X.FinalQueriesDistinct H ∧
    ∃ s, X.IsTargetOf u s ∧ .call (X.finalQuery H s) ∈ X.simulatedQueries H (update X.keySeed u fun _ => 0) real fresh

/-- No two seeds collide, and one of her queries contains the salt and the pre-key of a target of `u`.
Now the shared keys of these targets are withheld too, and she gets the strings `Y` in their place. -/
def FixedDraws.FindsPreKey (X : FixedDraws P B n U S) (u : Fin U) (H : Hash lm) (real : Prop)
    (fresh Y : Fin S → SharedKey) : Prop :=
  (∀ u u', X.matrixSeed H u = X.matrixSeed H u' → u = u') ∧
    QueriesPreKey P X.dig X.G H X.nu X.ns X.dest X.E (X.matrixSeed H) (X.publicKey H) X.z (update X.keySeed u fun _ => 0)
      (X.IsTargetOf u) (X.ciphertext H) (fun s => first40 (X.senderCoins H s 0)) X.w Y fresh real

/-- In a fair run, the recipient of a tested ciphertext is not corrupted. So its key seed plays no
part. -/
theorem exists_queriesTarget (asks : X.QueriesTestedKey H real fresh)
    (distinct : ∀ u u', X.matrixSeed H u = X.matrixSeed H u' → u = u')
    (simulated : X.realRun H (X.requestAnswers H X.keySeed real fresh) = X.simulatedRun H (X.requestAnswers H X.keySeed real fresh)) :
    ∃ u, (∃ s, X.IsTargetOf u s) ∧ X.QueriesTarget u H real fresh := by
  obtain ⟨inputs, isFair, s, tested, queried⟩ := asks
  rw [simulated] at isFair tested queried
  obtain ⟨target, -, honest⟩ := isFair s tested
  refine ⟨_, ⟨s, target, rfl⟩, distinct, inputs, s, ⟨target, rfl⟩, ?_⟩
  rw [FixedDraws.simulatedQueries, FixedDraws.simulatedRun, runTree_congr (H := H) (A := X.requestAnswers H X.keySeed real fresh) _ _ _ (fun _ _ => rfl)
    fun kind name requested => ?_]
  · exact queried
  · refine answerRequest_congr (fun corrupts v isNamed => Function.update_of_ne ?_ ..) (fun _ _ _ => rfl)
      fun _ _ _ => rfl
    rintro rfl
    subst corrupts isNamed
    exact honest requested

/-- Until she queries the final hash of a target of `u`, its values there might as well be fresh. -/
theorem pr_queriesTarget_le (sizes : CountersFit P) (hn : n + 1 < 2 ^ 56) (u : Fin U) :
    (Pr fun H => X.QueriesTarget u H real fresh) ≤
      avg fun Y => Pr fun H => X.FindsPreKey u H real fresh (keysOfBlocks Y) := by
  rw [← avg_const (α := Fin S → Block) (Pr fun H => X.QueriesTarget u H real fresh)]
  -- Exchange the values of the hash function at the targets with the blocks `Y`.
  refine pr_le_of_exchange X.finalQuery (X.IsTargetOf u) (fun H Z => (unchanged_by_final_hash sizes hn (overwriteAt_of_not_final _ Z)).2.2.2.2.1) _ _
    (fun _ _ queries => queries.2.1) fun H Y ⟨distinct, inputs, s, target, queried⟩ => ?_
  obtain ⟨sameSeeds, sameKeys, sameCoins, sameCiphertexts, sameInputs, -, -, sameAnswers, sameTable⟩ :=
    unchanged_by_final_hash (X := X) sizes hn (overwriteAt_of_not_final (X := X) (H := H) (X.IsTargetOf u) Y)
  generalize exchanged : overwriteAt (X.finalQuery H) (X.IsTargetOf u) H Y = H' at *
  refine ⟨sameSeeds ▸ distinct, ?_⟩
  unfold QueriesPreKey
  extract_lets ciphertexts sharedKeys
  -- She gets the same ciphertexts and shared keys as before.
  have ciphertexts_eq : ciphertexts = X.ciphertext H' := funext fun s => ite_self _
  have sharedKeys_eq : sharedKeys = X.sentKey H := funext fun s => by
    by_cases own : X.IsTargetOf u s
    · exact (ite_eq_left own).trans (funext fun j => congrFun (ite_eq_left own) _)
    · have value : H' (X.finalQuery H' s) = H (X.finalQuery H s) := by
        rw [sameInputs, ← exchanged, overwriteAt_apply inputs, ite_eq_right own]
      refine (ite_eq_right own).trans ?_
      rw [ciphertexts_eq]
      exact funext fun j => congrFun value _
  rw [sharedKeys_eq, ciphertexts_eq, sameSeeds, sameKeys, sameCoins, sameCiphertexts, sameAnswers,
    sameTable]
  -- So the two runs agree up to her first query at a target.
  exact (queriedBefore_iff_exists _).1 ((queriedBefore_congr (Z := fun q => ∃ s, X.IsTargetOf u s ∧ X.finalQuery H s = q) (Z' := NoEvent)
    (fun _ _ => id) (fun q other => exchanged ▸ overwriteAt_of_ne other) (fun _ _ _ => rfl)
    (fun q ⟨s, own, input⟩ => .inl ⟨s, own, input ▸ ⟨rfl, rfl⟩⟩) _ _ (EntriesSatisfy.of_empty_table _ _)).2
    ((queriedBefore_iff_exists _).2 ⟨_, queried, s, target, rfl, rfl⟩))

/-- Such a run reads the given ciphertexts and pre-keys only at the targets, and the messages only
elsewhere. -/
theorem asksForPreKey_congr {dig G nu ns dest}
    {E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S)}
    {seed seed' pk pk' z keySeeds keySeeds' target ct ct' κ κ' w w' Y}
    (asks : QueriesPreKey P dig G H nu ns dest E seed pk z keySeeds target ct κ w Y fresh real)
    (sameSeeds : seed = seed') (sameKeys : pk = pk') (sameKeySeeds : keySeeds = keySeeds')
    (targets : ∀ s, target s → ct s = ct' s ∧ κ s = κ' s) (others : ∀ s, ¬ target s → w s = w' s) :
    QueriesPreKey P dig G H nu ns dest E seed' pk' z keySeeds' target ct' κ' w' Y fresh real := by
  subst sameSeeds sameKeys sameKeySeeds
  unfold QueriesPreKey at asks ⊢
  extract_lets ciphertexts sharedKeys at asks
  extract_lets ciphertexts' sharedKeys'
  have ciphertexts_eq : ciphertexts' = ciphertexts := funext fun s =>
    ite_congr rfl (fun own => (targets s own).1.symm) fun other => by rw [others s other]
  have sharedKeys_eq : sharedKeys' = sharedKeys := funext fun s =>
    ite_congr rfl (fun _ => rfl) fun other => by rw [others s other, ciphertexts_eq]
  rw [ciphertexts_eq, sharedKeys_eq]
  obtain ⟨q, queried, s, own, fields⟩ := asks
  exact ⟨q, queried, s, own, (targets s own).1 ▸ (targets s own).2 ▸ fields⟩

/-- The attacker makes at most `m` hash and decapsulation queries, however they are answered. -/
def MakesAtMost {C ι : Type} (E : CorruptingAttacker lm B C ι) (m : ℚ) : Prop :=
  ∀ ρ H D A G relabel input answer x memory table,
    (numQueries (runTree ρ H D A (queryTreeOf G relabel input answer E x memory) table).2 : ℚ) ≤ m

omit [P.RelabelPositions] in
theorem MakesAtMost.nonneg {C ι : Type} {E : CorruptingAttacker lm B C ι} {m : ℚ}
    (queries : MakesAtMost E m) : 0 ≤ m :=
  (Nat.cast_nonneg _).trans (queries id 0 0 0 0 0 0 0 0 (fun _ => []) fun _ _ => 0)

/-- She can only guess uniform pre-keys. A query guesses at one target, unless two salts collide. -/
theorem pr_asksForUniformPreKey_le {dig G nu ns dest}
    {E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S)} {seed pk z keySeeds target ct w Y}
    {m : ℚ} (queries : MakesAtMost E m) {ι : Fin N → Fin S} (hι : ∀ i j, ι i = ι j → i = j)
    (lists : ∀ s, target s ↔ ∃ j, ι j = s) (salt : Fin N → Fin 256 → Bit)
    (salts : ∀ j, (ct (ι j) ∘ inl) ∘ inl = salt j) :
    (Pr fun κ : Fin N → Bytes40 => QueriesPreKey P dig G H nu ns dest E seed pk z keySeeds target ct
        (extend ι κ fun _ _ => 0) w Y fresh real) ≤
      m * N / 2 ^ 320 * ind (¬ ∀ i j, salt i = salt j → i = j) + m / 2 ^ 320 := by
  have nonneg : (0 : ℚ) ≤
      (1 + N * ind (¬ ∀ i j, salt i = salt j → i = j)) * (Nat.card Bytes40 : ℚ)⁻¹ := by
    have := ind_nonneg (¬ ∀ i j, salt i = salt j → i = j)
    positivity
  refine le_trans (avg_le fun κ => ind_le fun ⟨q, queried, s, own, fields⟩ =>
    (queriedBefore_iff_exists _).2 ⟨q, queried, ?guesses⟩)
    (le_trans (pr_queriedBefore_le (GuessesPreKey · salt) nonneg (pr_guessesPreKey_le (σ := salt)) _)
      (le_trans (mul_le_mul_of_nonneg_right (queries _ _ _ _ _ _ _ _ _ _ _) nonneg) (le_of_eq ?total)))
  case guesses =>
    obtain ⟨j, rfl⟩ := (lists s).1 own
    exact ⟨j, (salts j).symm.trans fields.1, (extend_on hι _ κ j).symm.trans fields.2⟩
  case total =>
    rw [show (Nat.card Bytes40 : ℚ) = 2 ^ 320 from cast_card_bits 320]
    ring

end

/-! ## Fixing the other keys -/

section
omit [KeyLength]
variable (P n) {K : Type}

/-- The seeds of the matrices of the keys that grow from the key seeds `(a v, b v)`. -/
def seedsFrom (a b : K → Bytes40) (H : Hash lm) (v : K) : Bytes40 :=
  first40 (hashStream H 4 (n + 1) (a v) (zeroPad (b v)) 0)

/-- Their public keys. -/
def publicKeysFrom (φ : (Fin n → Block) → P.Sk) (a b : K → Bytes40) (H : Hash lm) (v : K) :
    P.Pk → Bit :=
  P.publicKey (P.matrix H (seedsFrom n a b H v))
    (φ fun j => hashStream H 4 (n + 1) (a v) (zeroPad (b v)) j.succ)

/-- The hash inputs from which the keys other than `u` get their matrices and their random bits. -/
def otherKeyInput (u : Fin U) (a b : Fin U → Bytes40) (H : Hash lm)
    (i : {v // v ≠ u} × (Fin P.matrixBlocks ⊕ Fin (n + 1))) : HashInput lm → Bit :=
  i.2.elim (fun j => Sum.elim (streamLabel 1 (P.blockNumber j) (seedsFrom n a b H i.1.1)) fun _ => 0)
    fun j : Fin (n + 1) => Sum.elim (streamLabel 4 j (a i.1.1)) (zeroPad (b i.1.1))

/-- The hash function `H`, with the values of `H₀` at these inputs. -/
def withOtherKeys (u : Fin U) (a b : Fin U → Bytes40) (H₀ H : Hash lm) : Hash lm :=
  replaceOn (fun q => ∃ i, otherKeyInput n P u a b H₀ i = q) H₀ H

/-- The strings `a₀`, with the string `a 0` of a game for a single key in the place `u`. -/
abbrev withOwnKey (u : Fin U) (a : Fin 1 → Bytes40) (a₀ : Fin U → Bytes40) : Fin U → Bytes40 :=
  extend (fun _ => u) a a₀

variable {P n} {u v : Fin U} {a₀ b₀ : Fin U → Bytes40} {a b : Fin 1 → Bytes40} {H₀ H : Hash lm}

theorem withOwnKey_self : withOwnKey u a a₀ u = a 0 :=
  extend_on (e := fun _ => u) (fun _ _ _ => Subsingleton.elim _ _) a₀ a 0

theorem withOwnKey_of_ne (other : v ≠ u) : withOwnKey u a a₀ v = a₀ v :=
  extend_off (fun _ => other.symm) _ _

theorem otherStream_withOtherKeys (other : v ≠ u) :
    hashStream (withOtherKeys n P u a₀ b₀ H₀ H) 4 (n + 1) (a₀ v) (zeroPad (b₀ v)) =
      hashStream H₀ 4 (n + 1) (a₀ v) (zeroPad (b₀ v)) :=
  funext fun j => ite_eq_left ⟨(⟨v, other⟩, inr j), rfl⟩

theorem otherMatrix_withOtherKeys (other : v ≠ u) :
    P.matrix (withOtherKeys n P u a₀ b₀ H₀ H) (seedsFrom n a₀ b₀ H₀ v) =
      P.matrix H₀ (seedsFrom n a₀ b₀ H₀ v) :=
  funext fun j => ite_eq_left ⟨(⟨v, other⟩, inl j), rfl⟩

theorem otherKeyInput_withOtherKeys :
    otherKeyInput n P u a₀ b₀ (withOtherKeys n P u a₀ b₀ H₀ H) = otherKeyInput n P u a₀ b₀ H₀ :=
  funext fun i => by simp only [otherKeyInput, seedsFrom, otherStream_withOtherKeys i.1.2]

/-- The chains and the sender's randomness have uses of their own. -/
theorem coins_withOtherKeys : P.coins (withOtherKeys n P u a₀ b₀ H₀ H) = P.coins H := by
  have same (use q) (sender : use = 5 ∨ use = 6) (has : HasUse use q) :
      withOtherKeys n P u a₀ b₀ H₀ H q = H q := by
    refine ite_eq_right ?_
    rintro ⟨⟨v, i | i⟩, rfl⟩
    · have := (hasUse_hashInput (d := 1) (v := fun _ => 0) (by omega)).1 has
      omega
    · have := (hasUse_hashInput (d := 4) (v := fun _ => 0) (by omega)).1 has
      omega
  funext seed x j
  rw [Encryption.coins, Encryption.coins, chainSum_congr_of_hasUse fun q => same 6 q (.inr rfl)]
  exact same 5 _ (.inl rfl) ((hasUse_hashInput (by decide)).2 rfl)

/-- To bound a mean, first fix the other keys, their hash values, and the messages that are not
targets. -/
theorem avg_le_of_otherKeys (P : Encryption lm) (n : ℕ) (u : Fin U) {ι : Fin N → Fin S}
    (hι : ∀ i j, ι i = ι j → i = j) {c : ℚ}
    (f : (a b : Fin U → Bytes40) → (Fin S → SaltAndMessage lm → Bit) → Hash lm → ℚ)
    (fixed : ∀ a₀ b₀ w₀ H₀, (avg fun a => avg fun b => avg fun w => avg fun H =>
      f (withOwnKey u a a₀) (withOwnKey u b b₀) (extend ι w w₀)
        (withOtherKeys n P u a₀ b₀ H₀ H)) ≤ c) :
    (avg fun a => avg fun b => avg fun w => avg fun H => f a b w H) ≤ c := by
  have single (i j : Fin 1) (_ : (fun _ => u) i = (fun _ => u) j) : i = j := Subsingleton.elim ..
  rw [avg_extend single]
  refine avg_le_const fun a₀ => ?_
  rw [avg_congr fun a => avg_extend single _, avg_comm]
  refine avg_le_const fun b₀ => ?_
  rw [avg_congr fun a => (avg_congr fun b => avg_extend hι _).trans (avg_comm _), avg_comm]
  refine avg_le_const fun w₀ => ?_
  have split := avg_replaceOn (fun H q => ∃ i, otherKeyInput n P u a₀ b₀ H i = q) fun H₀ H =>
    congrArg (fun (input : _ → HashInput lm → Bit) q => ∃ i, input i = q) otherKeyInput_withOtherKeys
  rw [avg_congr fun a => (avg_congr fun b =>
    (avg_congr fun w => split _).trans (avg_comm _)).trans (avg_comm _), avg_comm]
  exact avg_le_const (fixed a₀ b₀ w₀)

variable (sizes : CountersFit P) (hn : n + 1 < 2 ^ 56)
include sizes hn

/-- A stream keeps its values unless its seed is that of another key. -/
theorem withOtherKeys_streamLabel {use j : ℕ} {seed : Bytes40} (x : SaltAndMessage lm → Bit)
    (byte : use < 256) (block : j < 2 ^ 56)
    (notMatrix : use = 1 → ∀ v, v ≠ u → seedsFrom n a₀ b₀ H₀ v ≠ seed)
    (notKey : use = 4 → ∀ v, v ≠ u → a₀ v ≠ seed) :
    withOtherKeys n P u a₀ b₀ H₀ H (Sum.elim (streamLabel use j seed) x) =
      H (Sum.elim (streamLabel use j seed) x) := by
  refine ite_eq_right ?_
  rintro ⟨⟨v, i | i⟩, same⟩
  · obtain ⟨sameUse, -, sameSeed, -⟩ := streamInput_inj ⟨by decide, byte⟩ (sizes.matrix.1 i) block same
    exact notMatrix sameUse.symm _ v.2 sameSeed
  · obtain ⟨sameUse, -, sameSeed, -⟩ := streamInput_inj ⟨by decide, byte⟩ (i.2.trans hn) block same
    exact notKey sameUse.symm _ v.2 sameSeed

theorem masks_withOtherKeys : P.masks (withOtherKeys n P u a₀ b₀ H₀ H) = P.masks H :=
  funext fun _ => funext fun j =>
    withOtherKeys_streamLabel (use := 2) sizes hn _ (by decide) (j.2.trans sizes.streams.1) nofun nofun

variable (distinct : ∀ v v', withOwnKey u a a₀ v = withOwnKey u a a₀ v' → v = v')
include distinct

theorem ownStream_withOtherKeys :
    hashStream (withOtherKeys n P u a₀ b₀ H₀ H) 4 (n + 1) (a 0) (zeroPad (b 0)) =
      hashStream H 4 (n + 1) (a 0) (zeroPad (b 0)) :=
  funext fun j => withOtherKeys_streamLabel (use := 4) sizes hn _ (by decide) (j.2.trans hn) nofun
    fun _ v other same => other (distinct _ _ (by rw [withOwnKey_of_ne other, withOwnKey_self, same]))

/-- If no key seeds collide, the key `u` gets its seed from `H`, and the others from `H₀`. -/
theorem seedsFrom_withOtherKeys :
    seedsFrom n (withOwnKey u a a₀) (withOwnKey u b b₀) (withOtherKeys n P u a₀ b₀ H₀ H) =
      update (seedsFrom n a₀ b₀ H₀) u (seedsFrom n a b H 0) := by
  refine Function.eq_update_iff.2 ⟨?_, fun v other => ?_⟩
  · simp only [seedsFrom, withOwnKey_self, ownStream_withOtherKeys sizes hn distinct]
  · simp only [seedsFrom, withOwnKey_of_ne other, otherStream_withOtherKeys other]

variable (distinctSeeds : Function.Injective
  (seedsFrom n (withOwnKey u a a₀) (withOwnKey u b b₀) (withOtherKeys n P u a₀ b₀ H₀ H)))
include distinctSeeds

theorem ownMatrix_withOtherKeys : P.matrix (withOtherKeys n P u a₀ b₀ H₀ H) (seedsFrom n a b H 0) =
    P.matrix H (seedsFrom n a b H 0) := by
  rw [seedsFrom_withOtherKeys sizes hn distinct] at distinctSeeds
  exact funext fun j => withOtherKeys_streamLabel (use := 1) sizes hn _ (by decide) (sizes.matrix.1 j)
    (fun _ v other same =>
      other (distinctSeeds (by rwa [Function.update_of_ne other, Function.update_self]))) nofun

/-- If no seeds of matrices collide either, the same holds for the public keys. -/
theorem publicKeysFrom_withOtherKeys (φ : (Fin n → Block) → P.Sk) :
    publicKeysFrom n P φ (withOwnKey u a a₀) (withOwnKey u b b₀) (withOtherKeys n P u a₀ b₀ H₀ H) =
      update (publicKeysFrom n P φ a₀ b₀ H₀) u (publicKeysFrom n P φ a b H 0) := by
  refine Function.eq_update_iff.2 ⟨?_, fun v other => ?_⟩ <;>
    simp only [publicKeysFrom, seedsFrom_withOtherKeys sizes hn distinct]
  · simp only [Function.update_self, withOwnKey_self, ownStream_withOtherKeys sizes hn distinct,
      ownMatrix_withOtherKeys sizes hn distinct distinctSeeds]
  · simp only [Function.update_of_ne other, withOwnKey_of_ne other, otherStream_withOtherKeys other,
      otherMatrix_withOtherKeys other]

end

/-! ## The eavesdropper on one key -/

/-- What an eavesdropper sees: the key that grows from `(a 0, b 0)`, the ciphertexts for the salts and
messages `w`, and the strings `κ`, which may be their pre-keys. -/
def oneKeyView (P : Encryption lm) (φ : (Fin n → Block) → P.Sk) (a b : Fin 1 → Bytes40)
    (w : Fin N → SaltAndMessage lm → Bit) (H : Hash lm) (κ : Fin N → Bytes40) : P.InnerInput 1 N → Bit :=
  Sum.elim (fun (v, i) => Sum.elim (seedsFrom n a b H v) (publicKeysFrom n P φ a b H v) i)
    fun (j, i) => Sum.elim (P.encryptWith H (seedsFrom n a b H 0) (publicKeysFrom n P φ a b H 0)
      (P.coins H (seedsFrom n a b H 0) (w j)) (w j)) (κ j) i

/-- The mean of a function of the hash function and this view, for real or for uniform pre-keys. -/
def oneKeyMean (P : Encryption lm) (φ : (Fin n → Block) → P.Sk) (real : Prop)
    (f : Hash lm × (P.InnerInput 1 N → Bit) → ℚ) : ℚ :=
  avg fun a => avg fun b => avg fun w => avg fun κ : Fin N → Bytes40 => avg fun H =>
    f (H, oneKeyView P φ a b w H fun j =>
      if real then first40 (P.coins H (seedsFrom n a b H 0) (w j) 0) else κ j)

/-- The attacker has cost at most `T`, and the prices of her queries cover the work of answering them. -/
structure PaysForQueries (P : Encryption lm) (dig : LongHash B → P.Digest)
    (E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S)) (h h' c e d T : ℕ) : Prop where
  hash : 2 ^ 14 ≤ h
  longHash : 2 * Nat.card B + 2 ^ 12 ≤ h'
  encryption : P.EncryptionCost (h + 2 ^ 13) c
  digest : P.OracleDigestCost (fun _ G => G) dig h' e
  decapsulation : c + e + Nat.card P.Pk + 3 * Nat.card P.Ciphertext + 3 * (h + 2 ^ 13) ≤ d
  total : E.cost (h + 2 ^ 13) h' d ≤ T

/-- The eavesdropper runs the attacker, makes the other ciphertexts, and writes down the other keys. -/
def eavesdropperCost (P : Encryption lm) (n U S T h d : ℕ) : ℕ :=
  T + S * (d + P.chainLength * (h + 2 ^ 13)) +
    U * (Nat.card P.Pk + 2 ^ 11 + (P.matrixBlocks + (n + 1)) * 2306) + 4

/-- No eavesdropper of the given cost, on one key and `N` ciphertexts, has an advantage above `β` in
telling the pre-keys from uniform strings. -/
def EavesdroppersGainAtMost (P : Encryption lm) (φ : (Fin n → Block) → P.Sk) (N h cost : ℕ) (β : ℚ) :
    Prop :=
  ∀ M : InnerAttacker lm Empty P.Ciphertext (P.InnerInput 1 N), M.cost h 0 ≤ cost →
    P.innerGameProb φ (fun _ => 0) Empty.elim M True - P.innerGameProb φ (fun _ => 0) Empty.elim M False ≤ β

section
variable {p : ℕ} (X : FixedDraws (pad P p).withLongTag B n U S) (u : Fin U) (ι : Fin N → Fin S)
  (H₀ : Hash lm) (real : Prop) (fresh Y : Fin S → SharedKey)

/-- The eavesdropper puts the key of its view in the place `u` and the ciphertexts in the places `ι`,
and takes everything else from `X` and `H₀`. It accepts if she asks for one of the given pre-keys. -/
def FixedDraws.EavesdropperAccepts (H : Hash lm) (given : P.withLongTag.InnerInput 1 N → Bit) : Prop :=
  QueriesPreKey (pad P p).withLongTag X.dig X.G (withOtherKeys n P.withLongTag u X.a X.b H₀ H)
    X.nu X.ns X.dest X.E
    (update (seedsFrom n X.a X.b H₀) u fun i => given (inl (0, inl i)))
    (update (publicKeysFrom n P.withLongTag X.φ X.a X.b H₀) u fun i => given (inl (0, inr i)))
    X.z (update X.keySeed u fun _ => 0) (X.IsTargetOf u)
    (extend ι (fun j => Cca.appendZeros p fun i => given (inr (j, inl i))) fun _ _ => 0)
    (extend ι (fun j i => given (inr (j, inr i))) fun _ _ => 0) X.w Y fresh real

variable {X u ι H₀ real fresh Y} (hι : ∀ i j, ι i = ι j → i = j)
  (lists : ∀ s, X.IsTargetOf u s ↔ ∃ j, ι j = s)
  {a b : Fin 1 → Bytes40} {w : Fin N → SaltAndMessage lm → Bit} {H : Hash lm}
include hι lists

/-- With the real pre-keys, the eavesdropper accepts whenever she finds one. -/
theorem eavesdropperAccepts_of_findsPreKey (sizes : CountersFit P.withLongTag) (hn : n + 1 < 2 ^ 56)
    (distinct : ∀ v v', withOwnKey u a X.a v = withOwnKey u a X.a v' → v = v')
    (found : FixedDraws.FindsPreKey (P := (pad P p).withLongTag)
      ⟨X.φ, X.dig, X.G, X.nu, X.ns, X.dest, X.can, X.E, withOwnKey u a X.a, withOwnKey u b X.b, X.z,
        extend ι w X.w⟩ u (withOtherKeys n P.withLongTag u X.a X.b H₀ H) real fresh Y) :
    X.EavesdropperAccepts u ι H₀ real fresh Y H (oneKeyView P.withLongTag X.φ a b w H fun j =>
      first40 (P.withLongTag.coins H (seedsFrom n a b H 0) (w j) 0)) := by
  obtain ⟨distinctSeeds, asks⟩ := found
  have sameSeeds := seedsFrom_withOtherKeys (b := b) (b₀ := X.b) (H₀ := H₀) (H := H) sizes hn distinct
  have sameKeys := publicKeysFrom_withOtherKeys sizes hn distinct distinctSeeds X.φ
  refine asksForPreKey_congr asks sameSeeds sameKeys ?_ (fun s own => ?_) fun s other =>
    extend_off (fun j same => other ((lists s).2 ⟨j, same⟩)) _ _
  · refine Function.eq_update_iff.2 ⟨Function.update_self .., fun v other => ?_⟩
    rw [Function.update_of_ne other]
    exact congrArg₂ Sum.elim (withOwnKey_of_ne other) (withOwnKey_of_ne other)
  · -- Encrypting a target reads none of the hash values of the other keys.
    obtain ⟨j, rfl⟩ := (lists s).1 own
    let H' := withOtherKeys n P.withLongTag u X.a X.b H₀ H
    have encrypts {seed pk x} (hseed : seed = seedsFrom n a b H 0)
        (hpk : pk = publicKeysFrom n P.withLongTag X.φ a b H 0) (hx : x = w j) :
        P.withLongTag.encryptWith H' seed pk (P.withLongTag.coins H' seed x) x =
          P.withLongTag.encryptWith H (seedsFrom n a b H 0)
            (publicKeysFrom n P.withLongTag X.φ a b H 0)
            (P.withLongTag.coins H (seedsFrom n a b H 0) (w j)) (w j) ∧
        first40 (P.withLongTag.coins H' seed x 0) =
          first40 (P.withLongTag.coins H (seedsFrom n a b H 0) (w j) 0) := by
      subst hseed hpk hx
      simp only [H', Encryption.encryptWith, coins_withOtherKeys, masks_withOtherKeys sizes hn,
        ownMatrix_withOtherKeys (b := b) (b₀ := X.b) (H₀ := H₀) (H := H) sizes hn distinct
          distinctSeeds, and_self]
    have recipient {α : Type} {f g : Fin U → α} {y : α} (h : f = update g u y) : f (X.dest (ι j)) = y := by
      rw [h, show X.dest (ι j) = u from own.2, Function.update_self]
    obtain ⟨ciphertext, preKey⟩ := encrypts (recipient sameSeeds) (recipient sameKeys)
      (extend_on hι X.w w j)
    refine ⟨Eq.trans ?_ (extend_on hι _ _ j).symm, Eq.trans ?_ (extend_on hι _ _ j).symm⟩
    exacts [congrArg (Cca.appendZeros p) ciphertext, preKey]

/-- With uniform strings in their place, it almost never accepts. -/
theorem pr_eavesdropperAccepts_le {m : ℚ} (queries : MakesAtMost X.E m) :
    (Pr fun κ => X.EavesdropperAccepts u ι H₀ real fresh Y H (oneKeyView P.withLongTag X.φ a b w H κ)) ≤
      m * N / 2 ^ 320 * ind (¬ ∀ i j, w i ∘ inl = w j ∘ inl → i = j) + m / 2 ^ 320 := by
  let given := oneKeyView P.withLongTag X.φ a b w H 0
  exact pr_asksForUniformPreKey_le (P := (pad P p).withLongTag)
    (seed := update (seedsFrom n X.a X.b H₀) u fun i => given (inl (0, inl i)))
    (pk := update (publicKeysFrom n P.withLongTag X.φ X.a X.b H₀) u fun i => given (inl (0, inr i)))
    (ct := extend ι (fun j => Cca.appendZeros p fun i => given (inr (j, inl i))) fun _ _ => 0)
    queries hι lists (w · ∘ inl) fun j => by rw [extend_on hι]; rfl

end

/-- **Pre-keys are rarely found.** Let `ι` list the `N` targets of `u`, and let the attacker make at most
`m` queries. She finds one of their pre-keys with probability at most the advantage `β` of an
eavesdropper, plus that of guessing one. -/
theorem pr_findsPreKey_le (simulation : SimulatorExists) {p h h' c e d T : ℕ} {m β : ℚ}
    [Fintype B] [Fintype P.Pk] [Fintype P.Ct] (sizes : CountersFit P.withLongTag) (hn : n + 1 < 2 ^ 56)
    (short : lm ≤ 320) {φ : (Fin n → Block) → P.Sk} {dig : LongHash B → (pad P p).withLongTag.Digest}
    {nu : Fin U → Name} {ns : Fin S → Name} (keyNames : ∀ u u', nu u = nu u' → u = u')
    (names : ∀ s s', ns s = ns s' → s = s') {dest : Fin S → Fin U} {can : Fin S → Prop}
    {E : CorruptingAttacker lm B (pad P p).withLongTag.Ciphertext ((pad P p).withLongTag.PublicData U S)}
    (pays : PaysForQueries (pad P p).withLongTag dig E h h' c e d T) (queries : MakesAtMost E m)
    {u : Fin U} {ι : Fin N → Fin S} (hι : ∀ i j, ι i = ι j → i = j)
    (lists : ∀ s, can s ∧ dest s = u ↔ ∃ j, ι j = s)
    (passive : EavesdroppersGainAtMost P.withLongTag φ N h (eavesdropperCost P n U S T h d) β)
    (z fresh Y real) :
    (avg fun a => avg fun b => avg fun w => avg fun H => avg fun G =>
      ind ((∀ u u', a u = a u' → u = u') ∧ FixedDraws.FindsPreKey (P := (pad P p).withLongTag)
        ⟨φ, dig G, G, nu, ns, dest, can, E, a, b, z, w⟩ u H real fresh Y)) ≤
      β + m * (1 + N * (N * N) / 2 ^ 256) / 2 ^ 320 := by
  have : Fintype (pad P p).withLongTag.Ct := inferInstanceAs (Fintype (_ ⊕ _ ⊕ _))
  have : Fintype (pad P p).withLongTag.Pk := inferInstanceAs (Fintype P.Pk)
  refine avg_le_of_otherKeys P.withLongTag n u hι _ fun a₀ b₀ w₀ H₀ => ?_
  let X (G) : FixedDraws (pad P p).withLongTag B n U S := ⟨φ, dig G, G, nu, ns, dest, can, E, a₀, b₀, z, w₀⟩
  let accepts (x : Hash lm × (P.withLongTag.InnerInput 1 N → Bit)) : ℚ :=
    avg fun G => ind ((X G).EavesdropperAccepts u ι H₀ real fresh Y x.1 x.2)
  let mean := oneKeyMean (N := N) P.withLongTag φ
  -- The eavesdropper is a program, so its advantage is at most β.
  have advantage : mean True accepts - mean False accepts ≤ β := by
    have linear : CommutesWithMeans fun f => mean True f - mean False f := fun f => by
      rw [avg_sub]
      exact congr (congrArg _ (avg_comm_sixth _)) (avg_comm_sixth _)
    have ownKey {Z J : Type} {W : Wires Z} {f : Fin U → J → Bit} {g : Z → J → Bit} (has : HasV W g) :
        HasM W fun x => update f u (g x) := fun v i => by
      simp only [Function.update_apply]
      split
      exacts [has i, .const _]
    have targets {Z J : Type} {W : Wires Z} {g : Z → Fin N → J → Bit} (has : ∀ j, HasV W (g · j)) :
        HasM W fun x => extend ι (g x) fun _ _ => 0 := fun s i => by
      simp only [Function.extend]
      split
      exacts [has _ i, .const _]
    obtain ⟨M, cost, simulates⟩ := Attains.exists_attacker (simulation lm U S h h' c e d T
      (Hash lm × (P.withLongTag.InnerInput 1 N → Bit)) B _ P.withLongTag.Ciphertext (pad P p).withLongTag dig _
      (fun x => x.1) (vec fun x => x.2) nu ns dest E (otherKeyInput n P.withLongTag u a₀ b₀ H₀) H₀
      (fun x => update (seedsFrom n a₀ b₀ H₀) u fun i => x.2 (inl (0, inl i)))
      (fun x => update (publicKeysFrom n P.withLongTag φ a₀ b₀ H₀) u fun i => x.2 (inl (0, inr i)))
      (fun x => extend ι (fun j => Cca.appendZeros p fun i => x.2 (inr (j, inl i))) fun _ _ => 0)
      (fun x => extend ι (fun j i => x.2 (inr (j, inr i))) fun _ _ => 0)
      z (update (fun v => Sum.elim (a₀ v) (b₀ v)) u fun _ => 0) (fun s => can s ∧ dest s = u)
      w₀ Y fresh real short linear keyNames names
      (ownKey fun _ => .inl ⟨_, rfl⟩) (ownKey fun _ => .inl ⟨_, rfl⟩)
      (targets fun j => Cca.hasV_appendZeros fun i => .inl ⟨inr (j, inl i), rfl⟩)
      (targets fun _ _ => .inl ⟨_, rfl⟩)
      pays.hash pays.longHash pays.encryption pays.digest pays.decapsulation pays.total)
    have game (real) : P.withLongTag.innerGameProb φ (fun _ => 0) Empty.elim M real =
        mean real fun x => ind (M.run x.1 (fun k => k.elim) x.2 (fun _ => []) = 1) :=
      avg_congr fun a => avg_congr fun b => avg_congr fun w => avg_congr fun κ => avg_congr fun H =>
        congrArg (fun D => ind (M.run H D _ _ = 1)) (funext nofun)
    have small := passive M <| cost.trans <| by
      have otherKeys := Nat.mul_le_mul_right ((P.matrixBlocks + (n + 1)) * 2306)
        ((Finite.card_subtype_le (· ≠ u)).trans (Nat.card_fin U).le)
      rw [Nat.card_prod, Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.mul_assoc]
      change T + S * (d + P.chainLength * _) + U * (Nat.card P.Pk + _) +
        _ * ((P.matrixBlocks + _) * _) + 4 ≤ _
      unfold eavesdropperCost
      linarith only [otherKeys]
    rw [game, game] at small
    exact le_trans simulates small
  -- It rarely accepts uniform strings, since the salts rarely collide.
  have uniform : mean False accepts ≤ m * (1 + N * (N * N) / 2 ^ 256) / 2 ^ 320 := by
    simp only [mean, oneKeyMean, ite_false]
    refine avg_le_const fun a => avg_le_const fun b => le_trans (Basic.avg_le_mul_avg_add
      (y := fun w : Fin N → SaltAndMessage lm → Bit => ind (¬ ∀ i j, w i ∘ inl = w j ∘ inl → i = j))
      (p := m * N / 2 ^ 320) (q := m / 2 ^ 320) fun w => ?_) ?_
    · rw [avg_comm]
      refine avg_le_const fun H => (avg_comm _).trans_le (avg_le_const fun G => ?_)
      exact pr_eavesdropperAccepts_le (X := X G) (H := H) hι lists queries
    · have salts := Pr_collision_le (S := N)
        (unif_restrict (X := Bit) (e := (inl : Fin 256 → SaltAndMessage lm)) fun _ _ => inl.inj)
      have := queries.nonneg
      rw [cast_card_bits] at salts
      exact (add_le_add (mul_le_mul_of_nonneg_left salts (by positivity)) le_rfl).trans_eq (by ring)
  -- It accepts the real pre-keys whenever she finds one.
  refine le_trans (b := mean True accepts) ?_ (by linarith only [advantage, uniform])
  simp only [mean, oneKeyMean, ite_true, avg_const]
  exact avg_le fun a => avg_le fun b => avg_le fun w => avg_le fun H => avg_le fun G =>
    ind_le fun ⟨distinct, found⟩ =>
      eavesdropperAccepts_of_findsPreKey (X := X G) (H := H) hι lists sizes hn distinct found

end ShannonKEM.Transform.Corruptions
