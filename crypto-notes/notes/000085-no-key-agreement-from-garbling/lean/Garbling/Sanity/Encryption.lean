import Garbling.Corollaries.Usual

/-!
# Constructions can exist

The separations say that a type is empty, so one should check that it is not empty for a silly reason. With the same
definitions of a construction, public-key encryption does give key agreement, by the usual protocol and reduction.
-/

noncomputable section
namespace Garbling.Sanity
open Cryptography Classical Filter

inductive EncryptionCall
  | publicKey (κ : ℕ) (secret : List Bool)
  | encrypt (κ : ℕ) (key message coins : List Bool)
  | decrypt (κ : ℕ) (secret ciphertext : List Bool)

/-- A random message of `n` bits, and a public key followed by an encryption of that message. -/
def encrypted (P : EncryptionCall → List Bool) (κ n : ℕ) : Law (List Bool × List Bool) :=
  (randomString κ).bind fun secret => (randomString n).bind fun m => (randomString κ).map fun coins =>
    (m, P (.publicKey κ secret) ++ P (.encrypt κ (P (.publicKey κ secret)) m coins))

/-- Public keys have `κ` bits, and messages of `n` bits are decrypted correctly. -/
def Decrypts (P : EncryptionCall → List Bool) (κ n : ℕ) : Prop :=
  ∀ secret, (P (.publicKey κ secret)).length = κ ∧
    ∀ m coins, m.length = n → P (.decrypt κ secret (P (.encrypt κ (P (.publicKey κ secret)) m coins))) = m

/-- Encryption of one bit, with public keys of `κ` bits. The adversary has to tell the encrypted bit from a fresh
one. -/
def encryption : Primitive where
  Call := EncryptionCall
  cost
    | .publicKey κ _ | .encrypt κ _ _ _ | .decrypt κ _ _ => κ
  Correct P := ∀ κ, Decrypts P κ 1
  Game := ℕ
  parameter κ := κ
  size κ := κ
  advantage P D κ := distinguishing D ((encrypted P κ 1).map fun (m, seen) => m ++ seen)
    ((encrypted P κ 1).bind fun (_, seen) => (randomString 1).map fun fresh => fresh ++ seen)

/-- Alice sends a public key. Bob's secret is their key followed by the coins with which he encrypts it. -/
def keyTransport (κ n : ℕ) : StringProtocol EncryptionCall where
  secretA := randomString κ
  secretB := (randomString n).bind fun m => (randomString κ).map fun coins => m ++ coins
  messages := 2
  sayA secret _ := .query (.publicKey κ secret)
  sayB b tr := .query (.encrypt κ (tr.getD 0 []) (b.take n) (b.drop n))
  keyA secret tr := .query (.decrypt κ secret (tr.getD 1 []))
  keyB b _ := .ret (b.take n)

theorem keyTransport_cost (κ n : ℕ) : ProtocolCost (keyTransport κ n) encryption.cost (3 * κ) := by
  intro O a _ b _
  have sum (l : List EncryptionCall) (h : ∀ q ∈ l, encryption.cost q = κ) :
      ∑ q ∈ l.toFinset, encryption.cost q ≤ l.length * κ := by
    rw [Finset.sum_congr rfl fun q mem => h q (List.mem_toFinset.1 mem), Finset.sum_const]
    exact Nat.mul_le_mul_right _ (List.toFinset_card_le l)
  let call : EncryptionCall := .encrypt κ (O (.publicKey κ a)) (b.take n) (b.drop n)
  exact (Nat.add_le_add (sum [.publicKey κ a, .decrypt κ a (O call)] (by simp [encryption]))
    (sum [call] (by simp [call, encryption]))).trans (show 2 * κ + 1 * κ ≤ _ by omega)

/-- Both keys are the encrypted message, and the transcript is what the adversary of the game sees. -/
theorem execution_keyTransport {P : EncryptionCall → List Bool} {κ n : ℕ} (correct : Decrypts P κ n) :
    execution (keyTransport κ n) P = (encrypted P κ n).map fun (m, seen) => ([seen.take κ, seen.drop κ], m, m) := by
  refine Law.ext' fun φ => (randomString κ).ex_congr fun secret => (unif (Word n)).ex_congr fun w =>
    (randomString κ).ex_congr fun coins => congrArg φ ?_
  obtain ⟨length, decrypts⟩ := correct secret
  have bit : (List.ofFn w).length = n := List.length_ofFn
  beta_reduce
  generalize List.ofFn w = m at bit ⊢
  let key := P (.publicKey κ secret)
  let ciphertext := P (.encrypt κ key ((m ++ coins).take n) ((m ++ coins).drop n))
  show ([key, ciphertext], P (.decrypt κ secret ciphertext), (m ++ coins).take n) = _
  simp only [key, ciphertext, List.take_left' bit, List.drop_left' bit, List.take_left' length, List.drop_left' length,
    decrypts m coins bit]

/-- How the reduction reads its challenge as a transcript and a candidate for the key. -/
def readChallenge (κ : ℕ) (c : List Bool) : List (List Bool) × List Bool :=
  ([(c.drop 1).take κ, (c.drop 1).drop κ], c.take 1)

theorem advantage_eq {P : EncryptionCall → List Bool} (correct : encryption.Correct P) (κ : ℕ) (D) :
    encryption.advantage P (fun c => .pure (D (readChallenge κ c))) κ =
      |keyAdvantage (execution (keyTransport κ 1) P) 1 D| := by
  have read (w : Word 1) (seen) :
      readChallenge κ (List.ofFn w ++ seen) = ([seen.take κ, seen.drop κ], List.ofFn w) := by
    rw [readChallenge, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  rw [execution_keyTransport (correct _)]
  show distinguishing _ _ _ = _
  simp only [distinguishing, keyAdvantage, encrypted, randomString, law, Law.bind_pure_comp, Law.mass_map, Law.pr_bind,
    Law.pr_map, Law.ex_bind, Law.ex_map, read]

/-- The usual protocol and reduction. -/
def fromEncryption : UsualConstruction encryption := by
  refine {
    degree := 2
    protocol := (keyTransport · 1)
    protocol_cost := fun κ O a ha b hb => (keyTransport_cost κ 1 O a ha b hb).trans
      (by rw [show (κ + 2) ^ 2 = κ ^ 2 + 4 * κ + 4 by ring]; omega)
    messages_le := fun κ => le_trans (Nat.le_add_left 2 κ) (Nat.le_self_pow (by omega) _)
    keyLength := fun _ => 1
    agree := fun (P : EncryptionCall → List Bool) correct => .of_forall fun κ => ?_
    reduction := fun (κ : ℕ) _ challenge => .pure (.query (.inr (κ, readChallenge κ challenge)))
    reduction_cost := fun (κ : ℕ) advice challenge alg mem => ?_
    secure := fun (P : EncryptionCall → List Bool) correct D noticeable => ?_ }
  · have always : ((execution (keyTransport κ 1) P).pr fun (_, kA, kB) => kA = kB) = 1 := by
      rw [execution_keyTransport (correct _), Law.pr_map]; exact Law.pr_eq_one _ fun _ => rfl
    have : 1 / (κ + 2 : ℝ) ^ 2 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by nlinarith [κ.cast_nonneg (α := ℝ)])
    exact le_trans (by linarith) always.ge
  · obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ mem)
    exact QueryAlg.costsAtMost_query.2
      (le_trans (show κ ≤ κ + advice.length + 2 by omega) (Nat.le_self_pow (by omega) _))
  · obtain ⟨c, often⟩ := not_forall.1 (mt negligible_def.2 noticeable)
    refine ⟨c + 1, ((not_eventually.1 often).and_eventually (eventually_ge_atTop 1)).mono fun κ ⟨large, pos⟩ =>
      ⟨κ, [], rfl, Nat.le_self_pow (by omega) κ, le_trans ?_ (advantage_eq correct κ fun seen => D (κ, seen)).ge⟩⟩
    have one : (1 : ℝ) ≤ κ := by exact_mod_cast pos
    exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one c.le_succ)).trans (not_le.1 large).le

/-- Public-key encryption gives key agreement in a fully black-box way, in both senses. -/
theorem construction_from_encryption :
    Nonempty (UsualConstruction encryption) ∧ Nonempty (Construction encryption) :=
  ⟨⟨fromEncryption⟩, ⟨fromEncryption.toConstruction⟩⟩

/-- Encryption of `κ` bits. The adversary has to find the message. -/
def oneWayEncryption : Primitive :=
  { encryption with
    Correct P := ∀ κ, Decrypts P κ κ
    advantage P D κ := (encrypted P κ κ).ex fun (m, seen) => (D seen).mass m }

/-- It gives keys that cannot be predicted. -/
theorem construction_from_oneWayEncryption : ∃ C : UnpredictableConstruction oneWayEncryption,
    ∀ (κ : ℕ) advice seen, C.reduction κ advice seen = .pure (.query (.inr (κ, [seen.take κ, seen.drop κ]))) := by
  refine ⟨{
    degree := 2
    protocol := fun κ => keyTransport κ κ
    protocol_cost := fun κ O a ha b hb => (keyTransport_cost κ κ O a ha b hb).trans
      (by rw [show (κ + 2) ^ 2 = κ ^ 2 + 4 * κ + 4 by ring]; omega)
    messages_le := fun κ => le_trans (Nat.le_add_left 2 κ) (Nat.le_self_pow (by omega) _)
    agree := fun (P : EncryptionCall → List Bool) correct => .of_forall fun κ => ?_
    reduction := fun (κ : ℕ) _ seen => .pure (.query (.inr (κ, [seen.take κ, seen.drop κ])))
    reduction_cost := fun (κ : ℕ) advice challenge alg mem => ?_
    secure := fun (P : EncryptionCall → List Bool) correct eve noticeable => ?_ }, fun _ _ _ => rfl⟩
  · have always : ((execution (keyTransport κ κ) P).pr fun (_, kA, kB) => kA = kB) = 1 := by
      rw [execution_keyTransport (correct _), Law.pr_map]; exact Law.pr_eq_one _ fun _ => rfl
    have : 1 / (κ + 2 : ℝ) ^ 2 ≤ 1 / 1 := one_div_le_one_div_of_le one_pos (by nlinarith [κ.cast_nonneg (α := ℝ)])
    exact le_trans (by linarith) always.ge
  · obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ mem)
    exact QueryAlg.costsAtMost_query.2
      (le_trans (show κ ≤ κ + advice.length + 2 by omega) (Nat.le_self_pow (by omega) _))
  · obtain ⟨c, often⟩ := not_forall.1 (mt negligible_def.2 noticeable)
    refine ⟨c + 1, ((not_eventually.1 often).and_eventually (eventually_ge_atTop 1)).mono fun κ ⟨large, pos⟩ =>
      ⟨κ, [], rfl, Nat.le_self_pow (by omega) κ, ?_⟩⟩
    have one : (1 : ℝ) ≤ κ := by exact_mod_cast pos
    rw [abs_of_nonneg (Law.pr_nonneg _ _)] at large
    refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one c.le_succ)).trans
      ((not_le.1 large).le.trans_eq ?_)
    exact congrArg (Law.pr · fun (tr, _, kB) => eve κ tr = kB) (execution_keyTransport (correct κ))

/-- Encryption that leaves the message as it is. -/
def transparent : EncryptionCall → List Bool
  | .publicKey κ _ => List.replicate κ false
  | .encrypt _ _ message _ => message
  | .decrypt _ _ ciphertext => ciphertext

/-- The promise of this construction has content. There is a correct implementation with an eavesdropper who finds the
key, and the reduction breaks no implementation if the eavesdropper is silent. -/
theorem construction_has_content : ∃ C : Construction encryption,
    (∃ (P : EncryptionCall → List Bool) (eve : ℕ → List (List Bool) → List Bool),
      encryption.Correct P ∧ ∀ κ, FindsKey (execution (C.protocol κ) P) (eve κ) 0) ∧
    ∀ P, encryption.Correct P → ¬encryption.BrokenBy P fun game advice challenge =>
      (C.reduction game advice challenge).map (·.run (Sum.elim P fun _ => [])) := by
  refine ⟨fromEncryption.toConstruction, ⟨transparent, fun _ tr => tr.getD 1 [], ?_, fun κ => ?_⟩, ?_⟩
  · exact fun κ secret => ⟨List.length_replicate, fun _ _ _ => rfl⟩
  · exact (sub_zero _).trans_le ((Law.pr_le_one _ _).trans (Law.pr_eq_one_iff.2 fun o mem => by
      obtain ⟨a, -, mem⟩ := Law.mem_support_bind.1 mem
      obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 mem
      rfl).ge)
  · rintro (P : EncryptionCall → List Bool) correct ⟨c, often⟩
    obtain ⟨κ, ⟨game : ℕ, advice, same, -, wins⟩, pos⟩ := (often.and_eventually (eventually_gt_atTop 0)).exists
    have zero : keyAdvantage (execution (keyTransport game 1) P) 1 (fun seen => [[] == seen.2]) = 0 := by
      rw [execution_keyTransport (correct _)]
      have never (w : Word 1) : ([[] == List.ofFn w] = [true]) = False := by simp [List.ofFn_succ]
      have impossible {α : Type} (μ : Law α) : (μ.pr fun _ => False) = 0 := μ.pr_eq_zero fun _ => id
      simp only [keyAdvantage, encrypted, randomString, law, Law.pr_bind, Law.pr_map, Law.ex_bind, Law.ex_map, never,
        impossible, Law.ex_const, sub_zero]
    have none := wins.trans_eq (advantage_eq correct game fun seen => [[] == seen.2])
    rw [zero, abs_zero] at none
    exact absurd none (not_le.2 (by positivity))

/-- If a primitive has no construction, then each algorithm of polynomial cost fails against some correct
implementation. So the output lengths in the separations leave room for schemes that are correct and hard to break. -/
theorem secure_implementation_of_no_construction {X : Primitive} (none : IsEmpty (Construction X)) {d : ℕ}
    (B : X.Game → List Bool → List Bool → Law (QueryAlg X.Call (List Bool) (List Bool)))
    (cost : ∀ game advice challenge, ∀ alg ∈ (B game advice challenge).support,
      alg.CostsAtMost X.cost ((X.size game + advice.length + 2) ^ d)) :
    ∃ P, X.Correct P ∧ ¬X.BrokenBy P fun game advice challenge => (B game advice challenge).map (·.run P) := by
  by_contra! broken
  refine none.false {
    degree := d
    protocol := fun _ => ⟨.pure [], .pure [], 0, fun _ _ => .ret [], fun _ _ => .ret [], fun _ _ => .ret [],
      fun _ _ => .ret []⟩
    protocol_cost := fun _ _ _ _ _ _ => by simp [OracleProtocol.askedA, OracleProtocol.askedB]
    messages_le := fun _ => Nat.zero_le _
    reduction := fun game advice challenge =>
      (B game advice challenge).map (QueryAlg.subst fun call => .query (.inl call))
    reduction_cost := fun game advice challenge _ mem => ?_
    secure := fun P correct eve _ => ?_ }
  · obtain ⟨alg, possible, rfl⟩ := Law.mem_support_map.1 mem
    exact (cost _ _ _ alg possible).subst fun _ => QueryAlg.costsAtMost_query.2 le_rfl
  · simpa only [Law.map_map, QueryAlg.run_subst, QueryAlg.run_query, Sum.elim_inl] using broken P correct

end Garbling.Sanity
