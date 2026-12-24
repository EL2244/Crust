import EquivalenceEncryption.Checks.Attackers
import EquivalenceEncryption.Checks.Strings

/-! # Our notion of security gives the library's

A scheme that is correct and secure against classical attackers with advice shows that public-key encryption exists in the library's
sense. Restrict it to messages of one bit, and pad its public keys and ciphertexts to a fixed length. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Shared Filter

section OneLength
variable {PK SK C : Type} [Coded PK] [Coded C] {ℓ : ℕ} {E : Encryption PK SK (List Bool) C} {E' : Encryption (Str ℓ) SK F2 (Str ℓ)}

/-- `E'` is `E` for one bit, with padded public keys and ciphertexts. -/
structure IsPadded (E' : Encryption (Str ℓ) SK F2 (Str ℓ)) (E : Encryption PK SK (List Bool) C) : Prop where
  gen : E'.gen = E.gen.map fun key => (pad ℓ (enc key.1), key.2)
  encrypt : ∀ key ∈ E.gen.support, ∀ b, E'.enc (pad ℓ (enc key.1)) b = (E.enc key.1 [F2.toBool b]).map fun c => pad ℓ (enc c)
  decrypt : ∀ key ∈ E.gen.support, ∀ b, ∀ c ∈ (E.enc key.1 [F2.toBool b]).support,
    E.dec key.2 c = some [F2.toBool b] → E'.dec key.2 (pad ℓ (enc c)) = some b

theorem IsPadded.error_le (h : IsPadded E' E) (b : F2) :
    (E'.gen.ex fun key => E'.error key b) ≤ E.gen.ex fun key => E.error key [F2.toBool b] := by
  rw [h.gen, Law.ex_map]
  refine Law.ex_mono_support _ fun key drawn => ?_
  rw [Encryption.error, h.encrypt key drawn, Law.pr_map]
  exact Law.pr_mono_support _ fun c possible => mt (h.decrypt key drawn b c possible)

theorem IsPadded.view_eq (h : IsPadded E' E) (b : F2) :
    (E'.view fun _ => b) = (E.view fun _ => [F2.toBool b]).map fun x => (pad ℓ (enc x.1), pad ℓ (enc x.2)) := by
  rw [Encryption.view, Encryption.view, h.gen, Law.map_bind, Law.bind_map]
  exact Law.bind_congr_support _ fun key drawn => by simp only [h.encrypt key drawn, Law.map_map]

end OneLength

variable {PK SK C : ℕ → Type} [∀ k, Coded (PK k)] [∀ k, Coded (SK k)] [∀ k, Coded (C k)]
  {E : ∀ k, Encryption (PK k) (SK k) (List Bool) (C k)}

/-- One polynomial bounds the lengths of the public key and of the encryption of a bit. -/
theorem exists_common_length (fast : Encryption.IsEfficient E) : ∃ ℓ : ℕ → ℕ, PTime enc ℓ ∧ ∀ k, ∀ key ∈ (E k).gen.support,
    (enc key.1).size ≤ ℓ k ∧ ∀ b, ∀ c ∈ ((E k).enc key.1 [F2.toBool b]).support, (enc c).size ≤ ℓ k := by
  have ciphertexts : Samplable fun k => (E k).gen.bind fun key => (unif F2).bind fun b => (E k).enc key.1 [F2.toBool b] := by
    efficient [fast.gen.call, fast.enc.call₂]
  obtain ⟨ℓ₁, h₁, shortKeys⟩ := exists_bound_on_support (size := fun _ key => codeLength key.1) fast.gen (by efficient)
  obtain ⟨ℓ₂, h₂, shortCiphertexts⟩ := exists_bound_on_support (size := fun _ c => codeLength c) ciphertexts (by efficient)
  simp only [codeLength_eq] at shortKeys shortCiphertexts
  refine ⟨fun k => ℓ₁ k + ℓ₂ k, by ptime, fun k key drawn => ⟨?_, fun b c possible => ?_⟩⟩
  · exact le_add_right (shortKeys k key drawn)
  · exact le_add_left (shortCiphertexts k c
      (Law.mem_support_bind.2 ⟨key, drawn, Law.mem_support_bind.2 ⟨b, mem_support_unif b, possible⟩⟩))

/-- The padded scheme removes the padding, and runs the old machines on what it finds. -/
theorem exists_padded (fast : Encryption.IsEfficient E) :
    ∃ (ℓ : ℕ → ℕ) (E' : ∀ k, Encryption (Str (ℓ k)) (SK k) F2 (Str (ℓ k))),
      PTime enc ℓ ∧ Encryption.IsEfficient E' ∧ ∀ k, IsPadded (E' k) (E k) := by
  obtain ⟨ℓ, hℓ, fits⟩ := exists_common_length fast
  obtain ⟨encrypt, hencrypt, sameCiphertext⟩ := exists_total_machine (ppt_iff.1 fast.enc)
  obtain ⟨decrypt, hdecrypt, sameMessage⟩ := exists_total_of_ptree (efficient_iff.1 fast.dec)
  let E' (k : ℕ) : Encryption (Str (ℓ k)) (SK k) F2 (Str (ℓ k)) :=
    { gen := (E k).gen.map fun key => (pad (ℓ k) (enc key.1), key.2)
      enc := fun pk b => (encrypt (enc (k, unpad pk, [F2.toBool b]))).map (pad (ℓ k))
      dec := fun sk c => some (if decrypt (enc (k, sk, unpad c)) = enc (some [true]) then 1 else 0) }
  refine ⟨ℓ, E', hℓ, ⟨samplable_iff.2 ?_, ppt_iff.2 ?_, efficient_iff.2 ?_⟩,
    fun k => ⟨rfl, fun key drawn b => ?_, fun key drawn b c possible right => ?_⟩⟩
  · exact (samplable_iff.1 fast.gen).map ((ptime_pad hℓ.weaken PTree.self.snd.fst).pair PTree.self.snd.snd)
  · have message : PTime (ext enc fun k => Str (ℓ k) × F2) fun x => [F2.toBool x.2.2] := by ptime
    have key : PTree (ext enc fun k => Str (ℓ k) × F2) fun x => unpad x.2.1 := ptree_unpad hℓ.weaken (by ptime)
    exact (hencrypt.pull _ (ptree_ext.node (key.node message))).map (ptime_pad hℓ.weaken.weaken PTree.self.snd)
  · have answer : PTime (ext enc fun k => SK k × Str (ℓ k)) fun x => decrypt (enc (x.1, x.2.1, unpad x.2.2)) :=
      hdecrypt.pull _ (ptree_ext.node (PTree.self.snd.fst.node (ptree_unpad hℓ.weaken PTree.self.snd.snd)))
    simp only [E', Function.uncurry]
    ptime
  · simp only [E', unpad_pad (fits k key drawn).1]
    exact congrArg (·.map (pad (ℓ k))) (sameCiphertext ⟨k, key.1, [F2.toBool b]⟩)
  · have message : decrypt (enc (k, key.2, enc c)) = enc (some [F2.toBool b]) :=
      (sameMessage ⟨k, key.2, c⟩).trans (congrArg enc right)
    simp only [E', unpad_pad ((fits k key drawn).2 b c possible), message, enc_injective.eq_iff]
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rfl

theorem efficient_pad_both {ℓ : ℕ → ℕ} (hℓ : PTime enc ℓ) :
    Efficient fun k (x : PK k × C k) => (pad (ℓ k) (enc x.1), pad (ℓ k) (enc x.2)) :=
  efficient_iff.2 ((ptime_pad hℓ.weaken PTree.self.snd.fst).pair (ptime_pad hℓ.weaken PTree.self.snd.snd))

/-- **Security against classical attackers with advice gives the library's public-key encryption.** -/
theorem encryptionExists_of_secure {p : ℕ → OddPrime} {E : Schemes p} (fast : Encryption.IsEfficient E) (correct : Correct E)
    (secure : Secure ⟨.classical, true⟩ E) : EncryptionExists Polynomially := by
  obtain ⟨ℓ, E', hℓ, fast', padded⟩ := exists_padded fast
  have hides : Indistinguishable (fun k => (E' k).view fun _ => 0) fun k => (E' k).view fun _ => 1 := by
    refine indistinguishable_iff_negligible.2 fun D small => ?_
    have negligible := secure_schemes_hide_a_bit p E _ fast secure _
      (hasAlgorithm_of_polySize (efficient_pad_both hℓ) small (by ptime))
    simp only [(padded _).view_eq]
    exact negligible.of_le (.of_forall fun _ => le_rfl)
  refine EncryptionExists.of_scheme fast' fun c => ?_
  have tiny := Level.of_le_inv_two_pow (L := Polynomially) (δ := fun k => 1 / 2 ^ (4 * k))
    (.of_forall fun k => one_div_pow_le_one_div_pow_of_le one_le_two (by omega))
  filter_upwards [hides c, tiny c, correct 0] with k hidden tiny rarely
  refine ⟨fun b => ((padded k).error_le b).trans ((rarely (fun _ => [_]) fun _ => le_rfl).trans tiny), fun b b' => ?_⟩
  have same (μ : Law (Str (ℓ k) × Str (ℓ k))) : μ ≈[k ^ c, 1 / (k ^ c : ℕ)] μ := (Close.of_eq rfl (by positivity)).indist
  rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one b' with rfl | rfl
  exacts [same _, hidden, hidden.symm, same _]

end EquivalenceEncryption
