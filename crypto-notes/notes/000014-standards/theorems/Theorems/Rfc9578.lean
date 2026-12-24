import Standards.Rfc9578.Lemmas
import Theorems.Rfc4648
import Theorems.Rfc9474
import Theorems.Rfc9497

/-! RFC 9578: issuance ends with a token that verifies, and when it does not. -/
namespace Standards.Rfc9578
open Rfc9846 (decode decode_eq_some)

/-- The key is the first in the list that has the type and is usable. -/
theorem preferredKey_eq_some {T keys now key} : preferredKey T keys now = some key ↔
    let usable (k : TokenKey) := k.token_type = T.Value ∧ ∀ t ∈ k.not_before, t ≤ now
    usable key ∧ ∃ before after, keys = before ++ key :: after ∧ ∀ k ∈ before, ¬usable k := by
  simp only [preferredKey, List.find?_eq_some_iff_append, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]

theorem preferredKey_example {first second now} :
    (preferredKey BlindRSA.tokenType [⟨2, first, some 1686913811⟩, ⟨2, second, none⟩] now).map (·.token_key) =
      if now < 1686913811 then second else first := by
  obtain h | h := Nat.lt_or_ge now 1686913811
  exacts [by simp [preferredKey, h, h.not_ge], by simp [preferredKey, h.le, h.not_gt]]

/-- The field determines the key. -/
theorem TokenKey.base64url_eq {x : TokenKey} {s} : x.base64url = s ↔ Rfc4648.base64url.decode true s = some x.token_key :=
  Rfc4648.valid.2.1.decode_eq_some.symm

/-- The last 8 bits. -/
theorem truncate_eq (x : Vector Byte 32) : (truncate x).toNat = natOfBytesBE x % 2 ^ 8 := by
  have := Rfc8017.getElem_I2OSP (Rfc8017.I2OSP_eq_some.2 (rfl : Rfc8017.OS2IP x.toList = _)) 32 (by omega)
  exact this.trans (by simp [Rfc8017.OS2IP])

theorem findKey_eq_some {SK PK : Type} {id : PK → Option (Vector Byte 32)} {keys : List (SK × PK)} {t key}
    (e : findKey id keys t = some key) : key ∈ keys ∧ ∃ x ∈ id key.2, truncate x = t :=
  ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩

/-- Without collisions, the Issuer finds the key that the Client has. -/
theorem findKey_of_noCollision {SK PK : Type} {id : PK → Option (Vector Byte 32)} {keys : List (SK × PK)} {key x}
    (h : NoCollision id keys) (mem : key ∈ keys) (e : id key.2 = some x) : findKey id keys (truncate x) = some key := by
  obtain ⟨key', e'⟩ : ∃ key', findKey id keys (truncate x) = some key' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨key, mem, by simp [e]⟩)
  obtain ⟨mem', y, hy, t⟩ := findKey_eq_some e'
  rw [e', List.inj_on_of_nodup_map h mem' mem (by simp [e, Option.mem_def.1 hy, t])]

namespace VOPRF
open Rfc9497
attribute [local irreducible] OPRF.Evaluate OPRF.Blind Rfc9497.VOPRF.Finalize Group.ScalarMultGen

theorem constants : G.Ne = 49 ∧ G.Ns = 48 ∧ G.Nh = tokenType.Nk ∧ G.identifier = Rfc8032.ascii "P384-SHA384" :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem generateKeys_spec {random skI pkI} (e : generateKeys random = some (skI, pkI)) :
    skI ≠ 0 ∧ pkI = G.ScalarMultGen skI := by
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  exact deriveKeyPair_spec P384.lawful e

/-- For each key and input, one authenticator is valid. -/
theorem verify_eq_true {skI token} : verify skI token = some true ↔
    OPRF.Evaluate G (CreateContextString modeVOPRF G.identifier) skI (input token.toAuthenticatorInput) =
      some token.authenticator := by
  simp only [verify, SetupVOPRFServer]
  generalize OPRF.Evaluate .. = x
  cases x
  exacts [iff_of_false nofun nofun, Option.some_inj.trans (beq_iff_eq.trans Option.some_inj.symm)]

/-- The Issuer answers unless the composite element of the proof is the identity. -/
theorem respond_isSome {skI keys challenge nonce blind r req stored} (hk : skI ≠ 0) : let pkI := G.ScalarMultGen skI
    request pkI challenge (some nonce) blind = some (req, stored) →
    findKey token_key_id keys req.truncated_token_key_id = some (skI, pkI) →
    ∃ M Z, ComputeCompositesFast G (CreateContextString modeVOPRF G.identifier) skI pkI #v[stored.blinded_element]
      #v[skI * stored.blinded_element] = some (M, Z) ∧ (M != G.Identity → (respond keys req.encode r).isSome) := by
  intro pkI e₁ key
  have h := P384.lawful
  simp only [request, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    Prod.exists, exists_eq_left'] at e₁
  obtain ⟨id, hid, digest, hd, blind', A, hA, msg, hmsg, rfl, rfl⟩ := e₁
  obtain ⟨a, na, la⟩ := OPRF.Blind_log h hA
  obtain ⟨_, e, la'⟩ := h.deserialize_serialize la na hmsg
  rw [la'.trans la.symm] at e
  obtain ⟨M, Z, c, s⟩ := GenerateProof_isSome h P384.total (identifiers.2 G (by simp [suites]) modeVOPRF) (r := r)
    (C := #v[A]) (D := #v[skI * A]) (γ := fun _ => a) (δ := fun _ => skI * a) (by decide) hk ⟨h.generator, one_ne_zero⟩
    ⟨h.multGen skI, hk⟩ (by simpa using ⟨la, na⟩) (by simpa using ⟨h.mul skI la, hk, na⟩)
  refine ⟨M, Z, c, fun n => ?_⟩
  obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.1 (s n)
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 (h.serialize (h.mul skI la) (mul_ne_zero hk na))
  simp only [respond, decode_eq_some.2 (TokenRequest.read_eq_some.2 (List.append_nil _).symm), key, e, SetupVOPRFServer,
    Rfc9497.VOPRF.BlindEvaluate, Option.bind_eq_bind, Option.bind_some, Option.pure_def, pkI]
  erw [hπ, Option.bind_some, Option.bind_some, hB]; rfl

/-- If the Issuer answers with the key that the Client has, the Client ends with a valid token for its challenge. -/
theorem issuance {skI keys challenge nonce blind r req stored resp} (hk : skI ≠ 0) : let pkI := G.ScalarMultGen skI
    request pkI challenge (some nonce) blind = some (req, stored) →
    findKey token_key_id keys req.truncated_token_key_id = some (skI, pkI) →
    respond keys req.encode r = some resp →
    ∃ token ∈ finalize pkI stored resp.encode, verify skI token = some true ∧ token.nonce = nonce ∧
      SHA256 challenge = some token.challenge_digest ∧ token_key_id pkI = some token.token_key_id := by
  intro pkI e₁ key e₂
  have h := P384.lawful
  simp only [request, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    Prod.exists, exists_eq_left'] at e₁
  obtain ⟨id, hid, digest, hd, blind', A, hA, msg, hmsg, rfl, rfl⟩ := e₁
  simp only [respond, decode_eq_some.2 (TokenRequest.read_eq_some.2 (List.append_nil _).symm), key, Option.bind_eq_bind,
    Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at e₂
  obtain ⟨A', hA', B, c, s, hB, buf, hbuf, rfl⟩ := e₂
  obtain ⟨a, na, la⟩ := OPRF.Blind_log h hA
  obtain ⟨_, e, la'⟩ := h.deserialize_serialize la na hmsg
  cases e.symm.trans hA'
  have lb : B = G.ScalarMultGen (skI * a) := by
    obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 hB
    exact h.mul skI la'
  obtain ⟨B', hB', lb'⟩ := h.deserialize_serialize lb (mul_ne_zero hk na) hbuf
  have final := VOPRF.correct h ⟨rfl, rfl⟩ hA ⟨a, la, la'⟩ hB ⟨_, lb, lb'⟩
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt (OPRF.Evaluate_eq_none h P384.total hk).1
    (Option.ne_none_iff_exists'.2 ⟨_, hA⟩))
  refine ⟨⟨⟨nonce, digest, id⟩, y⟩, ?_, verify_eq_true.2 hy, rfl, hd, hid⟩
  simp only [finalize, decode_eq_some.2 (TokenResponse.read_eq_some.2 (List.append_nil _).symm), hB',
    (DeserializeProof_eq_some h).2 rfl, Option.bind_eq_bind, Option.bind_some, Option.mem_def]
  exact congrArg (Option.bind · _) (final.trans hy)

end VOPRF

namespace BlindRSA
open Rfc8017 Rfc9474

variable {V : Variant} {pkI : IssuerPublicKey}

open Sp800186 in
/-- A key pair of 2048 bits exists. Its factors are primes of SP 800-186. -/
theorem witness : ∃ (pkI : IssuerPublicKey) (skI : PrivateKey), KeyPair pkI skI := by
  let r := [P192.p, P192.n, P224.p, P224.n, P384.p, P384.n, Rfc7748.p448]
  have : PublicKey.Valid ⟨⟨r.prod, by decide +kernel⟩, ⟨65539, by omega⟩⟩ r := by
    refine ⟨⟨by simp [r], by decide +kernel, ?_, by dsimp only⟩, by decide +kernel⟩
    simp only [r, List.forall_mem_cons, isPrime_iff, P192.prime_p, P192.prime_n, P224.prime_p, P224.prime_n, P384.prime_p,
      P384.prime_n, Rfc7748.primes448, true_and]
    decide +kernel
  obtain ⟨K, hP, hK, -⟩ := this.exists_key
  exact ⟨⟨K.publicKey, by rw [hP]; decide +kernel, false, false⟩, _, hK.keyPair.1⟩

private theorem salt_length {H MGF s s' M b salt salt' h h' EM} (e : EMSA_PSS_ENCODE H MGF s M b salt h = some EM)
    (e' : EMSA_PSS_ENCODE H MGF s' M b salt' h' = some EM) (lt : s < s') : ceilDiv b 8 ≤ s' + H.L + 2 := by
  by_contra big
  simp only [EMSA_PSS_ENCODE, Option.dite_none_left_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at e e'
  obtain ⟨_, _, _, -, mask, hm, rfl⟩ := e
  obtain ⟨_, _, _, -, mask', hm', e⟩ := e'
  obtain ⟨eDB, eH⟩ := List.append_inj (List.append_cancel_right (congrArg Vector.toList e)) (by simp)
  cases hm.symm.trans (eH ▸ hm')
  have := congrArg (·[ceilDiv b 8 - s' - H.L - 2]'(by omega)) (Vector.toList_inj.1 eDB)
  simp only [clearLeft, Vector.getElem_set_ne _ _ (show 0 ≠ ceilDiv b 8 - s' - H.L - 2 by omega), getElem_xor_bytes,
    BitVec.xor_left_inj] at this
  rw [getElem_of_split (toList_octets ..) (by simp), ← Vector.getElem_toList (by simp; omega)] at this
  simp [show ceilDiv b 8 - s' - H.L - 2 < ceilDiv b 8 - s - H.L - 2 by omega] at this

/-- The tokens of one variant pass 6.4, and those of the other do not. -/
theorem verify_finalize {stored resp token} (e : finalize V pkI stored resp = some token) :
    verify pkI token ↔ V = .PSS := by
  simp only [finalize, Option.bind_eq_bind, Option.bind_eq_some_iff, Finalize_eq_some, Option.pure_def,
    Option.some.injEq] at e
  obtain ⟨sig, ⟨-, -, v⟩, rfl⟩ := e
  cases V
  · exact iff_of_true v rfl
  refine iff_of_false (fun v' => ?_) nofun
  simp only [verify, Verify, RSASSA_PSS_VERIFY, Id.run, Id, pure, Rfc8017.ite_false, Vector.toList_cast] at v v'
  replace v := v.2; replace v' := (Rfc8017.ite_false.1 v').2
  split at v <;> try contradiction
  split at v <;> try contradiction
  simp only [*] at v'
  obtain ⟨_, e⟩ := EMSA_PSS_VERIFY_iff.1 v; obtain ⟨_, e'⟩ := EMSA_PSS_VERIFY_iff.1 v'
  exact absurd (salt_length e e' (by decide)) (by rw [show modBits _ = 2048 from pkI.bits]; decide)

/-- If the Issuer answers with the key that the Client has, the Client ends with a token for its challenge, which is valid
in one variant. -/
theorem issuance {skI keys challenge nonce salt r req stored} (h : KeyPair pkI skI)
    (e₁ : request V pkI challenge (some nonce) salt r = some (req, stored))
    (key : findKey token_key_id keys req.truncated_token_key_id = some (skI, pkI)) :
    ∃ resp ∈ respond keys req.encode, ∃ token ∈ finalize V pkI stored resp.toList,
      (verify pkI token ↔ V = .PSS) ∧ token.nonce = nonce ∧ SHA256 challenge = some token.challenge_digest ∧
      token_key_id pkI = some token.token_key_id := by
  simp only [request, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    Prod.exists, exists_eq_left'] at e₁
  obtain ⟨id, hid, digest, hd, b, inv, hb, rfl, rfl⟩ := e₁
  -- The run of RFC 9474 on `token_input` ends.
  obtain ⟨m, hm, co, ⟨-, hi⟩, -⟩ := Blind_eq_some.1 hb
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 ((RSASSA_PSS_SIGN_isSome (K := skI) (salt := salt) (h.n_eq ▸ pkI.n.2)).2
    (by rw [h.n_eq]; exact Option.isSome_map.symm.trans (Option.isSome_of_mem hm)))
  have run := (protocol_eq_some h (V := ⟨V.parameters, .identity⟩) (random := none) (r := r)
    (sig := S.cast (congrArg k h.n_eq))).2 ⟨rfl, by rw [hS]; rfl, ?_, Nat.coprime_of_mul_modEq_one inv hi⟩
  · simp only [protocol, Preparation.Prepare, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at run
    obtain ⟨resp, hr, sig, hs, -⟩ := run
    have final : finalize V pkI ⟨⟨nonce, digest, id⟩, inv⟩ resp.toList = some _ := congrArg (Option.bind · _) hs
    simp only [respond, decode_eq_some.2 (TokenRequest.read_eq_some.2 (List.append_nil _).symm), key,
      Option.bind_eq_bind, Option.bind_some, Vector.toList_cast, hr, Option.mem_def]
    exact ⟨_, rfl, _, final, verify_finalize final, rfl, hd, hid⟩
  · simp only [RSASSA_PSS_SIGN, Option.bind_eq_bind, Option.bind_eq_some_iff, I2OSP_eq_some, RSASP1_eq,
      RSADP_eq_some h] at hS
    obtain ⟨EM, e, _, hs, rfl⟩ := hS
    obtain rfl : OS2IP EM.toList = m := by
      have := congrArg (Option.map fun x => OS2IP x.toList) e
      rw [Option.map_some] at this
      generalize OS2IP EM.toList = x at this ⊢
      rw [h.n_eq] at this
      exact Option.some.inj (this.symm.trans hm)
    have lt := (RSAEP_lt hs).1
    rw [RSAEP_eq, if_yes lt, Option.some.injEq] at hs
    rwa [← hs, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime.eq_def, Nat.coprime_pow_left_iff pkI.e.2] at co

end BlindRSA
end Standards.Rfc9578
