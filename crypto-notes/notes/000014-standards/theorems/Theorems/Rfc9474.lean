import Standards.Rfc9474.Kernel
import Theorems.Fips186.Numbers
import Theorems.Rfc8017

/-! RFC 9474: the protocol computes an RSASSA-PSS signature, when it refuses, and what the server sees. -/
set_option exponentiation.threshold 1000

namespace Standards.Rfc9474
open Rfc8017

/-! ## Notation -/

theorem bit_len_spec (n : Positive) {b : ℕ} : n.val < 2 ^ b ↔ bit_len n ≤ b := by
  rw [bit_len, modBits, ← Nat.log2_lt n.2.ne']; rfl

private theorem val_mod (a : ℕ) (n : Positive) : ((a : ℤ) mod n).val = a % n := by
  change ((a : ℤ) % n).toNat = _; omega

theorem inverse_mod_eq_some {x y : ℕ} {n : Positive} : inverse_mod x n = some y ↔ y < n ∧ x * y ≡ 1 [MOD n] := by
  unfold inverse_mod
  split
  · simp [*, Nat.modEq_one, eq_comm]
  have one : 1 % n.val = 1 := Nat.mod_eq_of_lt (by have := n.2; omega)
  rw [val_mod, Fips186.inverse_eq_some, Nat.mod_mul_mod, Nat.ModEq, one]
  exact ⟨fun h => h.2.2, fun h => ⟨Nat.pos_of_ne_zero fun z => by simp [Nat.mul_mod, z] at h, Nat.mod_lt _ n.2, h⟩⟩

theorem inverse_mod_isSome {x : ℕ} {n : Positive} : (inverse_mod x n).isSome = is_coprime x n := by
  rw [Bool.eq_iff_iff]
  simp only [Option.isSome_iff_exists, inverse_mod_eq_some, is_coprime, decide_eq_true_eq]
  refine ⟨fun ⟨y, _, e⟩ => Nat.coprime_of_mul_modEq_one y e, fun h => ?_⟩
  obtain ⟨y, e⟩ := Nat.exists_mul_mod_eq_of_coprime 1 h n.2.ne'
  exact ⟨y, e⟩

theorem notation_examples :
    ([0x01] ++ [0x02, 0x03] ++ [0x04, 0x05, 0x06] : Bytes) = [0x01, 0x02, 0x03, 0x04, 0x05, 0x06] ∧
    (slice [0x01, 0x02, 0x03, 0x04, 0x05, 0x06] 1 5).toList = [0x02, 0x03, 0x04, 0x05, 0x06] := by decide

/-! ## The four functions -/

variable {P : Parameters} {pk : PublicKey} {sk : PrivateKey} {msg : Bytes} {salt : RBG P.salt_len}
  {r : random_integer_uniform 1 pk.n}

/-- The encoded message as a number. -/
def encoded (P : Parameters) (pk : PublicKey) (msg : Bytes) (salt : RBG P.salt_len) : Option ℕ :=
  (EMSA_PSS_ENCODE P.Hash P.MGF P.salt_len msg (bit_len pk.n - 1) salt P.takes).map (bytes_to_int ·.toList)

private theorem encoded_lt {m} (hm : m ∈ encoded P pk msg salt) : m < pk.n := by
  obtain ⟨EM, e, rfl⟩ := Option.map_eq_some_iff.1 hm
  exact (EMSA_PSS_ENCODE_lt e).trans_le (modBits_spec pk.n.2).1

private theorem salt_isSome {m} (hm : m ∈ encoded P pk msg salt) : ∃ x, salt = some x := by
  cases salt
  · simp [encoded, EMSA_PSS_ENCODE] at hm
  · exact ⟨_, rfl⟩

private theorem encoded_inj {m salt'} (hm : m ∈ encoded P pk msg salt) (hm' : m ∈ encoded P pk msg salt') :
    salt = salt' := by
  obtain ⟨EM, e, rfl⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨EM', e', same⟩ := Option.map_eq_some_iff.1 hm'
  obtain rfl : EM' = EM := Vector.toList_inj.1 (OS2IP_inj (by simp) same)
  simp only [EMSA_PSS_ENCODE, Option.dite_none_left_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at e e'
  obtain ⟨_, hem, x, rfl, mask, hx, e⟩ := e
  obtain ⟨_, _, y, rfl, mask', hy, e'⟩ := e'
  have := congrArg Vector.toList (e.trans e'.symm)
  simp only [toList_octets, List.append_left_inj] at this hx hy
  obtain ⟨eDB, eH⟩ := List.append_inj this (by simp)
  obtain rfl := Option.some.inj ((eH ▸ hx).symm.trans hy)
  -- Without the mask, the salt follows the byte 0x01.
  have := congrArg (fun X => (clearLeft (8 * ceilDiv (bit_len pk.n - 1) 8 - (bit_len pk.n - 1)) (X ^^^ mask)
    (by omega)).toList.drop (ceilDiv (bit_len pk.n - 1) 8 - P.salt_len - P.Hash.L - 2 + 1)) (Vector.toList_inj.1 eDB)
  simp only [clearLeft_xor] at this
  simpa [clearLeft, Vector.toList_set, List.drop_set_of_lt, toList_octets, List.drop_append, Vector.toList_inj] using this

private theorem root_coprime {s m} (hs : RSAEP pk s = some m) : s.Coprime pk.n ↔ m.Coprime pk.n := by
  have lt := (RSAEP_lt hs).1
  rw [RSAEP_eq, if_yes lt, Option.some.injEq] at hs
  rw [← hs, Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm pk.n, ← Nat.Coprime.eq_def, ← Nat.Coprime.eq_def,
    Nat.coprime_pow_left_iff pk.e.2]

theorem Blind_eq_some {blinded_msg inv} : Blind P pk msg salt r = some (blinded_msg, inv) ↔
    ∃ m ∈ encoded P pk msg salt, m.Coprime pk.n ∧ (inv < pk.n ∧ r * inv ≡ 1 [MOD pk.n]) ∧
      bytes_to_int blinded_msg.toList = m * r ^ pk.e.val % pk.n := by
  simp only [Blind, encoded, RSAVP1_eq, RSAEP_eq, r.2.2, ← Nat.cast_mul, val_mod, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.ite_none_left_eq_some, inverse_mod_eq_some, I2OSP_eq_some, Option.mem_def,
    Option.map_eq_some_iff, is_coprime, pure]
  aesop

/-- `Blind` raises the errors that 4.2 lists, and no other. -/
theorem Blind_isSome : (Blind P pk msg salt r).isSome ↔
    (∃ m ∈ encoded P pk msg salt, m.Coprime pk.n) ∧ r.val.Coprime pk.n := by
  simp only [Option.isSome_iff_exists, Prod.exists, Blind_eq_some]
  refine ⟨fun ⟨_, inv, m, h, c, i, _⟩ => ⟨⟨m, h, c⟩, Nat.coprime_of_mul_modEq_one inv i.2⟩, fun ⟨⟨m, h, c⟩, c'⟩ => ?_⟩
  obtain ⟨inv, i⟩ := Option.isSome_iff_exists.1 (inverse_mod_isSome.trans (decide_eq_true c'))
  obtain ⟨X, e⟩ := I2OSP_k (Nat.mod_lt (m * r ^ pk.e.val) pk.n.2)
  exact ⟨X, inv, m, h, c, inverse_mod_eq_some.1 i, I2OSP_eq_some.1 e⟩

/-- For any two keys, an output is the result of `RSASP1` and passes `RSAVP1`. -/
theorem BlindSign_eq_some {blinded_msg blind_sig} : BlindSign pk sk blinded_msg = some blind_sig ↔
    RSASP1 sk (bytes_to_int blinded_msg) = some (bytes_to_int blind_sig.toList) ∧
    RSAVP1 pk (bytes_to_int blind_sig.toList) = some (bytes_to_int blinded_msg) := by
  simp only [BlindSign, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some, I2OSP_eq_some]
  aesop

/-- With a key pair, only a representative out of range is refused. -/
theorem BlindSign_isSome (h : KeyPair pk sk) {blinded_msg} :
    (BlindSign pk sk blinded_msg).isSome ↔ bytes_to_int blinded_msg < pk.n := by
  simp only [Option.isSome_iff_exists, BlindSign_eq_some, RSASP1_eq, RSAVP1_eq, RSADP_eq_some h, and_self]
  refine ⟨fun ⟨_, e⟩ => (RSAEP_lt e).2, fun lt => ?_⟩
  obtain ⟨X, e⟩ := Option.isSome_iff_exists.1 (RSADP_I2OSP sk (h.n_eq ▸ lt))
  obtain ⟨s, e, -⟩ := Option.bind_eq_some_iff.1 e
  rw [RSADP_eq_some h] at e
  obtain ⟨X, e'⟩ := I2OSP_k (RSAEP_lt e).1
  exact ⟨X, by rwa [← I2OSP_eq_some.1 e'] at e⟩

theorem Finalize_eq_some {blind_sig inv sig} : Finalize P pk msg blind_sig inv = some sig ↔
    blind_sig.length = modulus_len pk ∧ bytes_to_int sig.toList = bytes_to_int blind_sig * inv % pk.n ∧
      Verify P pk msg sig.toList := by
  simp only [Finalize, Verify, ← Nat.cast_mul, val_mod, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Option.ite_none_right_eq_some, I2OSP_eq_some]
  aesop

theorem applicationMessage_Prepare {p : Preparation} {random input_msg} (e : p.Prepare msg random = some input_msg) :
    ∃ h, p.applicationMessage input_msg h = msg := by
  cases p
  · exact ⟨nofun, (Option.some.inj e).symm⟩
  · obtain _ | random := random <;> cases e
    exact ⟨by simp, by simp [Preparation.applicationMessage, slice, first, List.take_of_length_le, Vector.toList]⟩

/-! ## The protocol -/

private theorem sign_iff (h : KeyPair pk sk) {sig : Vector Byte (modulus_len pk)} :
    (RSASSA_PSS_SIGN P.Hash P.MGF P.salt_len sk msg salt P.takes).map (·.toList) = some sig.toList ↔
      ∃ m ∈ encoded P pk msg salt, RSAEP pk (bytes_to_int sig.toList) = some m := by
  obtain ⟨⟨n, hn⟩, e⟩ := pk
  obtain rfl : sk.n = n := h.n_eq
  simp only [RSASSA_PSS_SIGN, encoded, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    I2OSP_eq_some, RSASP1_eq, RSADP_eq_some h, Vector.toList_inj, Option.mem_def]
  aesop

/-- A run ends with the signature of RFC 8017 on the prepared message, unless that or `r` shares a factor with `n`. -/
theorem protocol_eq_some (h : KeyPair pk sk) {V : Variant} {random salt input_msg sig} :
    protocol V pk sk msg random salt r = some (input_msg, sig) ↔
      V.preparation.Prepare msg random = some input_msg ∧
      (RSASSA_PSS_SIGN V.Hash V.MGF V.salt_len sk input_msg salt V.takes).map (·.toList) = some sig.toList ∧
      (bytes_to_int sig.toList).Coprime pk.n ∧ r.val.Coprime pk.n := by
  have : NeZero pk.n.val := inferInstance
  have z (a b : ℕ) : a % pk.n = b % pk.n ↔ (a : ZMod pk.n) = b := (ZMod.natCast_eq_natCast_iff' ..).symm
  simp only [protocol, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Blind_eq_some, BlindSign_eq_some,
    Finalize_eq_some, sign_iff h, RSASP1_eq, RSAVP1_eq, RSADP_eq_some h, and_self, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, e, b, inv, ⟨m, hm, co, ⟨-, hi⟩, hb⟩, s, hs, sig, ⟨-, hsig, -⟩, rfl, rfl⟩
    have lt := encoded_lt hm
    have hs' : RSAEP pk (bytes_to_int sig.toList) = some m := by
      have lt' := (RSAEP_lt hs).1
      rw [RSAEP_eq, if_yes lt', Option.some.injEq, hb, z] at hs
      rw [RSAEP_eq, if_yes (hsig ▸ Nat.mod_lt _ pk.n.2), Option.some.injEq, ← Nat.mod_eq_of_lt lt, z, hsig]
      rw [← ZMod.natCast_eq_natCast_iff] at hi
      push_cast [ZMod.natCast_mod] at *
      rw [mul_pow, hs, mul_assoc, ← mul_pow, hi, one_pow, mul_one]
    exact ⟨e, ⟨m, hm, hs'⟩, (root_coprime hs').2 co, Nat.coprime_of_mul_modEq_one inv hi⟩
  · rintro ⟨e, ⟨m, hm, hs⟩, co, cr⟩
    have lt := (RSAEP_lt hs).1
    have hv := (RSASSA_PSS_VERIFY_iff h).2 ⟨salt, (sign_iff h).2 ⟨m, hm, hs⟩⟩
    rw [RSAEP_eq, if_yes lt, Option.some.injEq] at hs
    obtain ⟨inv, hi⟩ := Option.isSome_iff_exists.1 (inverse_mod_isSome.trans (decide_eq_true cr))
    obtain ⟨b, hb⟩ := I2OSP_k (Nat.mod_lt (m * r ^ pk.e.val) pk.n.2)
    obtain ⟨s, hs'⟩ := I2OSP_k (Nat.mod_lt (bytes_to_int sig.toList * r) pk.n.2)
    rw [inverse_mod_eq_some] at hi
    rw [I2OSP_eq_some] at hb hs'
    refine ⟨_, e, b, inv, ⟨m, hm, ?_, hi, hb⟩, s, ?_, sig, ⟨by simp, ?_, hv⟩, rfl, rfl⟩
    · rw [← hs, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact co.pow_left _
    · rw [bytes_to_int, hs', hb, RSAEP_eq, if_yes (Nat.mod_lt _ pk.n.2), ← hs, Option.some.injEq, z]
      push_cast [ZMod.natCast_mod]; ring
    · have := (ZMod.natCast_eq_natCast_iff ..).2 hi.2
      rw [← Nat.mod_eq_of_lt lt, z, bytes_to_int, Nat.cast_mul, hs']
      push_cast [ZMod.natCast_mod] at *
      rw [mul_assoc, this, mul_one]

/-- The output verifies, and the application recovers its message. -/
theorem protocol_correct {V : Variant} {random salt input_msg sig}
    (e : protocol V pk sk msg random salt r = some (input_msg, sig)) :
    Verify V.toParameters pk input_msg sig.toList ∧ ∃ h, V.preparation.applicationMessage input_msg h = msg := by
  simp only [protocol, Option.bind_eq_bind, Option.bind_eq_some_iff, Finalize_eq_some, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, e, _, -, _, -, _, ⟨-, -, v⟩, rfl, rfl⟩ := e
  exact ⟨v, applicationMessage_Prepare e⟩

/-- Whatever `Blind` outputs for one message, it outputs for any other that it accepts, with exactly one `r`. -/
theorem Blind_hides (h : KeyPair pk sk) {blinded_msg inv msg' salt' r₀}
    (e : Blind P pk msg salt r = some (blinded_msg, inv)) (e' : (Blind P pk msg' salt' r₀).isSome) :
    ∃! r', ∃ inv', Blind P pk msg' salt' r' = some (blinded_msg, inv') := by
  obtain ⟨m, -, cm, ⟨-, hr⟩, hb⟩ := Blind_eq_some.1 e
  obtain ⟨⟨m', hm', cm'⟩, -⟩ := Blind_isSome.1 e'
  have n1 : 1 < pk.n.val := r.2.1.trans_lt r.2.2
  have cr := Nat.coprime_of_mul_modEq_one inv hr
  obtain ⟨w, -, hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime cm' n1
  have hw : m' * w ≡ 1 [MOD pk.n] := hw.trans (Nat.mod_eq_of_lt n1).symm
  -- `r'` is the root of `w * m * r ^ e`.
  have cw := Nat.coprime_of_mul_modEq_one m' (mul_comm m' w ▸ hw)
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1
    (RSADP_I2OSP sk ((Nat.mod_lt (w * (m * r ^ pk.e.val)) pk.n.2).trans_eq h.n_eq.symm))
  obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hX
  have root := (RSADP_eq_some h).1 hx
  have lt := (RSAEP_lt root).1
  rw [RSAEP_eq, if_yes lt, Option.some.injEq] at root
  have cx : x.Coprime pk.n := by
    rw [← Nat.coprime_pow_left_iff pk.e.2, Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, root, ← Nat.gcd_rec, Nat.gcd_comm]
    exact cw.mul_left (cm.mul_left (cr.pow_left _))
  have key (y : ℕ) : m * r ^ pk.e.val ≡ m' * y ^ pk.e.val [MOD pk.n] ↔
      y ^ pk.e.val ≡ w * (m * r ^ pk.e.val) [MOD pk.n] := by
    rw [← ZMod.natCast_eq_natCast_iff] at *
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast at *
    exact ⟨fun e => by rw [e, ← mul_assoc, mul_comm (w : ZMod pk.n), hw, one_mul], fun e => by rw [e, ← mul_assoc, hw, one_mul]⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (inverse_mod_isSome.trans (decide_eq_true cx))
  refine ⟨⟨x, Nat.pos_of_ne_zero (by rintro rfl; simp at cx; omega), lt⟩,
    ⟨i, Blind_eq_some.2 ⟨m', hm', cm', inverse_mod_eq_some.1 hi, hb.trans ((key x).2 root)⟩⟩, ?_⟩
  rintro y ⟨_, hy⟩
  obtain ⟨m'', hm'', -, -, hy⟩ := Blind_eq_some.1 hy
  obtain rfl := Option.mem_unique hm' hm''
  have : RSAEP pk y = some (w * (m * r ^ pk.e.val) % pk.n) := by
    rw [RSAEP_eq, if_yes y.2.2, (key y).1 (hb.symm.trans hy)]
  exact Subtype.ext (Option.some.inj ((RSADP_RSAEP h this).symm.trans hx))

/-- With a key pair, a run fails only in `Prepare` or `Blind`. -/
theorem protocol_isSome (h : KeyPair pk sk) {V : Variant} {random salt} : (protocol V pk sk msg random salt r).isSome ↔
    ∃ input_msg ∈ V.preparation.Prepare msg random, (Blind V.toParameters pk input_msg salt r).isSome := by
  simp only [Blind_isSome]
  simp only [Option.isSome_iff_exists, Prod.exists, protocol_eq_some h, sign_iff h, Option.mem_def]
  refine exists_congr fun input_msg => ⟨?_, ?_⟩
  · rintro ⟨sig, e, ⟨m, hm, hs⟩, co, cr⟩
    exact ⟨e, ⟨m, hm, (root_coprime hs).1 co⟩, cr⟩
  · rintro ⟨e, ⟨m, hm, co⟩, cr⟩
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (RSADP_I2OSP sk ((encoded_lt hm).trans_eq h.n_eq.symm))
    obtain ⟨s, hs, -⟩ := Option.bind_eq_some_iff.1 hX
    rw [RSADP_eq_some h] at hs
    obtain ⟨sig, hsig⟩ := I2OSP_k (RSAEP_lt hs).1
    rw [← I2OSP_eq_some.1 hsig] at hs
    exact ⟨sig, e, ⟨m, hm, hs⟩, (root_coprime hs).2 co, cr⟩

/-- 6.1: the inversion in `Blind` fails only if `r` reveals a factor of `n`. -/
theorem blinding_error (e : inverse_mod r pk.n = none) : 1 < r.val.gcd pk.n ∧ r.val.gcd pk.n < pk.n := by
  have : ¬r.val.gcd pk.n = 1 := by simpa [e, is_coprime] using inverse_mod_isSome (x := r) (n := pk.n)
  have := Nat.gcd_pos_of_pos_right r pk.n.2
  exact ⟨by omega, (Nat.gcd_le_left _ r.2.1).trans_lt r.2.2⟩

/-- 5: the output of this variant does not depend on the random values. -/
theorem deterministic (h : KeyPair pk sk) {random random' salt salt' r' out out'}
    (e : protocol RSABSSA_SHA384_PSSZERO_Deterministic pk sk msg random salt r = some out)
    (e' : protocol RSABSSA_SHA384_PSSZERO_Deterministic pk sk msg random' salt' r' = some out') : out = out' := by
  obtain ⟨p, s, -⟩ := (protocol_eq_some h).1 e
  obtain ⟨p', s', -⟩ := (protocol_eq_some h).1 e'
  have m : out.1 = out'.1 := Option.some.inj (p.symm.trans p')
  obtain ⟨_, hm, -⟩ := (sign_iff h).1 s
  obtain ⟨_, hm', -⟩ := (sign_iff h).1 s'
  obtain ⟨salt, rfl⟩ := salt_isSome hm
  obtain ⟨salt', rfl⟩ := salt_isSome hm'
  obtain rfl : salt = salt' := Vector.ext nofun
  exact Prod.ext m (Vector.toList_inj.1 (Option.some.inj (s.symm.trans (m ▸ s'))))

/-- 5: the output determines the salt and the prefix, so that it varies with them in the other three variants. -/
theorem not_deterministic (h : KeyPair pk sk) {V : Variant} {random random' salt salt' r' out}
    (e : protocol V pk sk msg random salt r = some out) (e' : protocol V pk sk msg random' salt' r' = some out) :
    salt = salt' ∧ (V.preparation = .randomized → random = random') := by
  obtain ⟨p, s, -⟩ := (protocol_eq_some h).1 e
  obtain ⟨p', s', -⟩ := (protocol_eq_some h).1 e'
  obtain ⟨m, hm, hs⟩ := (sign_iff h).1 s
  obtain ⟨m', hm', hs'⟩ := (sign_iff h).1 s'
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  refine ⟨encoded_inj hm hm', fun v => ?_⟩
  rw [v] at p p'
  obtain _ | random := random <;> obtain _ | random' := random' <;> try contradiction
  simpa [Preparation.Prepare, PrepareRandomize, Vector.toList_inj] using p.trans p'.symm

/-- The hypotheses above can be met: each variant has a run that ends with a signature. -/
theorem witness : ∀ V ∈ [RSABSSA_SHA384_PSS_Randomized, RSABSSA_SHA384_PSSZERO_Randomized,
      RSABSSA_SHA384_PSS_Deterministic, RSABSSA_SHA384_PSSZERO_Deterministic],
    ∃ pk sk msg random salt r, KeyPair pk sk ∧ (protocol V pk sk msg random salt r).isSome := by
  let pk : PublicKey := ⟨⟨Kernel.primes.prod, by decide +kernel⟩, ⟨65537, by omega⟩⟩
  have : pk.Valid Kernel.primes := by
    refine ⟨⟨by decide, by decide +kernel, ?_, by dsimp only⟩, by decide +kernel⟩
    simp only [Kernel.primes, List.forall_mem_cons, isPrime_iff, Rfc7748.primes25519, Rfc7748.primes448, true_and]
    decide +kernel
  obtain ⟨K, hP, hK, -⟩ := this.exists_key
  have h : KeyPair pk K.firstForm := hP ▸ hK.keyPair.1
  have run (V : Variant) (msg) (e : V.preparation.Prepare msg (some (.replicate 32 0)) = some (.replicate 32 0))
      (mgf : V.MGF = MGF1 V.Hash) (co : Kernel.common V.Hash V.salt_len V.takes = some 1) :
      ∃ pk sk msg random salt r, KeyPair pk sk ∧ (protocol V pk sk msg random salt r).isSome := by
    obtain ⟨EM, e', co⟩ := Option.map_eq_some_iff.1 co
    exact ⟨pk, _, msg, _, _, ⟨1, le_rfl, by decide +kernel⟩, h, (protocol_isSome h).2 ⟨_, e, Blind_isSome.2
      ⟨⟨_, Option.map_eq_some_iff.2 ⟨EM, mgf ▸ e', rfl⟩, co⟩, Nat.coprime_one_left _⟩⟩⟩
  simp only [List.forall_mem_cons]
  exact ⟨run _ [] rfl rfl Kernel.coprime.1, run _ [] rfl rfl Kernel.coprime.2, run _ _ rfl rfl Kernel.coprime.1,
    run _ _ rfl rfl Kernel.coprime.2, nofun⟩

end Standards.Rfc9474
