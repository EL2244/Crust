import Standards.Sp800135.Lemmas
import Standards.Sp800135Second

/-! The two texts of SP 800-135 define the same functions. Each theorem has the name of a definition in the first
text. Where that has a precondition, the theorem says that the second text then gives the same value. -/
namespace Standards.Sp800135Second.Agree
open Sp800135 (ApprovedHash leftmost terms getElem_terms)
variable {α : Type} {h n N : Nat}

/-- Proves a bound on the length of a concatenation. -/
local macro "lengths" : tactic => `(tactic| (
  simp only [List.length_append, Vector.length_toList, Sp800135.length_octet, List.length_singleton]; omega))

/-! ## Results and slices -/

@[simp] theorem ok_bind {β : Type} (a : α) (f : α → Result β) : (Except.ok a >>= f) = f a := rfl
@[simp] theorem error_bind {β : Type} (e) (f : α → Result β) : (Except.error e >>= f) = .error e := rfl
@[simp] theorem map_ok {β : Type} (a : α) (f : α → β) : f <$> (Except.ok a : Result α) = .ok (f a) := rfl
@[simp] theorem map_error {β : Type} (e) (f : α → β) : f <$> (Except.error e : Result α) = .error e := rfl
@[simp] theorem pure_eq (a : α) : (pure a : Result α) = .ok a := rfl
@[simp] theorem spell_bytes (X : Bytes) : spell (α := Byte) X = X := rfl
@[simp] theorem spell_bits (X : Bytes) : spell (α := Bool) X = bitsOfBytesMsb X := rfl

theorem require_yes {c : Prop} [Decidable c] (hc : c) (e) : require c e = .ok () := if_yes hc ..
theorem require_no {c : Prop} [Decidable c] (hc : ¬c) (e) : require c e = .error e := if_no hc ..

/-- `T` holds the first blocks of `K`. -/
abbrev Begins (K : Blocks α h) (T : Vector (Vector α h) N) : Prop := ∀ i (hi : i < N), K i = .ok T[i]

theorem slice_flatten [NeZero h] {K : Blocks α h} {T : Vector (Vector α h) N} (hT : Begins K T) (a n : Nat)
    (hn : a + n ≤ N * h) : K.slice a n = .ok (first n (T.flatten.toList.drop a)) := by
  have lt (j : Fin n) : (a + j) / h < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  simp only [Blocks.slice, Blocks.letter, hT _ (lt _), map_ok]
  refine Vector.ofFnM_pure.trans (congrArg _ (Vector.ext fun j hj => ?_))
  simp

theorem slice_leftmost [NeZero h] {K : Blocks α h} {T : Vector (Vector α h) (ceilDiv N h)} (hT : Begins K T)
    (a n : Nat) (hn : a + n ≤ N) : K.slice a n = .ok (first n ((leftmost N T).toList.drop a)) := by
  rw [slice_flatten hT a n (Nat.le_trans hn (le_ceilDiv_mul ..))]
  refine congrArg _ (Vector.ext fun j hj => ?_)
  simp [leftmost]

theorem first_self (X : Vector α n) (hn) : first n (X.toList.drop 0) hn = X := by ext; simp

theorem slice_zero [NeZero h] {K : Blocks α h} {T : Vector (Vector α h) (ceilDiv n h)} (hT : Begins K T) :
    K.slice 0 n = .ok (leftmost n T) := by rw [slice_leftmost hT 0 n (by omega), first_self]

theorem Begins.bits {K : Blocks Byte h} {T : Vector (Vector Byte h) N} (hT : Begins K T) :
    Begins K.bits (T.map fun b => first (8 * h) (bitsOfBytesMsb b.toList)) := fun i hi => by
  simp [Blocks.bits, hT i hi]

theorem ofFnM_error {f : Fin n → Result α} {i e} (hi : f i = .error e) : (Vector.ofFnM f).toOption = none := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    cases hf : Vector.ofFnM fun i : Fin n => f i.castSucc with
    | error => rfl
    | ok =>
      induction i using Fin.lastCases with
      | last => simp [hi, Except.toOption]
      | cast i => cases hf ▸ ih (f := fun i => f i.castSucc) hi

/-- A slice needs each of the blocks that it meets. -/
theorem slice_error [NeZero h] {K : Blocks α h} {i e} (hi : i < ceilDiv n h) (hK : K i = .error e) :
    (K.slice 0 n).toOption = none :=
  ofFnM_error (i := ⟨i * h, Sp800135.mul_lt_of_lt_ceilDiv hi⟩) (e := e) (by
    simp [Blocks.letter, Nat.mul_div_cancel _ (Nat.pos_of_neZero h), hK])

theorem ofFnM_none {f : Fin n → Option α} {i} (hi : f i = none) : Vector.ofFnM f = none := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    induction i using Fin.lastCases with
    | last => simp [hi]
    | cast i => simp [ih (f := fun i => f i.castSucc) hi]

theorem slice_toOption [NeZero h] (K : Blocks α h) (n : Nat) : (K.slice 0 n).toOption =
    (Vector.ofFnM fun i : Fin (ceilDiv n h) => (K i).toOption).map (leftmost n) := by
  by_cases all : ∀ i : Fin (ceilDiv n h), ∃ b, K i = .ok b
  · obtain ⟨T, hT⟩ := Classical.skolem.1 all
    rw [slice_zero (T := .ofFn T) fun i hi => by simpa using hT ⟨i, hi⟩]
    simp only [hT, Except.toOption, ← Option.pure_def, Vector.ofFnM_pure]; rfl
  · obtain ⟨i, hi⟩ := Classical.not_forall.1 all
    cases hK : K i with
    | ok b => exact (hi ⟨b, hK⟩).elim
    | error e => rw [slice_error i.isLt hK, ofFnM_none (i := i) (by rw [hK]; rfl)]; rfl

theorem feedback_begins {f : Digest α h} {S} {T : Vector (Vector α h) N}
    (h0 : ∀ hi : 0 < N, S 0 >>= f = .ok T[0])
    (h1 : ∀ i (hi : i + 1 < N), (S (i + 1) >>= fun s => f (T[i].toList ++ s)) = .ok T[i + 1]) :
    Begins (feedback f S) T := fun i hi => by
  induction i with
  | zero => exact h0 hi
  | succ i ih => rw [feedback, ih (by omega)]; exact h1 i hi

/-! ## 3 Symbols and operations -/

theorem digits_eq (k x : Nat) : digits k x = bytesBE (.ofNat (8 * k) x) := by
  ext i hi j hj
  have : 256 ^ (k - 1 - i) = 2 ^ (8 * (k - 1 - i)) := by rw [Nat.pow_mul]
  simp [digits, bytesBE, bytesLE, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, this, Nat.testBit_div_two_pow, hj,
    Nat.add_comm]
  omega

theorem field_eq {k x : Nat} (hx : x < 2 ^ (8 * k)) (e) : field k x e = .ok (bytesBE (.ofNatLT x hx)) := by
  simp [field, require_yes (show x < 256 ^ k by rwa [Nat.pow_mul] at hx), digits_eq, BitVec.ofNatLT_eq_ofNat]

theorem octet (x : Byte) : spell [x] = Sp800135.octet x := List.append_nil _

theorem octet_digits (x : Nat) : bitsOfBytesMsb (digits 1 x).toList = Sp800135.octet (.ofNat 8 x) := by
  rw [digits_eq, bitsOfBytesMsb_bytesBE]; rfl

theorem hash_eq (H : Hash) {M} (h) : hash H M = .ok (H M h) := dif_yes h ..
theorem hmac_eq (H : Hash) {K text} (h) : hmac H K text = .ok (Rfc2104.HMAC H K text h) := dif_yes h ..

variable (H : ApprovedHash)

theorem HMAC {K text} (h) : hmacBits (@H.HASH) K text = .ok (Sp800135.HMAC H K text h) := by
  have := H.sizes
  exact dif_yes (by omega) ..

/-- The precondition of `HMAC` is no stronger than it has to be. -/
theorem HMAC.refused {K text} (h : ¬(K.length < 2 ^ H.B ∧ 8 * H.B + text.length < 2 ^ H.B)) :
    hmacBits (@H.HASH) K text = .error .input :=
  dif_no (by omega) ..

/-! ## 4.1 Internet Key Exchange -/

section
variable (x : IKEv1.Phase1 Bool)

theorem IKEv1.SKEYID_signature (h) : IKEv1.SKEYID (hmacBits @H.HASH) x .signatures =
    .ok (Sp800135.IKEv1.SKEYID_signature H x.Ni_b x.Nr_b x.gxy h) := HMAC ..

theorem IKEv1.SKEYID_encryption (h) : IKEv1.SKEYID (hmacBits @H.HASH) x (.publicKeyEncryption (hashBits @H.HASH)) =
    .ok (Sp800135.IKEv1.SKEYID_encryption H x.Ni_b x.Nr_b x.CKY_I x.CKY_R h) := by
  rw [IKEv1.SKEYID, hashBits, dif_yes (by simpa using h.1)]
  exact HMAC H (by have := H.sizes; bound)

theorem IKEv1.SKEYID_preshared (key h) : IKEv1.SKEYID (hmacBits @H.HASH) x (.preSharedKey key) =
    .ok (Sp800135.IKEv1.SKEYID_preshared H key x.Ni_b x.Nr_b h) := HMAC ..

theorem IKEv1.SKEYID_dae (SKEYID : Vector Bool (8 * H.L)) (h) :
    let (d, a, e) := Sp800135.IKEv1.SKEYID_dae H SKEYID x.gxy x.CKY_I x.CKY_R h
    IKEv1.SKEYID_d (hmacBits @H.HASH) x SKEYID = .ok d ∧ IKEv1.SKEYID_a (hmacBits @H.HASH) x SKEYID = .ok a ∧
      IKEv1.SKEYID_e (hmacBits @H.HASH) x SKEYID = .ok e := by
  have := feedback_begins (f := hmacBits (@H.HASH) SKEYID)
    (S := fun i => pure (x.gxy ++ x.CKY_I ++ x.CKY_R ++ spell (digits 1 i)))
    (T := let (d, a, e) := Sp800135.IKEv1.SKEYID_dae H SKEYID x.gxy x.CKY_I x.CKY_R h; #v[d, a, e])
    (fun _ => by simp only [pure_eq, ok_bind, spell_bits, octet_digits]; exact HMAC H (by lengths)) fun i hi => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals simp only [pure_eq, ok_bind, spell_bits, octet_digits, ← List.append_assoc]; exact HMAC H (by lengths)
  exact ⟨this 0 (by omega), this 1 (by omega), this 2 (by omega)⟩

end

theorem IKEv1.KEYMAT (SKEYID_d : Vector Bool (8 * H.L)) (q : IKEv1.QuickMode Bool) (n h) :
    (IKEv1.KEYMAT (hmacBits @H.HASH) SKEYID_d q).slice 0 n =
      .ok (Sp800135.IKEv1.KEYMAT H SKEYID_d q.gqm.toList.flatten q.protocol q.SPI q.Ni_b q.Nr_b n h) := by
  refine slice_zero (feedback_begins (fun _ => ?_) fun i _ => ?_) <;> (conv => rhs; rw [getElem_terms]) <;>
    simp only [pure_eq, ok_bind, octet, ← List.append_assoc] <;> exact (HMAC H (by lengths)).trans (by simp)

theorem IKEv1.Ka (SKEYID_e : Vector Bool (8 * H.L)) (n) :
    (IKEv1.Ka (hmacBits @H.HASH) SKEYID_e).slice 0 n = .ok (Sp800135.IKEv1.Ka H SKEYID_e n) := by
  have := H.sizes
  refine slice_zero (feedback_begins (fun _ => ?_) fun i _ => ?_) <;> (conv => rhs; rw [getElem_terms]) <;>
    simp only [pure_eq, ok_bind, octet, List.append_nil] <;> exact (HMAC H (by lengths)).trans (by simp)

theorem IKEv1.encryption_key (SKEYID_e : Vector Bool (8 * H.L)) (n) :
    IKEv1.cipherKey (hmacBits @H.HASH) SKEYID_e n = .ok (Sp800135.IKEv1.encryption_key H SKEYID_e n) := by
  simp only [IKEv1.cipherKey, Sp800135.IKEv1.encryption_key, Vector.length_toList]
  split
  · rfl
  · exact IKEv1.Ka ..

theorem IKEv1.Ke (N_b CKY n h) :
    IKEv1.Ke (hmacBits @H.HASH) N_b CKY n = .ok (Sp800135.IKEv1.Ke H N_b CKY n h) := by
  rw [Sp800135Second.IKEv1.Ke, HMAC H h, ok_bind]
  exact IKEv1.encryption_key ..

theorem IKEv2.shared_secret (p) (g : Fin p) :
    (IKEv2.sharedSecret p g).toList = Sp800135.IKEv2.shared_secret p g g.isLt := by
  rw [IKEv2.sharedSecret, digits_eq, Sp800135.IKEv2.shared_secret, BitVec.ofNatLT_eq_ofNat,
    show ceilDiv (p.log2 + 1) 8 = p.log2 / 8 + 1 by simp only [ceilDiv]; omega]

theorem IKEv2.SKEYSEED (x : IKEv2.Exchange Bool) (h) :
    IKEv2.SKEYSEED (hmacBits @H.HASH) x = .ok (Sp800135.IKEv2.SKEYSEED H x.Ni x.Nr x.gir h) := HMAC ..

theorem IKEv2.SKEYSEED_rekey (SK_d : Vector Bool (8 * H.L)) (x : IKEv2.Exchange Bool) (h) :
    IKEv2.SKEYSEED.rekeyed (hmacBits @H.HASH) SK_d x = .ok (Sp800135.IKEv2.SKEYSEED_rekey H SK_d x.gir x.Ni x.Nr h) :=
  HMAC H (by have := H.sizes; lengths)

theorem IKEv2.prf_plus (K S N hN h) (a n) (hn : a + n ≤ N) : (IKEv2.prfPlus (hmacBits @H.HASH) K S).slice a n =
    .ok (first n ((Sp800135.IKEv2.prf_plus H K S N hN h).toList.drop a)) := by
  have := ceilDiv_le hN
  refine slice_leftmost (feedback_begins (fun _ => ?_) fun i _ => ?_) _ _ hn <;>
    (conv => rhs; rw [getElem_terms]) <;> rw [field_eq (by omega)] <;>
    simp only [pure_eq, ok_bind, spell_bits, bitsOfBytesMsb_bytesBE, ← List.append_assoc] <;>
    refine (HMAC H (by lengths)).trans (by simp [Sp800135.octet])

/-- The limit of `prf_plus` is where the second text ends. -/
theorem IKEv2.prf_plus.refused [NeZero h] [Letters α] (prf : Prf α h) (K S n) (hn : 255 * h < n) :
    ((IKEv2.prfPlus prf K S).slice 0 n).toOption = none := by
  have lt : 255 < ceilDiv n h := Nat.lt_of_not_le fun le => by
    have := Nat.le_trans (le_ceilDiv_mul n h) (Nat.mul_le_mul_right h le); omega
  cases e : IKEv2.prfPlus prf K S 254 with
  | error r => exact slice_error (i := 254) (by omega) e
  | ok b => exact slice_error (e := .output) lt (by rw [IKEv2.prfPlus, feedback, ← IKEv2.prfPlus, e]; rfl)

theorem IKEv2.keys (SKEYSEED Ni Nr gir) (SPIi SPIr : Vector Bool (8 * 8)) (a e hn h) :
    let k := Sp800135.IKEv2.keys H SKEYSEED Ni Nr SPIi SPIr a e hn h
    IKEv2.keys (hmacBits @H.HASH) a e SKEYSEED ⟨Ni, Nr, gir, bytesOfBitsMsb SPIi, bytesOfBitsMsb SPIr⟩ =
      .ok ⟨k.SK_d, k.SK_pi, k.SK_pr, k.SK_ai, k.SK_ar, k.SK_ei, k.SK_er⟩ := by
  have S := IKEv2.prf_plus H SKEYSEED (Ni ++ Nr ++ SPIi ++ SPIr) _ hn (by bound)
  simp only [Sp800135Second.IKEv2.keys, IKEv2.material, spell_bits, bitsOfBytesMsb_append,
    bitsOfBytesMsb_bytesOfBitsMsb, ← List.append_assoc]
  rw [S _ _ (by omega), S _ _ (by omega), S _ _ (by omega), S _ _ (by omega), S _ _ (by omega), S _ _ (by omega),
    S _ _ (by omega)]
  simp only [ok_bind, pure_eq, Sp800135.IKEv2.keys, Nat.two_mul, ← Nat.add_assoc, List.drop_zero]
  congr 4; omega

theorem IKEv2.KEYMAT (SK_d : Vector Bool (8 * H.L)) (gir : Option Bits) (Ni Nr n hn h) :
    (IKEv2.KEYMAT (hmacBits @H.HASH) SK_d gir Ni Nr).slice 0 n =
      .ok (Sp800135.IKEv2.KEYMAT H SK_d gir.toList.flatten Ni Nr n hn h) :=
  (IKEv2.prf_plus H _ _ n hn (by bound) 0 n (by omega)).trans (congrArg _ (first_self ..))

theorem IKEv2.childKeys (SK_d : Vector Bool (8 * H.L)) (gir : Option Bits) (Ni Nr N hN h e a) (hn : 2 * e + 2 * a ≤ N) :
    let k := Sp800135.IKEv2.childKeys e a (Sp800135.IKEv2.KEYMAT H SK_d gir.toList.flatten Ni Nr N hN h)
    let T := Sp800135Second.IKEv2.KEYMAT (hmacBits @H.HASH) SK_d gir Ni Nr
    IKEv2.childKeys e a T .initiator = .ok (k.encryption_i, k.integrity_i) ∧
    IKEv2.childKeys e a T .responder = .ok (k.encryption_r, k.integrity_r) := by
  have S := IKEv2.prf_plus H SK_d (gir.toList.flatten ++ Ni ++ Nr) N hN (by lengths)
  constructor <;> simp only [Sp800135Second.IKEv2.childKeys, Sp800135Second.IKEv2.KEYMAT] <;>
    rw [S _ _ (by omega), S _ _ (by omega)] <;>
    simp only [ok_bind, pure_eq, Sp800135.IKEv2.childKeys, Sp800135.IKEv2.KEYMAT, Nat.zero_add, List.drop_zero]

/-! ## 4.2 Transport Layer Security -/

section
open Sp800135.TLS (limited)
variable (G : Hash) (MD5 : Bytes → Vector Byte 16)

theorem TLS.pre_master_secret : TLS.stripped = Sp800135.TLS.pre_master_secret := rfl

theorem TLS.A (secret seed n h i) (hi : i < n) :
    TLS.A G secret seed (i + 1) = .ok (Sp800135.TLS.A G secret seed n h)[i].toList := by
  have := G.sizes
  induction i with
  | zero => simp [Sp800135Second.TLS.A, Nat.repeat, hmac_eq G h, Sp800135.TLS.getElem_A_zero]
  | succ i ih =>
    rw [Sp800135Second.TLS.A, Nat.repeat, ← Sp800135Second.TLS.A, ih (by omega), ok_bind, hmac_eq G (by lengths),
      Sp800135.TLS.getElem_A_succ]; rfl

theorem TLS.P_hash (secret seed N h a n) (hn : a + n ≤ N) : (TLS.P_hash G secret seed).slice a n =
    .ok (first n ((Sp800135.TLS.P_hash G secret seed N h).toList.drop a)) := by
  refine slice_leftmost (fun i hi => ?_) _ _ hn
  rw [Sp800135Second.TLS.P_hash, TLS.A G _ _ _ (by omega) i hi, ok_bind, hmac_eq G (by lengths), Vector.getElem_map]

theorem TLS.ascii (label h) : ascii label = Sp800135.TLS.ascii label h := by
  simp [Sp800135Second.ascii, Sp800135.TLS.ascii, BitVec.ofNatLT_eq_ofNat]

theorem TLS.S1 (secret) : (TLS.S1 secret).toList = Sp800135.TLS.S1 secret :=
  List.ext_getElem (Vector.length_toList.trans Vector.length_toList.symm) fun _ _ _ => by simp [Sp800135Second.TLS.S1, Sp800135.TLS.S1]

theorem TLS.S2 (secret) : (TLS.S2 secret).toList = Sp800135.TLS.S2 secret :=
  List.ext_getElem (Vector.length_toList.trans Vector.length_toList.symm) fun _ _ _ => by
    simp [Sp800135Second.TLS.S2, Sp800135.TLS.S2, show secret.length - ceilDiv secret.length 2 = secret.length / 2 by
      simp [ceilDiv]; omega]

/-- The PRF of version `v` is `P`. -/
abbrev TLS.PRF (v : TLS.Version) {s t : Nat} (P : Sp800135.TLS.PRF s t) : Prop :=
  ∀ secret label seed N h a n, (hn : a + n ≤ N) →
    Sp800135Second.TLS.PRF v secret label seed a n = .ok (first n ((P secret label seed N h).toList.drop a))

theorem TLS.PRF_10 : TLS.PRF (.tls10 (limited MD5)) (@Sp800135.TLS.PRF_10 MD5) := fun secret label seed N h a n hn => by
  simp only [Sp800135Second.TLS.PRF, TLS.S1, TLS.S2]
  rw [TLS.P_hash _ _ _ N (by rw [Vector.length_toList]; simp [ceilDiv]; omega) a n hn,
    TLS.P_hash _ _ _ N (by rw [Vector.length_toList]; simp [ceilDiv]; omega) a n hn]
  refine congrArg _ (Vector.ext fun j hj => ?_)
  have xor {k} (X Y : Vector Byte k) (i : Nat) (hi : i < k) : (X ^^^ Y)[i] = X[i] ^^^ Y[i] :=
    Vector.getElem_zipWith (f := (· ^^^ ·)) hi
  simp only [Sp800135.TLS.PRF_10, xor, getElem_first, List.getElem_drop, Vector.getElem_toList]

theorem TLS.PRF_12 : TLS.PRF (.tls12 G) (@Sp800135.TLS.PRF_12 G) := fun _ _ _ N _ a n hn => TLS.P_hash G _ _ N _ a n hn

variable {v : TLS.Version} {s t : Nat} {P : Sp800135.TLS.PRF s t} (hP : TLS.PRF v @P)
include hP

theorem TLS.master_secret (pms) (r : TLS.Randoms) (h) :
    TLS.master_secret v pms r = .ok (Sp800135.TLS.master_secret (@P) pms r.client r.server h) := by
  rw [Sp800135Second.TLS.master_secret, TLS.ascii _ (by decide), hP _ _ _ 48 (by simpa using h) _ _ (by omega), first_self]
  rfl

theorem TLS.extended_master_secret (pms session_hash h) : TLS.extended_master_secret v pms session_hash =
    .ok (Sp800135.TLS.extended_master_secret (@P) pms session_hash h) := by
  rw [Sp800135Second.TLS.extended_master_secret, TLS.ascii _ (by decide), hP _ _ _ 48 (by simpa using h) _ _ (by omega),
    first_self]
  rfl

theorem TLS.key_block (ms) (r : TLS.Randoms) (N h a n) (hn : a + n ≤ N) : TLS.key_block v ms r a n =
    .ok (first n ((Sp800135.TLS.key_block (@P) ms r.server r.client N h).toList.drop a)) := by
  rw [Sp800135Second.TLS.key_block, TLS.ascii _ (by decide), hP _ _ _ N (by simpa using h) _ _ hn]
  rfl

theorem TLS.partition (m e iv ms) (r : TLS.Randoms) (N h) (hN : 2 * m + 2 * e + 2 * iv ≤ N) :
    let k := Sp800135.TLS.partition m e iv (Sp800135.TLS.key_block (@P) ms r.server r.client N h)
    TLS.writeKeys v m e iv ms r .client = .ok (k.client_write_MAC_key, k.client_write_key, k.client_write_IV) ∧
    TLS.writeKeys v m e iv ms r .server = .ok (k.server_write_MAC_key, k.server_write_key, k.server_write_IV) := by
  have S := TLS.key_block hP ms r N h
  constructor <;> simp only [TLS.writeKeys, TLS.ConnectionEnd.offset] <;>
    rw [S _ _ (by omega), S _ _ (by omega), S _ _ (by omega)] <;>
    simp only [ok_bind, pure_eq, Sp800135.TLS.partition, Nat.two_mul, ← Nat.add_assoc, Nat.add_zero, List.drop_zero]

omit hP

theorem TLS.session_hash_10 (M h) :
    (TLS.Version.tls10 (limited MD5)).hash M = .ok (Sp800135.TLS.session_hash_10 MD5 M h).toList := by
  rw [TLS.Version.hash, hash_eq (limited MD5) h, hash_eq Fips180.SHA1.bytes h]
  simp only [ok_bind, pure_eq, Sp800135.TLS.session_hash_10, Vector.toList_append]

theorem TLS.session_hash_12 (M h) :
    (TLS.Version.tls12 G).hash M = .ok (Sp800135.TLS.session_hash_12 G M h).toList := by
  simp [TLS.Version.hash, hash_eq G h, Sp800135.TLS.session_hash_12]

end

/-! ## 5.1 ANS X9.42 and ANS X9.63 -/

theorem Rfc2631.KM (G : Hash) (ZZ info n hn) : ((counted G ZZ info).slice 0 n).toOption =
    Sp800135.Rfc2631.KM G ZZ (fun counter => (info (bytesBE (n := 4) counter)).toOption) n hn := by
  have := ceilDiv_le hn
  rw [slice_toOption, Sp800135.Rfc2631.KM, Option.map_eq_bind]
  congr 2; funext i
  rw [counted, field_eq (by omega), ok_bind]
  cases info _ with
  | error => rfl
  | ok X =>
    show (hash G (ZZ ++ X)).toOption = dite ..
    unfold hash; split <;> rfl

theorem toOption_encoded (X) : (encoded X).toOption = X := by cases X <;> rfl

theorem Rfc2631.OtherInfo (G : Hash) (ZZ algorithm) (partyAInfo : Option (Vector Byte 64)) (n hn rest)
    (hR : X690.encodeAll (partyAInfo.toList.map (fun x => .tagged 0 (.octetString x)) ++
      [.tagged 2 (.octetString (bytesBE (n := 4) (.ofNatLT (8 * n) hn)))]) = some rest) :
    ((X942.der G ZZ algorithm rest).slice 0 n).toOption = Sp800135.Rfc2631.KEK G ZZ algorithm partyAInfo n hn := by
  refine (Rfc2631.KM _ _ _ _ _).trans (congrArg (Sp800135.Rfc2631.KM _ _ · _ _) (funext fun c => ?_))
  simp only [Sp800135.Rfc2631.OtherInfo, Sp800135.Rfc2631.KeySpecificInfo, List.cons_append, List.nil_append]
  generalize X690.Value.sequence [_, _] = keyInfo
  rw [X690.Value.encode, X690.Value.encode, X690.Value.contents, X690.encodeAll, hR]
  cases keyInfo.contents with
  | none => rfl
  | some C =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases X690.encoding keyInfo.identifier C with
    | none => rfl
    | some => exact toOption_encoded _

theorem Rfc2631.KEK (ZZ algorithm partyAInfo n hn) : (X942.KEK ZZ algorithm partyAInfo n).toOption =
    Sp800135.Rfc2631.KEK Fips180.SHA1.bytes ZZ algorithm partyAInfo n hn := by
  rw [X942.KEK, field_eq hn, ok_bind]
  generalize hR : X690.encodeAll _ = R
  obtain ⟨rest, rfl⟩ : ∃ rest, R = some rest := by
    subst hR; cases partyAInfo <;> simp [X690.encodeAll, X690.Value.contents, X690.encoding, X690.lengthOctets]
  exact Rfc2631.OtherInfo _ _ _ _ _ _ _ hR

/-- SEC 1 takes a hash function with `hashmaxlen` as its limit. -/
abbrev narrowed (G : Hash) (h : G.B + G.L < G.max - 1) : Hash :=
  ⟨G.B, G.L, G.max - 1, fun M _ => G M (by omega), by have := G.sizes; omega⟩

theorem ANSI_X9_63_KDF (G : Hash) (h Z n info) :
    (X963 G Z n info).toOption = Sec1.ANSI_X9_63_KDF (narrowed G h) Z n info := by
  simp only [X963, Sec1.ANSI_X9_63_KDF]
  split
  · rw [require_yes ‹_›, ok_bind]
    split
    · have : ceilDiv n G.L ≤ 2 ^ 32 - 1 := ceilDiv_le (Nat.mul_comm .. ▸ Nat.le_of_lt ‹_›)
      rw [require_yes ‹_›, ok_bind, slice_zero (T := .ofFn fun i => G (Z ++ Sec1.integerToOctets (i + 1) 4 ++ info) (by lengths))]
      · rfl
      · intro i hi
        rw [concatenation, counted, field_eq (by omega), ok_bind, pure_eq, ok_bind, hash_eq G (by lengths)]
        simp [Sec1.integerToOctets]
    · rw [require_no ‹_›]; rfl
  · rw [require_no ‹_›]; rfl

/-! ## 5.2 Secure Shell -/

section
open Sp800135.SSH.Rfc4253

theorem toList_digits_succ (k x : Nat) : (digits (k + 1) x).toList = (digits k (x / 256)).toList ++ [.ofNat 8 x] := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [digits, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_append, Vector.length_toList]
  split
  · rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show k + 1 - 1 - i = (k - 1 - i).succ by omega]
  · simp at hi; simp [show k - i = 0 by omega]

theorem log2_step (m : Nat) : (m.log2 + 1) / 8 = if m < 128 then 0 else ((m / 256).log2 + 1) / 8 + 1 := by
  by_cases h0 : m = 0
  · simp [h0]
  split
  · have := (Nat.log2_lt h0 (k := 7)).2 (by omega); omega
  by_cases h1 : m / 256 = 0
  · rw [h1, (Nat.log2_eq_iff h0 (k := 7)).2 (by omega)]; simp
  · have := Nat.log2_self_le h1
    have := Nat.lt_log2_self (n := m / 256)
    rw [(Nat.log2_eq_iff h0 (k := (m / 256).log2 + 8)).2 (by simp only [Nat.pow_succ] at *; omega)]; omega

/-- `size`, but for zero. -/
def width (x : Int) : Nat := ((if x < 0 then -x - 1 else x).toNat.log2 + 1) / 8 + 1

theorem twosComplement (x : Int) :
    X690.twosComplement x = (digits (width x) (x % 256 ^ width x).toNat).toList := by
  have low (k : Nat) (x : Int) : BitVec.ofNat 8 (x % 256 ^ (k + 1)).toNat = .ofInt 8 x := by
    have := Int.emod_nonneg x (Int.pow_ne_zero (n := 256) (m := k + 1) (by omega))
    have := Int.emod_emod_of_dvd x (Int.dvd_mul_left (256 ^ k) 256)
    rw [Int.pow_succ] at *
    generalize x % (256 ^ k * 256) = y at *
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  fun_induction X690.twosComplement x with
  | case1 x h =>
    have : width x = 0 + 1 := by rw [width, log2_step, if_yes (by split <;> omega)]
    rw [this, toList_digits_succ, low]; rfl
  | case2 x h ih =>
    have : width x = width (x / 256) + 1 := by
      rw [width, log2_step, if_no (by split <;> omega), width]
      rw [show (if x < 0 then -x - 1 else x).toNat / 256 = (if x / 256 < 0 then -(x / 256) - 1 else x / 256).toNat by
        split <;> split <;> omega]
    rw [this, toList_digits_succ, low, ih]
    generalize width (x / 256) = k
    have pos : (0 : Int) < 256 ^ k := Int.pow_pos (by omega)
    have e : x % (256 ^ k * 256) = 256 * (x / 256 % 256 ^ k) + x % 256 := by
      have h1 := Int.emod_add_mul_ediv (x / 256) (256 ^ k)
      have h2 := Int.emod_lt_of_pos (x / 256) pos
      have h3 := Int.emod_nonneg (x / 256) (Int.ne_of_gt pos)
      refine ((Int.ediv_emod_unique (q := x / 256 / 256 ^ k) (by omega)).2 ⟨?_, by omega, by omega⟩).2
      rw [Int.mul_right_comm]; omega
    have := Int.emod_nonneg (x / 256) (Int.ne_of_gt pos)
    rw [Int.pow_succ, e]
    congr 3; omega

theorem SSH.mpint.data (x : Int) : (digits (SSH.size x) (x % 256 ^ SSH.size x).toNat).toList = mpint.data x := by
  rw [Sp800135.SSH.Rfc4253.mpint.data]
  split
  · subst x; rfl
  · have : SSH.size x = width x := by
      rcases x with (_ | m) | m
      · contradiction
      · rfl
      · simp [SSH.size, width, Int.negSucc_lt_zero]
    rw [this, twosComplement]

/-- No shorter string holds the number, so that neither text has an unnecessary leading byte. -/
theorem SSH.size_le (x : Int) (n : Nat) : SSH.size x ≤ n ↔ -256 ^ n ≤ 2 * x ∧ 2 * x < 256 ^ n := by
  have log (m k : Nat) : (m.log2 + 1) / 8 + 1 ≤ k + 1 ↔ 2 * m + 1 < 256 ^ (k + 1) := by
    rw [show 256 ^ (k + 1) = 2 * 2 ^ (8 * k + 7) by rw [Nat.pow_add 2, Nat.pow_mul, Nat.pow_succ]; simp only [Nat.reducePow]; omega]
    by_cases h : m = 0
    · have := Nat.two_pow_pos (8 * k + 7); simp [h]; omega
    · have := Nat.log2_lt h (k := 8 * k + 7); omega
  have cast (k : Nat) : (256 : Int) ^ k = (256 ^ k : Nat) := by simp
  have even (k : Nat) : 256 ^ (k + 1) = 2 * (128 * 256 ^ k) := by omega
  have := Nat.pow_pos (n := n) (show 0 < 256 by omega)
  rw [cast]
  rcases x with (_ | m) | m
  · exact ⟨fun _ => by simp only [Int.ofNat_eq_natCast]; omega, fun _ => n.zero_le⟩
  all_goals cases n <;> simp only [SSH.size, log] <;> (try simp only [even, Int.ofNat_eq_natCast] at *) <;>
    omega

theorem SSH.mpint (x : Int) (h) : SSH.mpint x = .ok (mpint x h) := by
  have e := SSH.mpint.data x
  have : SSH.size x = (Sp800135.SSH.Rfc4253.mpint.data x).length := by rw [← e, Vector.length_toList]
  rw [Sp800135Second.SSH.mpint, e, this, field_eq h]; rfl

theorem SSH.letters : [SSH.Use.IV, .encryption, .integrity].flatMap
      (fun u => [SSH.letter u .clientToServer, SSH.letter u .serverToClient]) =
    [IV_client_to_server, IV_server_to_client, encryption_client_to_server, encryption_server_to_client,
      integrity_client_to_server, integrity_server_to_client] := by decide

variable (G : Hash)

theorem SSH.blocks (x : SSH.Exchange) (X L h) : ∃ T : Vector (Vector Byte G.L) (ceilDiv L (8 * G.L)),
    Begins (SSH.blocks (hash G) x X) T ∧ Sp800135.SSH.KEY G x.K x.H X x.session_id L h =
      leftmost L (T.map fun b => first (8 * G.L) (bitsOfBytesMsb b.toList)) := by
  refine ⟨_, ?_, rfl⟩
  generalize hT : terms _ = T
  have (i : Nat) (hi : i < ceilDiv L (8 * G.L)) : ∃ v, SSH.soFar (hash G) x X i = .ok v ∧
      v.toList = (first i T.toList).flatten.toList ++ T[i].toList := by
    induction i with
    | zero =>
      refine ⟨_, by rw [SSH.soFar, hash_eq G (by lengths)]; rfl, ?_⟩
      subst hT; rw [getElem_terms]; simp [Vector.toList_cast]
    | succ i ih =>
      obtain ⟨v, e, e'⟩ := ih (by omega)
      have flat : (first (i + 1) T.toList).flatten.toList = v.toList := by
        rw [e']
        refine List.ext_getElem (by simp [Nat.succ_mul]) fun j hj _ => ?_
        have pos := G.sizes.1
        simp [Nat.succ_mul] at hj
        simp only [List.getElem_append, Vector.getElem_toList, Vector.getElem_flatten, getElem_first, Vector.length_toList]
        split
        · rfl
        · have d : j / G.L = i := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
          have := Nat.div_add_mod' j G.L
          simp only [d] at *
          congr 1; omega
      have := Nat.mul_left_comm .. ▸ Sp800135.mul_lt_of_lt_ceilDiv hi
      refine ⟨_, by
        rw [SSH.soFar, e, ok_bind, SSH.extend, hash_eq G (by rw [← flat]; lengths)]; rfl, ?_⟩
      refine Vector.toList_append.trans ?_
      subst hT; rw [getElem_terms _ (i + 1)]; simp only [flat, if_no (Nat.succ_ne_zero i)]
  intro i hi
  obtain ⟨v, e, e'⟩ := this i hi
  rw [Sp800135Second.SSH.blocks, e]
  refine congrArg _ (Vector.ext fun j hj => ?_)
  simp only [Vector.getElem_ofFn]
  rw [← Vector.getElem_toList (by simpa using hj)]
  simp [e', Nat.mul_comm]

theorem SSH.KEY (x : SSH.Exchange) (X L h) :
    SSH.KEY (hash G) x X L = .ok (Sp800135.SSH.KEY G x.K x.H X x.session_id L h) := by
  obtain ⟨T, hT, e⟩ := SSH.blocks G x X L h
  exact e ▸ slice_zero hT.bits

theorem SSH.key (K H session_id u d n hK h) :
    SSH.key (hash G) K H session_id u d n = .ok (key G K H (SSH.letter u d) session_id n hK h) := by
  obtain ⟨T, hT, e⟩ := SSH.blocks G ⟨Sp800135.SSH.Rfc4253.mpint K hK, H, session_id⟩ (SSH.letter u d) (8 * n) (by simp only; omega)
  have := Nat.mul_left_comm .. ▸ le_ceilDiv_mul (8 * n) (8 * G.L)
  rw [Sp800135Second.SSH.key, SSH.mpint K hK, ok_bind, slice_flatten hT _ _ (by omega)]
  refine congrArg _ (Vector.toList_inj.1 (bitsOfBytesMsb_inj ?_))
  rw [← Sp800135.SSH.KEY_eq, e]
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  simp [getElem_bitsOfBytesMsb, Sp800135.getElem_leftmost, Nat.div_div_eq_div_mul, Nat.mod_mul_right_div_self]

end

/-! ## 5.3 Secure Real-time Transport Protocol -/

section
open Sp800135.SRTP (Rate)

/-- `k` and `k'` are the same key. -/
abbrev AES (k : SRTP.MasterKey) (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] (k' : Vector Byte (4 * Nk)) : Prop :=
  ∀ x, first (8 * 16) (bitsOfBytesMsb (SRTP.AES k x).toList) = Sp800135.AES Nk k' (.ofNat 128 x)

theorem AES_128 (k) : AES (.aes128 k) 4 k := fun x => by
  simp only [SRTP.AES, digits_eq, Sp800135.AES, Fips197.AES_128]
theorem AES_192 (k) : AES (.aes192 k) 6 k := fun x => by
  simp only [SRTP.AES, digits_eq, Sp800135.AES, Fips197.AES_192]
theorem AES_256 (k) : AES (.aes256 k) 8 k := fun x => by
  simp only [SRTP.AES, digits_eq, Sp800135.AES, Fips197.AES_256]

def rate : SRTP.Rate → Rate
  | .zero => ⟨0, by simp⟩
  | .power e => ⟨2 ^ e.val, .tail _ (List.mem_map_of_mem (by simp))⟩

theorem SRTP.Rate (kdr : Rate) : ∃ r, rate r = kdr := by
  obtain ⟨_, _ | ⟨_, h⟩⟩ := kdr
  · exact ⟨.zero, rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    exact ⟨.power ⟨e, by simpa using he⟩, rfl⟩

theorem SRTP.DIV {w} (a : BitVec w) (r) : SRTP.DIV a.toNat r = (Sp800135.SRTP.DIV a (rate r)).toNat := by
  cases r with
  | zero => simp [Sp800135Second.SRTP.DIV, Sp800135.SRTP.DIV, rate]
  | power e => simp [Sp800135Second.SRTP.DIV, rate, Sp800135.SRTP.DIV_pow]

variable {k : SRTP.MasterKey} {Nk Nr : Nat} [Fips197.Combination Nk Nr] {k' : Vector Byte (4 * Nk)} (hk : AES k Nk k')
include hk

theorem SRTP.keystream (IV : BitVec 128) (n h) :
    (SRTP.keystream k IV.toNat).bits.slice 0 n = .ok (Sp800135.SRTP.Rfc3711.keystream Nk k' IV n h) := by
  refine slice_zero fun i hi => ?_
  simp only [Blocks.bits, Sp800135Second.SRTP.keystream, pure_eq, map_ok, hk _, Vector.getElem_ofFn]
  rfl

theorem SRTP.PRF (n) (x : BitVec 112) (h) :
    SRTP.K k (x.toNat * 2 ^ 16) n = .ok (Sp800135.SRTP.Rfc3711.PRF Nk k' n x h) := by
  rw [Sp800135Second.SRTP.K, require_yes h.2, ok_bind]; exact SRTP.keystream hk (.ofNatLT ..) ..

theorem SRTP.derive (salt : BitVec 112) (r) {w} (index : BitVec w) (label n h) :
    SRTP.K k (SRTP.input salt.toFin r label index.toFin) n =
      .ok (Sp800135.SRTP.Rfc3711.derive Nk k' salt (rate r) index label n h) := by
  rw [Sp800135.SRTP.Rfc3711.derive, ← SRTP.PRF hk]
  refine congrArg (fun y => Sp800135Second.SRTP.K k (y * 2 ^ 16) n) ?_
  rw [BitVec.toNat_xor, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq, ← SRTP.DIV]
  rfl

theorem SRTP.K (salt : BitVec 112) (r) {w} (index : BitVec w) (label n h) :
    SRTP.K k (SRTP.input salt.toFin r label index.toFin) n =
      .ok (Sp800135.SRTP.K Nk k' salt (rate r) index label n h) := by
  rw [Sp800135.SRTP.K_eq, SRTP.derive hk]

theorem SRTP.SRTP_keys (salt : BitVec 112) (r) (index : BitVec 48) (e a s h) :
    let key := SRTP.sessionKey ⟨k, salt.toFin, r⟩ (.srtp index.toFin)
    let (ke, ka, ks) := Sp800135.SRTP.Rfc3711.SRTP_keys Nk k' salt (rate r) index e a s h
    key .encryption e = .ok ke ∧ key .authentication a = .ok ka ∧ key .salting s = .ok ks :=
  ⟨SRTP.derive hk .., SRTP.derive hk .., SRTP.derive hk ..⟩

theorem SRTP.SRTCP_keys (salt : BitVec 112) (r) (index : BitVec 31) (w e a s h) :
    let key := SRTP.sessionKey ⟨k, salt.toFin, r⟩ (if w = 32 then .srtcp32 index.toFin else .srtcp48 index.toFin)
    let (ke, ka, ks) := Sp800135.SRTP.Rfc3711.SRTCP_keys Nk k' salt w (rate r) index e a s h
    key .encryption e = .ok ke ∧ key .authentication a = .ok ka ∧ key .salting s = .ok ks := by
  have wide (w) (hw : 2 ^ 31 ≤ 2 ^ w) : index.toFin.castLE hw = ((0#1 ++ index).setWidth w).toFin := by
    have := index.isLt
    apply Fin.ext
    rw [Fin.val_castLE, BitVec.val_toFin, BitVec.val_toFin, BitVec.toNat_setWidth, BitVec.toNat_append]
    simp; exact (Nat.mod_eq_of_lt (by omega)).symm
  obtain rfl | rfl := h.1 <;> simp only [SRTP.sessionKey, wide, Nat.reduceEqDiff, ↓reduceIte] <;>
    exact ⟨SRTP.derive hk _ _ _ _ _ (by omega), SRTP.derive hk _ _ _ _ _ (by omega), SRTP.derive hk _ _ _ _ _ (by omega)⟩

omit hk in
theorem SRTP.input (salt : BitVec 112) (r) {w} (index : BitVec w) (label h) :
    SRTP.input salt.toFin r label index.toFin = (Sp800135.SRTP.input salt (rate r) index label h).toNat := by
  rw [Sp800135.SRTP.input, BitVec.toNat_append, show (0#16).toNat = 0 from rfl, Nat.or_zero, Nat.shiftLeft_eq]
  refine congrArg (· * 2 ^ 16) ?_
  rw [BitVec.toNat_xor, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq, ← SRTP.DIV]
  rfl

end

/-! ## 5.4 Simple Network Management Protocol -/

section
open Fips180
variable (password : Vector Byte (n + 1))

theorem SNMP.Expanded_password (h) :
    SNMP.Expanded_password password = Sp800135.SNMP.Expanded_password password.toList h := by
  ext i hi : 1
  simp [Sp800135Second.SNMP.Expanded_password, Sp800135.SNMP.getElem_Expanded_password]

theorem SNMP.Derived_password (h) :
    SNMP.Derived_password (hash SHA1.bytes) password = .ok (Sp800135.SNMP.Derived_password password.toList h) := by
  rw [Sp800135Second.SNMP.Derived_password, SNMP.Expanded_password _ h]; exact hash_eq _ (by bound)

theorem SNMP.Kul (G : Hash) (Ku : Vector Byte G.L) (id h) :
    SNMP.localized (hash G) Ku id = .ok (Sp800135.SNMP.Rfc3414.Kul G Ku id h) := hash_eq _ (by lengths)

theorem SNMP.Shared_key (id h) :
    SNMP.Shared_key (hash SHA1.bytes) password id = .ok (Sp800135.SNMP.Shared_key password.toList id h) := by
  rw [Sp800135Second.SNMP.Shared_key, SNMP.Derived_password _ h.1, ok_bind,
    Sp800135.SNMP.Shared_key_eq _ _ h.1 (by simp only; omega)]
  exact SNMP.Kul SHA1.bytes ..

end

/-! ## 5.5 Trusted Platform Module -/

theorem HMAC_bytes {B L max : Nat} (H : Fips198.HashFunction B L) (hm : 8 * max ≤ 2 ^ B) (sizes K text hK h h') :
    (Fips198.HMAC bitsMsb (@H) (bitsOfBytesMsb K) (bitsOfBytesMsb text) hK h).toList =
      bitsOfBytesMsb (Rfc2104.HMAC (.ofBitsMsb B L max (fun M _ => H M) sizes) K text h') :=
  Fips198.HMAC_eq_Rfc2104 (fun _ _ => by ext; simp) (.ofBitsMsb B L max (fun M _ => H M) sizes) (@H)
    (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK h h'

/-- The first text takes bits, and the second bytes. -/
theorem TPM.SKEY (Auth even odd : Bytes) (h) : (fun k => bitsOfBytesMsb k.toList) <$> TPM.SKEY Auth even odd =
    .ok (Sp800135.TPM.SKEY (bitsOfBytesMsb Auth) (bitsOfBytesMsb even) (bitsOfBytesMsb odd) h).toList := by
  simp only [length_bitsOfBytesMsb] at h
  rw [Sp800135Second.TPM.SKEY, hmac_eq _ (by lengths), map_ok]
  simp only [Sp800135.TPM.SKEY, ← bitsOfBytesMsb_append]
  have := HMAC_bytes (B := 64) (L := 20) (max := 2 ^ 61) (@Fips180.SHA1) (by decide) (by decide) Auth (even ++ odd)
    (by bound) (by bound) (by lengths)
  exact congrArg Except.ok this.symm

end Standards.Sp800135Second.Agree
