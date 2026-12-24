import Theorems.Rfc9380.Cofactor
import Theorems.Rfc9380.Elligator
import Theorems.Rfc9380.Expand
import Theorems.Rfc9380.Parameters
import Theorems.Rfc9380Second.Agree
import Theorems.Rfc9380Second.Strings

/-! The two texts agree on strings and on the suites over prime fields. An abort of the second text is `none` in the first. -/
namespace Standards.Rfc9380Second.Agree
open Rfc9380 (Basis toVector ofVector ExpandMessage)
open Rfc8032 (ascii)
set_option exponentiation.threshold 521

theorem substr : @Rfc9380.substr = @substr := by
  funext s a n h; ext; simp [Rfc9380.substr, Rfc9380Second.substr]

theorem lengths : Rfc9380.ceilLog2 = ceilLog2 ∧ Rfc9380.L = elementLength := ⟨rfl, rfl⟩

theorem securityLevel : Rfc9380.securityLevel = securityLevel := rfl

theorem residue (p : ℕ) [NeZero p] (tv : Bytes) : GF.ofNat p (Rfc8017.OS2IP tv) = residue p tv := by
  induction tv using List.reverseRecOn with
  | nil => rfl
  | append_singleton tv b ih =>
    rw [Rfc9380Second.residue, List.foldl_concat, ← Rfc9380Second.residue, ← ih]
    refine GF.toZMod_injective ?_
    rw [GF.toZMod_add, GF.toZMod_mul, show (256 : GF p) = .ofNat p 256 from rfl]
    simp [Rfc8017.OS2IP, natOfBytesBE, natOfBytesLE, add_comm]

theorem hashToField {p m : ℕ} [NeZero p] {F : Type} [Basis F p m] {X₁ : ExpandMessage} {X : Expand} {L D DST msg count}
    (h : ∀ n, X₁ msg D n = (X msg DST n).toOption) :
    Rfc9380.hash_to_field F D L X₁ msg count = (@hashToField F entries L X DST msg count).toOption := by
  simp only [Rfc9380.hash_to_field, Rfc9380Second.hashToField, h, substr, residue]
  cases X msg DST (count * m * L) <;> rfl

theorem expandXmd (H msg DST n) : Rfc9380.expand_message_xmd H msg DST n = (expandXmd H msg DST n).toOption := by
  have := H.sizes
  by_cases h : Rfc9380.Accepted H msg DST n
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := id h
    rw [Rfc9380.xmd_eq h]
    generalize_proofs p₀ p₁
    generalize hb : H _ p₀ = b₀
    refine (congrArg Except.toOption (expandXmd_iff.2 ?_)).symm
    simp only [Spec.Xmd, numeral_one, numeral_two, Vector.length_toList]
    refine ⟨h₁, _, _, fun j => [.ofNat 8 j], fun j => if j = 0 then b₀.toList else (Rfc9380.b H b₀ DST p₁ (j - 1)).toList,
      ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, fun j _ => ⟨by omega, rfl⟩, ⟨by simp [twoBytes]; omega, ?_⟩,
      ⟨by simp; omega, by simp [Rfc9380.b, Rfc9380.DST_prime]⟩, fun j hj => ?_, fun t ht => by simp [ht, Nat.mod_lt _ this.1]⟩
    · have : BitVec.ofNat 8 (n % 256) = .ofNat 8 n := by simp [BitVec.toNat_eq]
      simp [← hb, Rfc9380.msg_prime, Rfc9380.DST_prime, twoBytes, BitVec.ofNatLT_eq_ofNat, this]
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by simp at hj; omega⟩
      exact ⟨by simp; omega, by simp [Rfc9380.b, Rfc9380.DST_prime, ← Vector.toList_zipWith]; rfl⟩
  · rw [Rfc9380.xmd_eq_none h, Rfc9380Second.expandXmd]
    split_ifs; exacts [rfl, rfl, rfl, absurd ⟨by omega, by omega, by omega, by omega⟩ h]

theorem expandXof (H msg DST n) : Rfc9380.expand_message_xof H msg DST n = (expandXof H msg DST n).toOption := by
  have : BitVec.ofNat 8 (n % 256) = .ofNat 8 n := by simp [BitVec.toNat_eq]
  rw [Rfc9380.xof_eq, Rfc9380Second.expandXof]
  split_ifs <;> first | omega | rfl |
    simp [Except.toOption, Rfc9380.msg_prime, Rfc9380.DST_prime, xofInput, twoBytes, tagged, BitVec.ofNatLT_eq_ofNat, this]

/-- 5.3.3: the second text chooses among the tag itself and the two functions of the first. -/
theorem Expander.short (k name) (H : Hash) (H' : Xof) (X : Expander) (DST : Bytes) :
    (DST.length ≤ 255 → X.short k DST = .ok DST) ∧
    (∀ h, (Expander.xmd name H).short k DST = .ok (Rfc9380.shortDST_xmd H DST h)) ∧
    (∀ h, (Expander.xof name H').short k DST = .ok (Rfc9380.shortDST_xof H' k DST h)) := by
  have e : Rfc9380.oversize.toList = ascii "H2C-OVERSIZE-DST-" := by decide +kernel
  have : (ascii "H2C-OVERSIZE-DST-").length = 17 := by decide +kernel
  refine ⟨fun h => if_yes h .., fun h => ?_, fun h => ?_⟩ <;> simp only [Rfc9380Second.Expander.short]
  · rw [if_no (by omega), dif_yes (by simp; omega)]; simp [Rfc9380.shortDST_xmd, e]
  · rw [if_no (by omega)]; simp [Rfc9380.shortDST_xof, e]

theorem Expander.short_tag (k name) (H : Hash) (H' : Xof) (DST : Bytes) : (Rfc9380.IsTag DST ↔ DST ≠ []) ∧
    (∀ h, (Expander.xmd name H).short k DST = .ok (Rfc9380.DST_xmd H DST h)) ∧
    (∀ h, (Expander.xof name H').short k DST = .ok (Rfc9380.DST_xof H' k DST h)) := by
  have e (X) := Expander.short k name H H' X DST
  refine ⟨List.length_pos_iff, fun h => ?_, fun h => ?_⟩ <;> simp only [Rfc9380.DST_xmd, Rfc9380.DST_xof] <;> split_ifs
  exacts [(e (.xmd name H)).2.1 _, (e _).1 (by omega), (e (.xmd name H)).2.2 _, (e _).1 (by omega)]

theorem separatedXof (H : Xof) (ext msg : Bytes) (d : ℕ) :
    Rfc9380.XOF.Hso H ext msg d = Hso (H · d) ext msg ∧ Rfc9380.XOF.Hps H ext msg d = Hps (H · d) ext msg := ⟨rfl, rfl⟩

theorem separated (H : Hash) (ext msg : Bytes) :
    let H' (M : Bytes) := if h : M.length < H.max then some (H M h) else none
    (∀ h, some (Rfc9380.Hso H ext msg h) = Hso H' ext msg) ∧ (∀ h, some (Rfc9380.Hps H ext msg h) = Hps H' ext msg) ∧
    (∀ h, some (Rfc9380.Hpo H ext msg h) = Hpo H' ext msg) ∧ (∀ h, .ok (Rfc9380.Hro H ext msg h) = Hro H ext msg) := by
  have : (ascii "DERIVE-HMAC-KEY-").length = 16 := by decide +kernel
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [Hso, Hps, Hpo, Hro] <;>
    rw [dif_yes (by simp [keyPreimage]; omega)] <;> rfl

theorem groups (X : Expand) (DST : Tag) (msg) :
    Rfc9380.hash_to_ristretto255 DST (fun a b c => (X a b c).toOption) msg = (hashToRistretto255 X DST msg).toOption ∧
    Rfc9380.hash_to_decaf448 DST (fun a b c => (X a b c).toOption) msg = (hashToDecaf448 X DST msg).toOption := by
  simp only [Rfc9380.hash_to_ristretto255, hashToRistretto255, Rfc9380.hash_to_decaf448, hashToDecaf448]
  constructor; exacts [by cases X msg DST 64 <;> rfl, by cases X msg DST 112 <;> rfl]

theorem SuiteId.bytes (id : SuiteId) :
    Rfc9380.suiteID (ascii id.curve) (ascii id.hash) (ascii id.map) (ascii id.encoding) = id.bytes := by
  simp [Rfc9380.suiteID, Rfc9380Second.SuiteId.bytes, SuiteId.fields, show ascii "_" = [0x5F] by decide +kernel]

theorem groupIds (X : Expander) : Rfc9380.ristretto255.ID (ascii X.id) = (ristretto255Id X).bytes ∧
    Rfc9380.decaf448.ID (ascii X.id) = (decaf448Id X).bytes := ⟨SuiteId.bytes (ristretto255Id X), SuiteId.bytes (decaf448Id X)⟩

theorem Expander.id (name H H') :
    Rfc9380.hashID (Rfc9380.Variant.EXP_TAG .expand_message_xmd) (ascii name) = ascii (Expander.xmd name H).id ∧
    Rfc9380.hashID (Rfc9380.Variant.EXP_TAG .expand_message_xof) (ascii name) = ascii (Expander.xof name H').id := by
  simp [Rfc9380.hashID, Rfc9380.Variant.EXP_TAG, Rfc9380Second.Expander.id, ascii]

theorem Mapping.id {F : Type} {E : Curve F} (f : Mapping E) : Rfc9380.Method.MAP_ID (match E, f with
    | _, .svdw _ => .svdw
    | _, .sswu _ | _, .sswuIsogenous .. => .simple_swu
    | _, .elligator2 _ | _, .elligator2Edwards .. => .elligator2) = ascii f.id := by cases f <;> rfl

/-- 8.10: for strings of characters below 256. -/
theorem SuiteId.Valid (id : SuiteId) (h : ∀ f ∈ id.fields, ∀ c ∈ f.toList, c.toNat < 256) :
    (∀ f ∈ id.fields, Rfc9380.IsField (ascii f)) ∧ (∃ a b, ascii id.hash = Rfc9380.hashID a b) ∧
      (∃ e : Rfc9380.EncodingType, e.IsENC_VAR (ascii id.encoding)) ↔ id.Valid := by
  have inj (f) (hf : f ∈ id.fields) (c) (hc : c ∈ f.toList) (d : Char) (hd : d.toNat < 256) :
      BitVec.ofNat 8 c.toNat = .ofNat 8 d.toNat ↔ c = d := by
    have := h f hf c hc
    rw [BitVec.toNat_eq, ← Char.toNat_inj]; simp; omega
  have pre (a b : Char) (ha : a.toNat < 256) (hb : b.toNat < 256) :
      [BitVec.ofNat 8 a.toNat, .ofNat 8 b.toNat] <+: ascii id.encoding ↔ [a, b] <+: id.encoding.toList := by
    have := inj id.encoding (by simp [SuiteId.fields])
    unfold ascii
    rcases e : id.encoding.toList with _ | ⟨c, _ | ⟨d, l⟩⟩ <;> simp
    exact and_congr (eq_comm.trans ((this c (by simp [e]) a ha).trans eq_comm))
      (eq_comm.trans ((this d (by simp [e]) b hb).trans eq_comm))
  refine and_congr (forall₂_congr fun f hf => and_congr (by simp [ascii]) ?_) (and_congr ?_ ?_)
  · simp only [ascii, List.forall_mem_map]
    refine forall₂_congr fun c hc => ?_
    have := h f hf c hc
    simp [BitVec.le_def, BitVec.toNat_eq, Nat.mod_eq_of_lt this]
  · simp only [Rfc9380.hashID, show ascii ":" = [.ofNat 8 ':'.toNat] from rfl, List.append_assoc, List.singleton_append,
      ← List.mem_iff_append]
    simp only [ascii, List.mem_map]
    exact ⟨fun ⟨c, hc, e⟩ => (inj _ (by simp [SuiteId.fields]) c hc _ (by decide)).1 e ▸ hc, fun e => ⟨_, e, rfl⟩⟩
  · rw [← pre _ _ (by decide) (by decide), ← pre _ _ (by decide) (by decide)]
    exact ⟨fun | ⟨.hash_to_curve, e⟩ => .inl e | ⟨.encode_to_curve, e⟩ => .inr e,
      fun e => e.elim (⟨.hash_to_curve, ·⟩) (⟨.encode_to_curve, ·⟩)⟩

/-! ## Suites -/

section
variable {p m : ℕ} [NeZero p] {F₁ P₁ F : Type} [Basis F₁ p m] [Add F] [Sub F] [Mul F] [Div F] [Neg F] [Pow F ℕ] [DecidableEq F]
  [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3] [OfNat F 4] [Entries F]

/-- The two suites of the first text have the parameters of `S`, if `φ` and `ι` translate elements and points. -/
structure Matches (RO NU : Rfc9380.Suite F₁ P₁) (S : Suite F) (sqrt : F → F) (φ : F → F₁) (ι : S.E.Point → P₁) : Prop where
  ID : RO.ID = (S.id .uniform).bytes ∧ NU.ID = (S.id .nonuniform).bytes
  encoding : RO.encoding = .hash_to_curve ∧ NU = { RO with ID := NU.ID, encoding := .encode_to_curve }
  numbers : RO.k = S.k ∧ RO.L = S.L ∧ RO.h_eff = S.hEff
  add : ∀ P Q, RO.E.add (ι P) (ι Q) = ι (S.E.add P Q)
  mul : ∀ k P, RO.E.mul k (ι P) = ι (S.E.mul k P)
  hash : ∀ (DST : Tag) D, S.expander.short S.k DST = .ok D → ∀ msg count,
    Rfc9380.hash_to_field F₁ D RO.L RO.expand_message msg count = (S.hash DST msg count).toOption.map (·.map φ)
  f : ∀ u, RO.f (φ u) = ι (S.f.map sqrt u)

/-- 3, 8.1: the encodings agree, where the first text is given the short tag `D`. -/
theorem Matches.encode {RO NU : Rfc9380.Suite F₁ P₁} {S : Suite F} {sqrt φ ι} (h : Matches RO NU S sqrt φ ι)
    {DST : Tag} {D} (hD : S.expander.short S.k DST = .ok D) (msg) :
    RO.encode D msg = (S.encode sqrt .uniform DST msg).toOption.map ι ∧
    NU.encode D msg = (S.encode sqrt .nonuniform DST msg).toOption.map ι := by
  rw [h.encoding.2]
  simp only [Rfc9380.Suite.encode, h.encoding.1, Rfc9380.hash_to_curve, Rfc9380.encode_to_curve, h.hash DST D hD,
    Suite.encode, Rfc9380.clear_cofactor, h.numbers.2.2]
  constructor
  · cases S.hash DST msg 2 <;> simp [Except.toOption, Except.map, h.f, h.add, h.mul, Suite.clearCofactor]
  · cases S.hash DST msg 1 <;> simp [Except.toOption, Except.map, h.f, h.mul, Suite.clearCofactor]

end

theorem expand {X : Expander} {k DST D} (h : X.short k DST = .ok D) (msg n) :
    (match X with | .xmd _ H => Rfc9380.expand_message_xmd H | .xof _ H => Rfc9380.expand_message_xof H) msg D n =
      (X.expand k msg DST n).toOption := by
  rw [Expander.expand, h]; cases X; exacts [expandXmd .., expandXof ..]

private theorem hash {p : ℕ} [NeZero p] {S : Suite (GF p)} (DST : Tag) (D) (h : S.expander.short S.k DST = .ok D) (msg count) :
    Rfc9380.hash_to_field (GF p) D S.L
      (match S.expander with | .xmd _ H => Rfc9380.expand_message_xmd H | .xof _ H => Rfc9380.expand_message_xof H) msg count =
      (S.hash DST msg count).toOption.map (·.map (·)) := by
  rw [hashToField (expand h msg), entries_prime]; simp [Suite.hash]

private theorem root {p : ℕ} [NeZero p] [GF.OddPrime p] {Z : GF p} {h} :
    (Rfc9380.sqrt_ts_ct Z · h) = Rfc9380Second.tonelliShanks Z := funext fun _ => tonelliShanks ..

private theorem isogenous {p : ℕ} [NeZero p] [GF.OddPrime p] [Fact (3 < p)] {a b A B Z : GF p} {h k φ} (e : isogeny k = φ) (u) :
    Rfc9380.map_to_curve_simple_swu_AB0 (Rfc9380.sqrt_ts_ct Z · h) A B Z k.iso_map u =
      (Mapping.sswuIsogenous (A := a) (B := b) Z A B φ).map (Rfc9380Second.tonelliShanks Z) u := by
  rw [← e, root]; exact sswuIsogenous ..

theorem primes : Sp800186.P256.p = p256 ∧ Sp800186.P384.p = p384 ∧ Sp800186.P521.p = p521 ∧
    Sp800186.secp256k1.p = pSecp256k1 ∧ Rfc9380.BLS12381.p = pBls := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rationalMaps : Rfc9380.edwards25519.rational_map = (fun P => (Rfc9380Second.birational Rfc7748.sqrtMinus486664 P).edwards) ∧
    Rfc9380.edwards448.rational_map = fun P => (fourIsogeny P).edwards := by
  constructor <;> funext (s, t)
  · exact if_congr mul_eq_zero.symm rfl rfl
  · rw [show fourIsogeny (s, t) = _ from fourIsogeny_eq]; exact if_congr mul_eq_zero.symm rfl rfl

theorem isogenies : isogeny Rfc9380.secp256k1.isogeny = isogenySecp256k1 ∧ isogeny Rfc9380.BLS12381G1.isogeny = isogenyG1 :=
  ⟨rfl, rfl⟩

open Rfc9380 hiding Suite
attribute [local irreducible] map_to_curve_simple_swu map_to_curve_simple_swu_AB0 map_to_curve_elligator2
  map_to_curve_elligator2_edwards Rfc9380Second.sswu Rfc9380Second.elligator2 Rfc9380Second.Isogeny.map

theorem P256 : Matches P256_XMD_SHA256_SSWU_RO P256_XMD_SHA256_SSWU_NU P256 (Rfc9380Second.tonelliShanks (-10)) (·) (·) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, hash,
    fun _ => congrArg some ((sswu ..).trans (by rw [root]; rfl))⟩

theorem P384 : Matches P384_XMD_SHA384_SSWU_RO P384_XMD_SHA384_SSWU_NU P384 (Rfc9380Second.tonelliShanks (-12)) (·) (·) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, hash,
    fun _ => congrArg some ((sswu ..).trans (by rw [root]; rfl))⟩

theorem P521 : Matches P521_XMD_SHA512_SSWU_RO P521_XMD_SHA512_SSWU_NU P521 (Rfc9380Second.tonelliShanks (-4)) (·) (·) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, hash,
    fun _ => congrArg some ((sswu ..).trans (by rw [root]; rfl))⟩

theorem curve25519 : Matches curve25519_XMD_SHA512_ELL2_RO curve25519_XMD_SHA512_ELL2_NU curve25519
    (Rfc9380Second.tonelliShanks 2) (·) (·) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, hash,
    fun _ => congrArg some ((elligator2 _ _ _ _ _ one_ne_zero).trans (by rw [root]; rfl))⟩

theorem edwards25519 : Matches edwards25519_XMD_SHA512_ELL2_RO edwards25519_XMD_SHA512_ELL2_NU edwards25519
    (Rfc9380Second.tonelliShanks 2) (·) (·) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, hash, fun u => by
    simp only [edwards25519_XMD_SHA512_ELL2_RO, rationalMaps.1, root]
    exact elligator2Edwards _ _ _ _ _ _ _ one_ne_zero _⟩

theorem curve448 : Matches curve448_XOF_SHAKE256_ELL2_RO curve448_XOF_SHAKE256_ELL2_NU curve448
    (Rfc9380Second.tonelliShanks (-1)) (·) (·) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, hash,
    fun _ => congrArg some ((elligator2 _ _ _ _ _ one_ne_zero).trans (by rw [root]; rfl))⟩

theorem edwards448 : Matches edwards448_XOF_SHAKE256_ELL2_RO edwards448_XOF_SHAKE256_ELL2_NU edwards448
    (Rfc9380Second.tonelliShanks (-1)) (·) (·) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, hash, fun u => by
    simp only [edwards448_XOF_SHAKE256_ELL2_RO, rationalMaps.2, root]
    exact elligator2Edwards _ _ _ _ _ _ _ one_ne_zero _⟩

theorem secp256k1 : Matches secp256k1_XMD_SHA256_SSWU_RO secp256k1_XMD_SHA256_SSWU_NU secp256k1
    (Rfc9380Second.tonelliShanks (-11)) (·) (·) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, hash,
    isogenous (p := Sp800186.secp256k1.p) isogenies.1⟩

theorem BLS12381G1 : Matches BLS12381G1_XMD_SHA256_SSWU_RO BLS12381G1_XMD_SHA256_SSWU_NU BLS12381G1
    (Rfc9380Second.tonelliShanks 11) (·) (·) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, hash,
    isogenous (p := BLS12381.p) isogenies.2⟩

private theorem orIdentity {F : Type} [Field F] [DecidableEq F] {R : Ratios F} {a b c d} (e : R = ⟨a, b, c, d⟩) :
    (CMOV a 0 (b * d = 0), CMOV b 1 (b * d = 0), CMOV c 1 (b * d = 0), CMOV d 1 (b * d = 0)) = tuple R.orIdentity := by
  subst e; simp only [Ratios.orIdentity, CMOV_eq, decide_eq_true_eq]; split_ifs <;> rfl

theorem elligator2Edwards25519 (sqrt) (u : Rfc7748.F25519) : map_to_curve_elligator2_edwards25519 sqrt u =
    tuple (elligator2Edwards25519 (sqrt (-1)) (Rfc9380Second.signed false (sqrt (-486664))) curve25519.J u) := by
  simp only [map_to_curve_elligator2_edwards25519, Rfc9380Second.elligator2Edwards25519, bit_zero]
  rw [show map_to_curve_elligator2_curve25519 sqrt curve25519.J u _ = _ from elligator2Curve25519 .., signed]
  exact orIdentity (by simp only [tuple]; congr 1; ring)

theorem elligator2Edwards448 (u : Rfc7748.F448) :
    map_to_curve_elligator2_edwards448 u = tuple (elligator2Edwards448 curve448.J u) := by
  simp only [map_to_curve_elligator2_edwards448, Rfc9380Second.elligator2Edwards448]
  rw [show map_to_curve_elligator2_curve448 curve448.J u _ = _ from elligator2Curve448 ..]
  exact orIdentity (by simp only [tuple]; congr 1 <;> ring)

end Standards.Rfc9380Second.Agree
