import Theorems.Rfc7516Second.Agree
import Theorems.Rfc7518
import Theorems.Rfc7518Second.Mathematics

/-! # RFC 7518: the two texts agree on keys and signatures -/
namespace Standards.Rfc7518Second.Agree
open Rfc7515Second Rfc7515Second.Agree Format
open Rfc8017 (Positive)
variable {α β : Type}
set_option exponentiation.threshold 2047

/-! ## 2 -/

theorem minimal_write (x) : Rfc7518.Base64urlUInt x = Rfc7515.BASE64URL (minimal.write x) :=
  congrArg (fun X : Vector Byte _ => Rfc7515.BASE64URL X) (digits_eq_bytesBE (Rfc7518.lt_minimum x)).symm

theorem unsigned_eq (n X) : (unsigned n).read X = (Rfc7515.sized n X).map fun X => Sec1.octetsToInteger X := by
  simp only [unsigned, comp, sized_eq]; cases (length n).read X <;> simp [number_bytes, Sec1.octetsToInteger]

theorem unsigned_write {n x} (h) : (unsigned n).write x = Sec1.integerToOctets x n h :=
  congrArg Vector.toList (digits_eq_bytesBE h)

def aes : Size → Rfc7518.AES
  | .first => .A128
  | .second => .A192
  | .third => .A256

/-- A table of the first text has the names of a family, each with its algorithm. -/
theorem lookup_eq {named : Format String α} (h : named.Bijective) {table : List (String × β)} {f : α → β}
    (found : ∀ a, table.lookup (named.write a) = some (f a)) (only : ∀ s ∈ table.map (·.1), (named.read s).isSome) (s) :
    table.lookup s = (named.read s).map f := by
  rcases e : named.read s with _ | a
  · refine List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2 ?_
    rintro rfl; simpa [e] using only _ (List.mem_map_of_mem hp)
  · rw [(h ..).1 e]; exact found a

variable [Given]

theorem Base64urlUInt_eq : (Base64urlUInt (V := J)).read = fun v => v.string? >>= Rfc7518.Base64urlUInt.decode := by
  ext v x
  rw [Base64urlUInt, (encoded_bijective lawful).comp minimal_bijective v x]
  simp only [then_eq_some, Rfc7518.Base64urlUInt.decode_eq_some, minimal_write, exists_eq_right']
  exact .trans (by rw [show (encoded ≫ minimal).write x = _ from encoded_write _]; rfl) (lawful.string ..).symm

/-! ## 6.2.1.1 -/

def crv : Crv → Rfc7518.Crv
  | .P256 => .P256
  | .P384 => .P384
  | .P521 => .P521

omit [Given] in
theorem crv_name (c) : Crv.named.write c = (crv c).name := by cases c <;> decide +kernel

theorem crv_read (m) : Rfc7518.Crv.ofJWK m = ((required "crv" (Json.string ≫ Crv.named)).read m).map crv := by
  have (s : String) : [Rfc7518.Crv.P256, .P384, .P521].find? (·.name = s) = (Crv.named.read s).map crv :=
    (List.find?_map (f := crv) (l := [.P256, .P384, .P521])).trans (by simp only [Function.comp_def, ← crv_name]; rfl)
  simp only [Rfc7518.Crv.ofJWK, this, required, comp, Rfc7515.Object.required, Json.string, Option.bind_eq_bind,
    Option.bind_assoc, Option.map_bind, Function.comp_def]

/-- The field, the points and the scalars are the same types. -/
def element : (c : Crv) → c.field → (crv c).K
  | .P256 | .P384 | .P521 => id

def scalar : (c : Crv) → c.Scalar → Sec1.Interval (crv c).D.n
  | .P256 | .P384 | .P521 => id

def point (c : Crv) (Q : c.Point) : (crv c).K × (crv c).K := Q.val.map (element c) (element c)

/-! ## 6.2.1.2 -/

theorem coordinate_read (c : Crv) (v : J) : (c.coordinate.read v).map (element c) = (crv c).readCoordinate v := by
  have : c.coordinate.read v = v.octets? >>= Rfc7515.sized (Sec1.mlen c.field) >>= Sec1.octetsToElement c.field := by
    simp [Crv.coordinate, comp, encoded_eq, unsigned_eq, c.lengths.1, funext Sec1.octetsToElement_eq, Option.bind_assoc,
      Function.comp_def]
  cases c <;> exact Option.map_id'.trans this

theorem coordinate_write (c : Crv) (a) : c.coordinate.write a = (crv c).writeCoordinate (element c a) := by
  have : c.coordinate.write a = Rfc7515.Json.string (Rfc7515.BASE64URL (Sec1.elementToOctets a)) := by
    rw [Sec1.elementToOctets_eq, Crv.coordinate, c.lengths.1]
    exact (encoded_write _).trans (congrArg _ (congrArg _ (unsigned_write _)))
  cases c <;> exact this

/-! ## 6.2.1 -/

theorem point_read (c : Crv) (m : Members J) (hk : kty.read m = some "EC") (hc : Rfc7518.Crv.ofJWK m = some (crv c)) :
    (c.point.read m).map (point c) = (crv c).readPoint m := by
  have curve (Q : c.field × c.field) :
      c.domain.OnCurve (some Q) ↔ (crv c).D.OnCurve (some (Q.map (element c) (element c))) := by cases c <;> rfl
  simp only [Rfc7518.Crv.readPoint, show Rfc7518.kty m = _ from hk, hc, Crv.point, required_eq, Rfc7515.Object.required,
    ← funext (coordinate_read c), some_then, and_self, guard_then, ite_true]
  cases m.lookup "x" <;> cases m.lookup "y" <;> simp [Option.bind_map, Option.map_bind, only]
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
  have := curve (x, y)
  split <;> simp_all [point]

/-! ## 6.2.2.1 -/

theorem scalar_read (c : Crv) (v : J) : (c.scalar.read v).map (scalar c) = (crv c).readPrivate v := by
  have : c.scalar.read v = v.octets? >>= Rfc7515.sized (ceilDiv (Sec1.clog2 c.domain.n) 8) >>= fun X =>
      (only _).read (Sec1.octetsToInteger X) := by
    simp [Crv.scalar, comp, encoded_eq, unsigned_eq, Option.bind_assoc, Function.comp_def]
  cases c <;> exact Option.map_id'.trans this

theorem scalar_write (c : Crv) (d) : c.scalar.write d = (crv c).writePrivate (scalar c d) := by
  have (h : d.val < 2 ^ (8 * _)) : c.scalar.write d = Rfc7515.Json.string
      (Rfc7515.BASE64URL (Sec1.integerToOctets d.val (ceilDiv (Sec1.clog2 c.domain.n) 8) h)) :=
    (encoded_write _).trans (congrArg _ (congrArg _ (unsigned_write _)))
  rw [this (Nat.lt_of_le_of_lt (d.2.2.trans (Nat.sub_le ..)) (c.lengths.2.1 ▸ c.lengths.2.2))]; cases c <;> rfl

/-! ## 6.3 -/

theorem positive_eq : positive = ⟨Rfc7518.writeUInt, Rfc7518.readUInt⟩ := by
  refine congrArg₂ _ (funext fun x => ?_) (funext fun v => ?_)
  · exact (encoded_write _).trans (congrArg _ (minimal_write _).symm)
  · rw [Base64urlUInt_eq]; rfl

/-! ## 6.3.2.7 -/

theorem triplet_eq : record ≫ triplet = ⟨Rfc7518.RSA.writeTriplet, Rfc7518.RSA.readTriplet⟩ := by
  simp only [comp, triplet, positive_eq, record_eq]; rfl

/-! ## 6.3.2 -/

theorem factors_write (K) : factors.write K = K.toList.flatMap Rfc7518.RSA.writeOthers := by
  refine congrArg (List.flatMap · _) (funext fun K => ?_)
  rw [oth, triplet_eq]
  simp only [unlessEmpty, positive_eq, comp, Function.comp, List.isEmpty_iff, Rfc7518.RSA.writeOthers]
  split <;> rfl

theorem factors_read : (factors (V := J)).read = Rfc7518.RSA.readOthers := by
  funext m
  have present {o : Option J} {f : J → Option Positive} {a} : o.mapM f = some (some a) ↔ o >>= f = some a := by
    cases o <;> simp
  have absent {o : Option J} {f : J → Option Positive} : o.mapM f = some none ↔ o = none := by cases o <;> simp
  have other {t} : oth.read m = some t ↔ Rfc7515.Object.withDefault m "oth" (Rfc7515.Json.array? Rfc7518.RSA.readTriplet) [] =
      some t ∧ ((m.lookup "oth").isSome → t ≠ []) := by
    rw [oth, triplet_eq]
    simp only [unlessEmpty, comp, Rfc7515Second.optional, Rfc7515.Object.withDefault]
    rcases m.lookup "oth" with _ | v; · simp
    cases v <;> simp [Json.array, Rfc7515.Json.array?, each, Option.bind_eq_some_iff]
  ext x
  simp only [factors, Rfc7518.RSA.readOthers, positive_eq, List.mapM_cons, List.mapM_nil, List.forall_mem_cons, mem_names,
    Rfc7515.Object.required, Rfc7515Second.optional, then_eq_some, other, Option.pure_def, Option.some.injEq,
    Option.not_isSome_iff_eq_none, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro ⟨_, ⟨p, hp, _, ⟨q, hq, _, ⟨dp, hdp, _, ⟨dq, hdq, _, ⟨qi, hqi, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, t, ht, e⟩
    split at e <;> cases e
    next e =>
      cases e
      rw [present] at hp hq hdp hdq hqi
      rw [if_no fun c => by simp [c.1] at hp]
      simp only [ht.1, hp, hq, hdp, hdq, hqi, some_then, guard_then, if_yes ht.2]
    next e =>
      cases e
      rw [absent] at hp hq hdp hdq hqi
      exact if_yes ⟨hp, hq, hdp, hdq, hqi, Option.not_isSome_iff_eq_none.1 fun c => ht.2 c rfl⟩ ..
  · intro e
    split at e
    next c =>
      cases e
      simp [c, Rfc7515.Object.withDefault]
    next =>
      simp only [then_eq_some, guard_eq_some, ← present, Option.some.injEq] at e
      obtain ⟨t, ht, _, g, p, hp, q, hq, dp, hdp, dq, hdq, qi, hqi, rfl⟩ := e
      exact ⟨_, ⟨_, hp, _, ⟨_, hq, _, ⟨_, hdp, _, ⟨_, hdq, _, ⟨_, hqi, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, t, ⟨ht, g⟩, rfl⟩

/-! ## 6.1 -/

/-- A key in the first text, for validating or encrypting, and for signing or decrypting. -/
def «public» : Key → Rfc7518.Public
  | .EC K => .EC (crv K.crv) (point K.crv K.Q)
  | .RSA K => .RSA K.P
  | .oct k => .oct k

def «private» : Key → Option Rfc7518.Private
  | .EC K => K.d.map fun d => .EC (crv K.crv) (point K.crv K.Q) (scalar K.crv d)
  | .RSA K => K.private.map fun (d, other) => .RSA K.P d other
  | .oct k => some (.oct k)

theorem members_write (K : Key) : Key.members.write K = («private» K).elim («public» K).toJWK (·.toJWK) := by
  rcases K with ⟨c, Q, _ | d⟩ | ⟨P, _ | ⟨d, S⟩⟩ | k <;>
    simp only [Key.members, EC.members, RSA.members, RSA.Public.members, Crv.point, required, Rfc7515Second.optional,
      coordinate_write, scalar_write, positive_eq, factors_write, encoded_write, comp, Function.comp, crv_name,
      Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] <;> rfl

/-- A key that this text reads is read by the first. -/
theorem members_read {m : Members J} {K} (e : Key.members.read m = some K) :
    Rfc7518.Public.ofJWK m = some («public» K) ∧ Rfc7518.Private.ofJWK m = «private» K := by
  simp only [Key.members, then_eq_some] at e
  obtain ⟨t, ht, e⟩ := e
  have kty₁ : Rfc7518.kty m = some t := ht
  split at e
  · simp only [EC.members, Option.map_eq_map, Option.map_eq_some_iff, then_eq_some, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, ⟨c, hc, Q, hQ, d, hd, rfl⟩, rfl⟩ := e
    have hc₁ : Rfc7518.Crv.ofJWK m = some (crv c) := by rw [crv_read, hc]; rfl
    have : Rfc7518.Public.ofJWK m = some («public» (.EC ⟨c, Q, d⟩)) := by
      simp [Rfc7518.Public.ofJWK, hc₁, ← point_read c m ht hc₁, hQ, «public»]
    refine ⟨this, ?_⟩
    simp only [Rfc7518.Private.ofJWK, this, some_then, «public», «private», Rfc7515.Object.required, ← funext (scalar_read c)]
    rcases optional_read.1 hd with ⟨a, rfl⟩ | ⟨d, a, rfl⟩
    · simp [a]
    · obtain ⟨v, a, b⟩ := required_read.1 a; simp [a, b]
  · simp only [RSA.members, RSA.Public.members, Option.map_eq_map, Option.map_eq_some_iff, then_eq_some, only_bijective _ _,
      positive_eq, required_eq, factors_read] at e
    obtain ⟨K, ⟨P, ⟨n, hn, e, he, hP⟩, d, hd, S, hS, hK⟩, rfl⟩ := e
    have : Rfc7518.Public.ofJWK m = some (.RSA P) := by
      have range : 3 ≤ e.val ∧ e.val ≤ n.val - 1 := by
        have := P.2; rwa [show P.val = ⟨n, e⟩ from hP.symm] at this
      simp [Rfc7518.Public.ofJWK, Rfc7518.Crv.readPoint, kty₁, Rfc7518.RSA.readPublic, hn, he, hP, only, range]
    rcases optional_read.1 hd with ⟨a, rfl⟩ | ⟨d, a, rfl⟩
    · cases S <;> cases hK
      exact ⟨this, by simp [Rfc7518.Private.ofJWK, this, «private», Rfc7515.Object.required, a]⟩
    · cases hK
      exact ⟨this, by simp [Rfc7518.Private.ofJWK, this, «private», hS, show Rfc7515.Object.required m "d" _ = _ from a]⟩
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [required_eq, encoded_eq] at hk
    have : Rfc7518.Public.ofJWK m = some (.oct k) := by
      simp [Rfc7518.Public.ofJWK, Rfc7518.Crv.readPoint, kty₁, Rfc7518.RSA.readPublic, Rfc7518.oct.read, hk]
    exact ⟨this, by simp [Rfc7518.Private.ofJWK, this, «private»]⟩
  · cases e

/-- This text reads the first's private keys, and its public keys that have no private parameters. -/
theorem exists_key {m : Members J} {P} (e : Rfc7518.Public.ofJWK m = some P)
    (h : (Rfc7518.Private.ofJWK m).isSome ∨ ∀ name ∈ ["d", "p", "q", "dp", "dq", "qi", "oth"], m.lookup name = none) :
    ∃ K, Key.members.read m = some K := by
  have cases : (∃ c Q, Rfc7518.Crv.ofJWK m = some c ∧ c.readPoint m = some Q ∧ P = .EC c Q) ∨
      (∃ R, Rfc7518.RSA.readPublic m = some R ∧ P = .RSA R) ∨ ∃ k, Rfc7518.oct.read m = some k ∧ P = .oct k := by
    simp [Rfc7518.Public.ofJWK, Option.or_eq_some_iff, Option.bind_eq_some_iff] at e; grind
  simp only [Rfc7518.Private.ofJWK, e, some_then, List.forall_mem_cons] at h
  rcases cases with ⟨c₁, Q, hc, hQ, rfl⟩ | ⟨R, hR, rfl⟩ | ⟨k, hk, rfl⟩
  · have ht : kty.read m = some "EC" := by
      simp only [Rfc7518.Crv.readPoint, then_eq_some, guard_eq_some] at hQ
      obtain ⟨_, a, _, -, _, b, -⟩ := hQ; exact b.1 ▸ a
    obtain ⟨c, hc', rfl⟩ := Option.map_eq_some_iff.1 ((crv_read m).symm.trans hc)
    obtain ⟨Q, hQ', rfl⟩ := Option.map_eq_some_iff.1 ((point_read c m ht hc).trans hQ)
    simp only [Key.members, EC.members, ht, hc', hQ', some_then, Rfc7515Second.optional]
    simp only [Rfc7515.Object.required, ← funext (scalar_read c)] at h
    rcases e : m.lookup "d" with _ | v; · exact ⟨_, rfl⟩
    rcases e' : c.scalar.read v with _ | d <;> simp_all
  · simp only [Rfc7518.RSA.readPublic, then_eq_some, guard_eq_some, Option.pure_def, Option.some.injEq] at hR
    obtain ⟨_, ht, _, rfl, n, hn, x, he, _, range, rfl⟩ := hR
    simp only [Key.members, RSA.members, RSA.Public.members, show kty.read m = _ from ht, positive_eq, required_eq, hn, he,
      some_then, only, dif_yes range, factors_read, Rfc7515Second.optional]
    rcases h with h | h
    · simp only [Option.isSome_iff_exists, then_eq_some, Rfc7515.Object.required] at h
      obtain ⟨_, d, ⟨v, a, b⟩, S, hS, -⟩ := h
      simp [a, b, hS]
    · have : Rfc7518.RSA.readOthers m = some none := if_yes (by simp only [List.forall_mem_cons, mem_names, h]; simp) ..
      simp [h, this]
  · simp only [Rfc7518.oct.read, then_eq_some, guard_eq_some] at hk
    obtain ⟨_, ht, _, rfl, hk⟩ := hk
    simp [Key.members, show kty.read m = _ from ht, required_eq, encoded_eq, hk]

omit [Given] in
theorem large_iff (n : Positive) : Rfc7518.RSA.large n ↔ 2 ^ 2047 ≤ n.val := by
  rw [Rfc7518.RSA.large, decide_eq_true_iff, ← Nat.le_log2 n.2.ne', Rfc8017.modBits]; omega

omit [Given] in
theorem rsaPublic_eq (K : RSA) :
    (Key.rsaPublic (.RSA K)).toOption = if Rfc7518.RSA.large K.P.val.n then some K.P.val else none := by
  simp only [Key.rsaPublic, toOption_bind, toOption_ensure, guard_then, large_iff, toOption_pure]

omit [Given] in
theorem rsaPrivate_eq (P d S) (f : Rfc8017.PrivateKey → Option α) : (Key.rsaPrivate (.RSA ⟨P, some (d, S)⟩)).toOption >>= f =
    (do guard (Rfc7518.RSA.large (Rfc8017.PrivateKey.first P.val.n d).n); f (.first P.val.n d)) := by
  change _ = guard (Rfc7518.RSA.large P.val.n) >>= _
  simp [Key.rsaPrivate, rsaPublic_eq]
  split <;> simp [*]

/-! ## 3.2 -/

omit [Given] in
theorem HS_eq (s K X) : (HS.sign s K X).toOption = (·.toList) <$> Rfc7518.HMAC.sign s.sha K X := by
  simp only [HS.sign, MAC, Rfc7518.HMAC.sign]
  by_cases h : K.length < s.sha.L <;> simp [h, Nat.not_le.2, Nat.not_lt.1]

/-! ## 3.4 -/

omit [Given] in
theorem octets_eq (c : Crv) : (crv c).octets = c.octets := by cases c <;> rfl

omit [Given] in
theorem ES_sign (s : Size) (d k X) : (ES.sign s d k X).run.map (·.toOption) =
    (Vector.toList <$> ·) <$> Rfc7518.ECDSA.sign (crv s.crv) s.shaBits (scalar _ d) (scalar _ ∘ k) X := by
  have (h : (bitsOfBytesMsb X).length < 2 ^ s.shaBits.B) : Fips186.ECDSA.sign s.crv.domain s.shaBits (bitsOfBytesMsb X) d k h =
      Fips186.ECDSA.sign (crv s.crv).D s.shaBits (bitsOfBytesMsb X) (scalar _ d) (scalar _ ∘ k) h := by cases s <;> rfl
  simp only [ES.sign, Rfc7518.ECDSA.sign, this]
  split
  next h =>
    rcases e : Fips186.ECDSA.sign (crv s.crv).D _ _ _ _ h with _ | σ; · rfl
    obtain ⟨R, S, rfl, -⟩ := Fips186.ECDSA.verify_sign _ _ e
    have := (crv s.crv).lengths.2.2; have := R.2; have := S.2
    have fits : R.val < 2 ^ (8 * (crv s.crv).octets) ∧ S.val < 2 ^ (8 * (crv s.crv).octets) := ⟨by omega, by omega⟩
    change some (some ((pair _).write _)) = Option.map _ (dite ..)
    rw [dif_yes fits, ← octets_eq, pair_write fits.1 fits.2, unsigned_write fits.1, unsigned_write fits.2,
      ← Vector.toList_append]; rfl
  next => rfl

omit [Given] in
theorem ES_validate (s : Size) (Q X T) :
    (ES.validate s Q X T).isOk = Rfc7518.ECDSA.validate (crv s.crv) s.shaBits (point _ Q) X T := by
  have (R S : ℤ) (h : (bitsOfBytesMsb X).length < 2 ^ s.shaBits.B) : Fips186.ECDSA.verify s.crv.domain s.shaBits (bitsOfBytesMsb X) R S Q.val h =
      Fips186.ECDSA.verify (crv s.crv).D s.shaBits (bitsOfBytesMsb X) R S (point _ Q) h := by cases s <;> rfl
  simp only [ES.validate, Rfc7518.ECDSA.validate, this, isOk_eq, pair_read, ← octets_eq, two_mul, toOption_bind,
    toOption_require]
  split
  next h =>
    have : T.length - (crv s.crv).octets = (crv s.crv).octets := by omega
    simp [h, number_bytes, Sec1.octetsToInteger, Sec1.rightmost, List.take_of_length_le]
    split <;> simp
  next => simp

/-! ## 3.1 -/

def algorithm : Signature → Rfc7518.JWS.Algorithm
  | .HS s => .HMAC s.sha
  | .RS s => .RSASSA_PKCS1_v1_5 s.sha s.digestAlgorithm
  | .ES s => .ECDSA (crv s.crv) s.shaBits
  | .PS s => .RSASSA_PSS s.sha s.salt
  | .none => .unsecured

omit [Given] in
theorem signatures_eq (s) : Rfc7518.JWS.algorithms.lookup s = (Signature.named.read s).map algorithm := by
  have names : Signature.all.map Signature.named.write = Rfc7518.JWS.algorithms.map (·.1) := by decide +kernel
  simp only [Signature.all, Size.all, Rfc7518.JWS.algorithms, List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append,
    List.nil_append, List.cons.injEq] at names
  refine lookup_eq Signature.named_bijective (fun a => ?_) (by decide +kernel) s
  rcases a with s | s | s | s | _ <;> (try cases s) <;> simp only [names] <;> rfl

omit [Given] in
/-- The tables have ASCII names only. -/
theorem ascii_names {s} : (ascii.read s = none → Signature.named.read s = none) ∧
    (ascii.read s = none → Management.named.read s = none) ∧ (ascii.read s = none → Encryption.named.read s = none) := by
  have {α : Type} {w : α → String} {all} (h : ∀ a ∈ all, ascii.read (w a) ≠ none) (e : ascii.read s = none) :
      (among w all).read s = none := List.find?_eq_none.2 fun a ha c => h a ha (of_decide_eq_true c ▸ e)
  exact ⟨this (by decide +kernel), this (by decide +kernel), this (by decide +kernel)⟩

omit [Given] in
theorem crv_inj {c c'} : crv c = crv c' ↔ c = c' := by cases c <;> cases c' <;> decide

/-- The scalars of the first text. -/
def scalars (coins : Coins) : (c : Rfc7518.Crv) → ℕ → Sec1.Interval c.D.n
  | .P256 => coins.scalars .P256
  | .P384 => coins.scalars .P384
  | .P521 => coins.scalars .P521

omit [Given] in
theorem signer_eq (coins : Coins) (key : Result Key) :
    SameSigner (signer coins key) (Rfc7518.sign (key.toOption >>= «private») coins.octets (scalars coins)) := by
  intro _ alg X
  simp only [Rfc7518.sign, signatures_eq, signer, supported]
  rcases e : ascii.read alg with _ | a
  · rw [ascii_names.1 e]; rfl
  rw [(ascii_bijective ..).1 e, Option.elim]
  rcases Signature.named.read _ with _ | b; · rfl
  change _ = Option.map _ (b.sign coins key X).run
  rcases key with _ | K
  · cases b <;> rfl
  have bind {β γ : Type} (x : Result β) (f : β → Signing γ) : ((liftM x : Signing β) >>= f).run.map (·.toOption) =
      x.toOption.elim (some none) fun a => (f a).run.map (·.toOption) := by cases x <;> rfl
  rcases b with s | s | s | s | _ <;> rcases K with ⟨c, Q, _ | d⟩ | ⟨P, _ | ⟨d, S⟩⟩ | k <;> try rfl
  · exact congrArg some (HS_eq ..).symm
  · simp [Signature.sign, bind, Key.rsaPrivate, algorithm, «private», require]
  · have := rsaPrivate_eq P d S fun K => (·.toList) <$> Rfc8017.RSASSA_PKCS1_V1_5_SIGN s.sha s.digestAlgorithm K X
    refine (congrArg some (Eq.trans (by simp [Rfc7518.RSASSA_PKCS1_v1_5.sign, Option.map_eq_bind]) this.symm)).trans ?_
    simp only [Signature.sign, bind, toOption_ok, Option.elim]
    cases Key.rsaPrivate _; · rfl
    simp only [toOption_ok, some_then]
    cases Rfc8017.RSASSA_PKCS1_V1_5_SIGN .. <;> rfl
  · by_cases c' : c = s.crv
    · subst c'; simp [Signature.sign, bind, Key.scalar, algorithm, «private», require]
    · simp [Signature.sign, bind, Key.scalar, algorithm, «private», c']
  · by_cases c' : c = s.crv
    · subst c'
      refine (if_yes rfl ..).trans (Eq.trans ?_ ((ES_sign s d (coins.scalars _) X).symm.trans ?_))
      · cases s <;> rfl
      · simp [Signature.sign, bind, Key.scalar, require]
    · exact (if_no (mt crv_inj.1 (Ne.symm c')) ..).trans (by simp [Signature.sign, bind, Key.scalar, c'])
  · simp [Signature.sign, bind, Key.rsaPrivate, algorithm, «private», require]
  · have := rsaPrivate_eq P d S fun K => (·.toList) <$>
      Rfc8017.RSASSA_PSS_SIGN s.sha (Rfc8017.MGF1 s.sha) s.sha.L K X (coins.octets _) s.salt
    refine (congrArg some (Eq.trans (by simp [Rfc7518.RSASSA_PSS.sign, Option.map_eq_bind]) this.symm)).trans ?_
    simp only [Signature.sign, bind, toOption_ok, Option.elim]
    cases Key.rsaPrivate _; · rfl
    simp only [toOption_ok, some_then, toOption_require]
    cases coins.octets _
    · simp [Rfc8017.RSASSA_PSS_SIGN, Rfc8017.EMSA_PSS_ENCODE]
    · simp only; cases Rfc8017.RSASSA_PSS_SIGN _ _ _ _ _ _ s.salt <;> rfl

omit [Given] in
theorem validator_eq {key : Object J → Result Key} {key₁ : Members J → Option Rfc7518.Public}
    (keys : ∀ h, key₁ h.val = (key h).toOption.map «public») (accept : Bool) :
    SameValidator (validator key (· = .none → accept)) fun h => Rfc7518.validate (key₁ h) accept := by
  intro h alg X T
  simp only [Rfc7518.validate, signatures_eq, validator, supported, keys]
  rcases e : ascii.read alg with _ | a
  · rw [ascii_names.1 e]; rfl
  rw [(ascii_bijective ..).1 e, Option.any_some]
  rcases Signature.named.read _ with _ | b; · rfl
  change _ = (ensure _ _ >>= fun _ => b.validate (key h) X T).isOk
  rcases key h with _ | K
  · cases b <;> cases accept <;> simp [algorithm, Signature.validate, isOk_eq, Rfc7518.Unsecured.validate]
  rcases b with s | s | s | s | _ <;> rcases K with ⟨c, Q, d⟩ | K | k <;> try rfl
  · simp [algorithm, «public», Signature.validate, isOk_eq, Rfc7518.HMAC.validate, HS_eq, Key.secret]
    cases Rfc7518.HMAC.sign .. <;> simp
  · simp [algorithm, «public», Signature.validate, isOk_eq, Rfc7518.RSASSA_PKCS1_v1_5.validate, rsaPublic_eq]
    cases Rfc7518.RSA.large _ <;> simp
  · by_cases c' : c = s.crv
    · subst c'; simp [algorithm, «public», Signature.validate, Key.point, ← ES_validate, isOk_eq]
    · simp [algorithm, «public», Signature.validate, Key.point, isOk_eq, c', crv_inj, Ne.symm c']
  · simp [algorithm, «public», Signature.validate, isOk_eq, Rfc7518.RSASSA_PSS.validate, rsaPublic_eq]
    cases Rfc7518.RSA.large _ <;> simp
  all_goals cases accept <;> simp [algorithm, Signature.validate, isOk_eq, Rfc7518.Unsecured.validate]

end Standards.Rfc7518Second.Agree
