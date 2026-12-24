import Standards.Rfc8037
import Standards.Rfc8037Second
import Theorems.Rfc7518Second.Agree
import Theorems.Rfc7748

/-! # RFC 8037: properties of the second text, and agreement with the first -/
namespace Standards.Rfc8037Second
open Rfc7515Second Rfc7516Second Rfc7518Second Format

/-! ## 2 -/

theorem Subtype.named_bijective : named.Bijective :=
  among_bijective (by intro a b; cases a <;> cases b <;> decide) (by intro a; cases a <;> decide)

/-! ## 3 -/

/-- Each subtype has exactly one use. -/
theorem Subtype.uses (c : Subtype) : c.variant.isOk = !c.function.isOk := by cases c <;> rfl

/-! ## 3.2.1 -/

/-- The check refuses the all-zero value and changes nothing else. -/
theorem ECDH_checks {V} [Json V] {K role Z} {h : Object V} :
    ECDH true K h role = .ok Z ↔ ECDH false K h role = .ok Z ∧ Z ≠ .replicate Z.length 0 := by
  simp only [ECDH, eq_ok, toOption_bind, then_eq_some, ← exists_and_right, and_assoc]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  split <;> [split; simp] <;> [skip; simp]
  cases role <;> simp [Option.bind_eq_some_iff, ← Vector.toList_inj] <;> grind

namespace Agree
open Rfc7515Second.Agree Rfc7516Second.Agree Rfc7518Second.Agree

/-! ## 2 -/

def crv : Subtype → Rfc8037.Crv
  | .Ed25519 => .Ed25519
  | .Ed448 => .Ed448
  | .X25519 => .X25519
  | .X448 => .X448

def octets {c : Subtype} (X : c.Octets) : (crv c).Octets := X.cast (by cases c <;> rfl)

def «public» (K : OKP) : Rfc8037.Public := ⟨crv K.crv, octets K.x⟩

def «private» (K : OKP) : Option Rfc8037.Private := K.d.map fun d => ⟨«public» K, octets d⟩

theorem crv_name (c) : Subtype.named.write c = (crv c).name := by cases c <;> rfl

theorem canonical_eq (K : OKP) : («public» K).canonical = K.canonical := by
  rw [Rfc8037.Public.canonical, OKP.canonical, crv_name, ← BASE64URL_eq]; rfl

theorem thumbprint_eq (K : OKP) (H h) : («public» K).thumbprint H (canonical_eq K ▸ h) = K.thumbprint H h := by
  simp only [Rfc8037.Public.thumbprint, canonical_eq]; rfl

variable [Given]

theorem members_write (K : OKP) : OKP.members.write K = («private» K).elim («public» K).toJWK (·.toJWK) := by
  rcases K with ⟨c, x, _ | d⟩ <;>
    simp only [OKP.members, required, Rfc7515Second.optional, comp, Function.comp, encoded_write, crv_name, Option.toList,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] <;> rfl

theorem members_read (m : Members J) : (OKP.members.read m).map (fun K => («public» K, «private» K)) =
    ((fun K => (K.toPublic, some K)) <$> Rfc8037.Private.ofJWK m <|> (·, none) <$> Rfc8037.Public.ofJWK m) := by
  have find (s : String) : [Rfc8037.Crv.Ed25519, .Ed448, .X25519, .X448].find? (·.name = s) = (Subtype.named.read s).map crv :=
    (List.find?_map (f := crv) (l := [.Ed25519, .Ed448, .X25519, .X448])).trans
      (by simp only [Function.comp_def, ← crv_name]; rfl)
  have size (c : Subtype) (X) : Rfc7515.sized (crv c).size X = ((length c.octets).read X).map octets := by
    cases c <;> exact Option.map_id'.symm
  simp only [OKP.members, Rfc8037.Private.ofJWK, Rfc8037.Public.ofJWK, Rfc8037.readPublic, find, required, comp, encoded_eq,
    Rfc7515Second.optional, Rfc7515.Object.required, mem_names, Json.string, kty, Rfc7518.kty]
  rcases m.lookup "kty" >>= _ with _ | t; · simp
  by_cases ht : t = "OKP" <;> simp only [some_then, guard_then, ht, ite_true, ite_false] <;> [skip; simp]
  rcases m.lookup "crv" with _ | v; · simp
  rcases e : v.string? with _ | s <;> simp only [e, some_then] <;> [simp; skip]
  rcases Subtype.named.read s with _ | c; · simp
  cases m.lookup "x" <;> cases m.lookup "d" <;>
    simp [size, Option.bind_assoc, «public», «private», Option.map_eq_bind]

/-! ## 3.1.1 -/

omit [Given] in
theorem sign_eq (K : OKP) (X) : (K.sign X).toOption = «private» K >>= (Rfc8037.sign · "EdDSA" X) := by
  rcases K with ⟨c, x, _ | d⟩ <;> cases c <;>
    simp [OKP.sign, Subtype.variant, «private», «public», Rfc8037.sign, crv, octets, Rfc8037.noContext]
  all_goals split <;> simp [*]

/-! ## 3.1.2 -/

omit [Given] in
theorem validate_eq (e) (K : OKP) (X T) : (K.validate e X T).isOk = Rfc8037.validate e («public» K) "EdDSA" X T := by
  rcases K with ⟨c, x, d⟩
  cases c <;> simp [OKP.validate, Subtype.variant, «public», Rfc8037.validate, crv, octets, Rfc8037.noContext, isOk_eq, sized,
    sized_eq]
  all_goals cases (length _).read T <;> simp
  split <;> simp

/-! ## 3.2 -/

omit [Given] in
theorem function_eq (c : Subtype) (d x) : (c.function.toOption.map fun f => octets (f.1 d x)) = Rfc8037.ECDH _ (octets d) (octets x) ∧
    (c.function.toOption.map fun f => octets f.2) = Rfc8037.base _ := by cases c <;> exact ⟨rfl, rfl⟩

/-! ## 3.2.1 -/

theorem epk_eq (h : Object J) {P} : Rfc7518.ECDH_ES.epk h.val >>= Rfc8037.Public.ofJWK = some P ↔
    ∃ c x, (epk ≫ OKP.members).read h.val = some ⟨c, x, none⟩ ∧ P = «public» ⟨c, x, none⟩ := by
  simp only [epk, comp, required_eq, record_eq, Rfc7518.ECDH_ES.epk, then_eq_some, guard_eq_some, Option.pure_def,
    Option.some.injEq, exists_const]
  have absent {m : Members J} (d : "d" ∉ Rfc7515.Object.names m) : Rfc8037.Private.ofJWK m = none := by
    rw [mem_names, Option.not_isSome_iff_eq_none] at d; simp [Rfc8037.Private.ofJWK, Rfc7515.Object.required, d]
  constructor
  · rintro ⟨_, ⟨m, hm, d, rfl⟩, hP⟩
    have := members_read m
    rw [absent d, hP] at this
    obtain ⟨⟨c, x, _ | _⟩, a, b⟩ := Option.map_eq_some_iff.1 this <;> cases b
    exact ⟨c, x, ⟨m, hm, a⟩, rfl⟩
  · rintro ⟨c, x, ⟨m, hm, e⟩, rfl⟩
    have := members_read m
    rw [e] at this
    have b : Rfc8037.Public.ofJWK m = some («public» ⟨c, x, none⟩) := by
      cases a : Rfc8037.Private.ofJWK m <;> cases b : Rfc8037.Public.ofJWK m <;> simp_all [«private»]
    refine ⟨_, ⟨m, hm, fun d => ?_, rfl⟩, b⟩
    simp [Rfc8037.Public.ofJWK, d] at b

omit [Given] in
theorem Z_bind {α checks c a u} {f : _ → Option α} {Y} : (Rfc8037.Z checks c a u).bind f = some Y ↔
    ∃ Z, Rfc8037.ECDH c a u = some Z ∧ (checks → Z ≠ .replicate _ 0) ∧ f Z = some Y := by
  have (Z : c.Octets) : Rfc7748.isAllZero Z ↔ Z = .replicate _ 0 := by
    rw [Rfc7748.isAllZero_iff, ← Vector.toList_inj, Vector.toList_replicate, List.eq_replicate_iff,
      and_iff_right Vector.length_toList]
  simp only [Rfc8037.Z, Option.bind_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq, this, and_assoc]

theorem ECDH_producer {coins : Coins} (checks) (K : OKP) {d} (drawn : coins.octets K.crv.octets = some d) (h : Object J) :
    Yields (Rfc8037.producer checks («public» K) (octets d)) h (ECDH checks K h (.producer coins)) := by
  intro L KDF
  ext Y
  simp only [Rfc8037.producer, ← bind_assoc (x := Rfc7518.ECDH_ES.epk _), ECDH, toOption_bind, parameter_eq]
  rw [then_eq_some, then_eq_some]
  obtain ⟨c, x, p⟩ := K
  constructor
  · rintro ⟨_, hP, hY⟩
    obtain ⟨c', x', hx, rfl⟩ := (epk_eq h).1 hP
    rw [hx]
    cases c <;> cases c' <;> simp_all [Rfc8037.ephemeralPublic, Rfc8037.ECDH,
      Rfc8037.base, «public», crv, octets, Subtype.function]
    all_goals obtain ⟨_, e, a⟩ := Z_bind.1 hY.2; obtain rfl := Option.some.inj e; exact a
  · rintro ⟨Z, hZ, hY⟩
    obtain ⟨⟨c', x', _ | _⟩, hx, hZ⟩ := then_eq_some.1 hZ <;> [skip; cases hZ]
    refine ⟨_, (epk_eq h).2 ⟨_, _, hx, rfl⟩, ?_⟩
    cases c <;> cases c' <;> simp_all [Rfc8037.ephemeralPublic, Rfc8037.ECDH,
      Rfc8037.base, «public», crv, octets, Subtype.function]
    all_goals exact Z_bind.2 ⟨_, rfl, hZ.2.1, hZ.2.2 ▸ hY⟩

theorem ECDH_recipient (checks c x d) (h : Object J) :
    Yields (Rfc8037.recipient checks ⟨«public» ⟨c, x, some d⟩, octets d⟩) h (ECDH checks ⟨c, x, some d⟩ h .recipient) := by
  intro L KDF
  ext Y
  simp only [Rfc8037.recipient, ← bind_assoc (x := Rfc7518.ECDH_ES.epk _), ECDH, toOption_bind, parameter_eq]
  rw [then_eq_some, then_eq_some]
  constructor
  · rintro ⟨_, hP, hY⟩
    obtain ⟨c', x', hx, rfl⟩ := (epk_eq h).1 hP
    rw [hx]
    cases c <;> cases c' <;> simp_all [«public», crv, octets, Subtype.function]
    all_goals obtain ⟨_, e, a⟩ := Z_bind.1 hY
    iterate 2 cases e
    all_goals obtain rfl := Option.some.inj e; exact a
  · rintro ⟨Z, hZ, hY⟩
    obtain ⟨⟨c', x', _ | _⟩, hx, hZ⟩ := then_eq_some.1 hZ <;> [skip; cases hZ]
    refine ⟨_, (epk_eq h).2 ⟨_, _, hx, rfl⟩, ?_⟩
    cases c <;> cases c' <;> simp_all [«public», crv, octets, Subtype.function]
    all_goals exact Z_bind.2 ⟨_, rfl, hZ.1, hZ.2 ▸ hY⟩

/-! ## 5 -/

omit [Given] in
/-- The first text leaves the union of the tables to the application. -/
theorem signer_eq (coins) (K : OKP) : SameSigner (signer coins (pure (.inr K))) fun alg X =>
    if alg = "EdDSA" then some («private» K >>= (Rfc8037.sign · alg X))
    else Rfc7518.sign none coins.octets (scalars coins) alg X := by
  intro h alg X
  have := Rfc7518Second.Agree.signer_eq coins (throw .noKey) h alg X
  rcases e : ascii.read alg with _ | a <;> rw [e] at this
  · exact (if_no (by rintro rfl; revert e; decide +kernel) ..).trans this
  simp only [Option.elim, signer, ← (ascii_bijective ..).1 e]
  split
  next c => subst c; exact congrArg some (sign_eq K X).symm
  next => exact this

omit [Given] in
theorem validator_eq (e) (K : OKP) (accept : Bool) :
    SameValidator (validator e (fun _ => pure (.inr K)) true (· = .none → accept)) fun _ alg X T =>
      if alg = "EdDSA" then Rfc8037.validate e («public» K) alg X T else Rfc7518.validate none accept alg X T := by
  intro h alg X T
  have := Rfc7518Second.Agree.validator_eq (key := fun _ => throw .noKey) (key₁ := fun _ => none) (fun _ => rfl) accept h alg X T
  rcases e' : ascii.read alg with _ | a <;> rw [e'] at this
  · exact (if_no (by rintro rfl; revert e'; decide +kernel) ..).trans this
  simp only [Option.any_some, validator, ← (ascii_bijective ..).1 e']
  split
  next c => subst c; exact (validate_eq e K X T).symm
  next => exact this

theorem producer_eq {coins : Coins} (checks) (K : OKP) {d} (drawn : coins.octets K.crv.octets = some d) :
    SameSend (keying checks (.producer coins) fun _ => pure (.inr K)) (Rfc8037.encryptKey checks («public» K) (octets d)) := by
  refine (same_of_effect (M := fun h n => fun
    | .ECDH_ES w => pure (ECDH_ES (ECDH checks K h (.producer coins)) h n (.producer coins) w)
    | _ => throw .noKey) (fun _ _ _ => ?_) (fun _ _ _ e => by simp [Rfc8037.encryptKey, e]) fun h alg a n names e => ?_).1
  · exact congrArg _ (funext fun a => by cases a <;> rfl)
  simp only [Rfc8037.encryptKey, managements_eq, (Management.named_bijective ..).2 e]
  cases a <;> try rfl
  rw [ECDH_ES_eq (ECDH_producer checks K drawn h) _ names n _ (cipher := Rfc7518.AES_KW.wrap) fun _ => rfl]
  rfl

theorem recipient_eq (checks c x d) : SameReceive (keying checks .recipient fun _ => pure (.inr ⟨c, x, some d⟩))
    (Rfc8037.decryptKey checks ⟨«public» ⟨c, x, some d⟩, octets d⟩) := by
  refine (same_of_effect (M := fun h n => fun
    | .ECDH_ES w => pure (ECDH_ES (ECDH checks ⟨c, x, some d⟩ h .recipient) h n .recipient w)
    | _ => throw .noKey) (fun _ _ _ => ?_) (fun _ _ _ e => by simp [Rfc8037.decryptKey, e]) fun h alg a n names e => ?_).2
  · exact congrArg _ (funext fun a => by cases a <;> rfl)
  simp only [Rfc8037.decryptKey, managements_eq, (Management.named_bijective ..).2 e]
  cases a <;> simp only [Option.map_some, management, some_then]
  case ECDH_ES =>
    rw [ECDH_ES_eq (ECDH_recipient checks c x d h) _ names n _ (cipher := Rfc7518.AES_KW.unwrap) fun _ => rfl]
    rfl
  all_goals simp [effect]

/-- With the other keys the tables are those of RFC 7518. -/
theorem other_eq (e checks coins role) (K : Rfc7518Second.Key) (alg) (h : Object J) :
    (ascii.write alg ≠ "EdDSA" → signer coins (pure (.inl K)) alg h = Rfc7518Second.signer coins (pure K) alg h ∧
      validator e (fun _ => pure (.inl K)) true (· ≠ .none) alg h = Rfc7518Second.validator (fun _ => pure K) (· ≠ .none) alg h) ∧
    keying checks role (fun _ => pure (.inl K)) (fun _ => true) alg h = Rfc7518Second.keying role (fun _ => pure K) (fun _ => true) alg h :=
  ⟨fun e => ⟨funext fun _ => if_no e .., funext₂ fun _ _ => if_no e ..⟩, rfl⟩

end Agree
end Standards.Rfc8037Second
