import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Standards.Field.Lemmas
import Standards.Rfc5116.Lemmas
import Theorems.Domain
import Theorems.Rfc9846Second.Language

/-! # RFC 9846, second text: the definitions in the words of the text, and what it asserts -/
namespace Standards.Rfc9846Second
open Rfc5116 (AEAD)
open Rfc8032 (ascii)
variable {α : Type} {n : ℕ} {H : Hash} {X Y : Bytes}

/-! ## 6 Alerts -/

theorem forbid_eq_ok {faults u} : forbid faults = .ok u ↔ ∀ f ∈ faults, f.2 = false := by
  unfold forbid; split
  · simp_all [List.filter_eq_nil_iff, pure, Except.pure]
  · simp_all [List.filter_eq_nil_iff, throw, throwThe, MonadExceptOf.throw]

theorem forbid_eq_error {faults alerts} (h : forbid faults = .error alerts) :
    alerts ≠ [] ∧ ∀ a, a ∈ alerts ↔ (a, true) ∈ faults := by
  unfold forbid at h; split at h <;> cases h
  simp_all

theorem orAbort_eq_ok {x : Option α} {alerts a} : orAbort x alerts = .ok a ↔ x = some a := by
  cases x <;> simp [orAbort, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem bind_eq_ok {β : Type} {x : Received α} {f : α → Received β} {b} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-! ## 4, 4.1 Messages and the transcript hash -/

theorem opened_eq_some {T : Ty} (h : T.proper) {t v} : opened t T X = some v ↔ message t T v = some X := by
  simp [opened, message, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Ty.parse_eq_some (T := Handshake) rfl,
    Ty.parse_eq_some h, and_comm]

theorem messageHash_eq (h : H.L < 256) (M : Bytes) :
    messageHash H M = (hash H M).map ([254, 0, 0, .ofNat 8 H.L] ++ ·.toList) := by
  have : ∀ L < 256, (digits (width 16777215) L).toList = [0, 0, .ofNat 8 L] := by decide +kernel
  have type : 254 < 256 ^ width 255 ∧ (digits (width 255) 254).toList = [254] := by decide
  cases e : hash H M <;> simp [messageHash, e, Ty.write, prefixed, this _ h, show H.L ≤ 16777215 by omega, type]

variable {T T' : Transcript} {last : Place}

theorem through_of_no_retry (h : .helloRetryRequest ∉ last.range ∨ T .helloRetryRequest = none) :
    T.through H last = some (last.range.filterMap T).flatten := by
  have : ¬(.helloRetryRequest ∈ last.range ∧ (T .helloRetryRequest).isSome) := by grind
  simp only [Transcript.through, this, and_false, ↓reduceIte, ← List.map_filterMap, List.mapM_map]
  simp [List.mapM_pure (m := Option) (f := fun x : Bytes => x), ← Option.pure_def]

theorem through_of_retry {hello retry} (h₁ : T .clientHello₁ = some hello) (h₂ : T .helloRetryRequest = some retry)
    (h : last ≠ .clientHello₁) : T.through H last =
      (messageHash H hello).map (· ++ retry ++ ((last.range.drop 2).filterMap T).flatten) := by
  have plain (l : List Place) (h : .clientHello₁ ∉ l) : (l.filterMap fun p => (T p).map fun M =>
      if p = .clientHello₁ then messageHash H M else some M).mapM id = some (l.filterMap T) := by
    induction l with
    | nil => rfl
    | cons p l ih => cases e : T p <;> simp_all [eq_comm (a := p)]
  obtain ⟨l, e, hl⟩ : ∃ l, last.range = .clientHello₁ :: .helloRetryRequest :: l ∧ .clientHello₁ ∉ l := by
    cases last <;> first | contradiction | exact ⟨_, rfl, by decide⟩
  cases e' : messageHash H hello <;> simp [Transcript.through, e, h₁, h₂, plain l hl, e']

/-- Messages after the end of the range do not enter. -/
theorem through_congr (h : ∀ p ∈ last.range, T p = T' p) : T.through H last = T'.through H last := by
  have : (.helloRetryRequest ∈ last.range ∧ (T .helloRetryRequest).isSome) ↔
      .helloRetryRequest ∈ last.range ∧ (T' .helloRetryRequest).isSome := and_congr_right fun m => by rw [h _ m]
  simp only [Transcript.through, this]
  rw [List.filterMap_congr fun p m => by rw [h p m]]

/-! ## 4.2.3 Server Hello -/

theorem retryRandom_eq : hash Fips180.SHA256.bytes (ascii "HelloRetryRequest") = some retryRandom := by
  decide +kernel

theorem sentinel_eq : (digits 8 (sentinel true)).toList = ascii "DOWNGRD" ++ [1] ∧
    (digits 8 (sentinel false)).toList = ascii "DOWNGRD" ++ [0] := by decide +kernel

theorem marked_eq (random tls12) :
    (marked random tls12).toList = random.toList.take 24 ++ (digits 8 (sentinel tls12)).toList := by
  have : value random / 256 ^ 8 = value (first 24 random.toList) := by
    have := value_append (random.toList.take 24) (random.toList.drop 24)
    have := value_lt (random.toList.drop 24)
    simp at *; omega
  rw [marked, digits_append 24 8 _ _ (by cases tls12 <;> decide), this, digits_value, toList_first]

theorem checkDowngrade_marked (random tls12) : checkDowngrade (marked random tls12) = .error [.illegal_parameter] := by
  have : value (marked random tls12) % 256 ^ 8 = sentinel tls12 := by
    have : sentinel tls12 < 256 ^ 8 := by cases tls12 <;> decide
    rw [marked, value_digits, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_add_mod_of_lt this]
  rw [checkDowngrade, this]
  cases tls12 <;> rfl

/-! ## 7 The key schedule -/

theorem ExpandLabel_isSome {Secret Label Context : Bytes} (hH : H.L ≤ 255 ∧ H.B + H.L + 515 < H.max) :
    (ExpandLabel H Secret Label Context n).isSome ↔ (1 ≤ Label.length ∧ Label.length ≤ 249) ∧ Context.length ≤ 255 ∧
      n ≤ 255 * H.L ∧ H.L ≤ Secret.length ∧ Secret.length < H.max := by
  have : (ascii "tls13 ").length = 6 := by decide
  have : width 255 = 1 := by decide
  simp only [ExpandLabel, Ty.write, prefixed, Expand]
  split_ifs with h <;> simp at * <;> first | omega | exact fun _ _ _ _ => absurd (show (65536 : ℕ) ≤ n from h) (by omega)

/-- The right side of Figure 5. -/
def leaves (early : Bool) : List Term :=
  (if early then [clientEarlyTrafficSecret .clientHello₁, earlyExporterSecret .clientHello₁] else []) ++
  [binderKey true, binderKey false, handshakeTrafficSecret .client, handshakeTrafficSecret .server,
    applicationTrafficSecret₀ .client, applicationTrafficSecret₀ .server, exporterSecret, resumptionSecret]

def Term.label : Term → Option String
  | derive _ label _ => label
  | _ => none

def Term.messages : Term → Option Place
  | derive _ _ messages => messages
  | _ => none

theorem labels : ((leaves true).map Term.label).Nodup ∧ ∀ t ∈ leaves true, t.label.any (·.length ≤ 12) := by decide

theorem transcripts : ((leaves true).filterMap Term.messages).eraseDups.length = 4 ∧
    ((leaves false).filterMap Term.messages).eraseDups.length = 3 := by decide

/-- No output of HKDF-Extract is an input of HKDF-Extract. -/
def Term.separated : Term → Bool
  | zero => true
  | extract (extract ..) _ => false
  | extract t _ | derive t .. | update t => t.separated

theorem separated : (∀ t ∈ leaves true, t.separated) ∧ ∀ s N, (applicationTrafficSecret s N).separated := by
  refine ⟨by decide, fun s N => ?_⟩
  induction N with
  | zero => cases s <;> rfl
  | succ N ih => exact ih

theorem secret_generation (c : Connection) (s N) : c.secret H (applicationTrafficSecret s N) =
    (·.bind fun x => nextSecret H x)^[N] (c.secret H (applicationTrafficSecret₀ s)) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- Rounds are not skipped. -/
theorem secret_absent (shared T) :
    Connection.secret H ⟨none, shared, T⟩ earlySecret = Extract H (.replicate H.L 0) (.replicate H.L 0) := by
  simp [earlySecret, Connection.secret, Connection.input]

/-- The two readings of "ClientHello" differ after a retry only. -/
theorem hello_readings (h : T .helloRetryRequest = none ∧ T .clientHello₂ = none) :
    T.through H .clientHello₂ = T.through H .clientHello₁ := by
  rw [through_of_no_retry (.inr h.1), through_of_no_retry (.inr h.1)]
  simp [Place.range, Place.sequence, List.takeWhile, List.filterMap_cons, h]

theorem Exporter_none (Secret label) : Exporter H Secret label none n = Exporter H Secret label (some []) n := rfl

/-! ## 4.5 Authentication messages -/

theorem covered_injective {s t} (h : covered s X = covered t Y) : s = t ∧ X = Y := by
  simp only [covered, List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨e, h⟩ := List.append_inj h (by cases s <;> cases t <;> decide)
  exact ⟨by cases s <;> cases t <;> first | rfl | exact absurd e (by decide), by simpa using h⟩

theorem checkMAC_eq_ok {expected : Vector Byte H.L} : checkMAC H expected X = .ok () ↔ X = expected.toList := by
  simp only [checkMAC, forbid_eq_ok]; simp; rintro rfl; simp

theorem checkCertificateVerify_eq_ok {e offered key} : checkCertificateVerify e offered key X Y = .ok () ↔
    ∃ a σ s, message 15 CertificateVerify (a, σ) = some Y ∧ a ∈ offered ∧ scheme a = some s ∧
      verifies e s key X σ = some true := by
  simp only [checkCertificateVerify, bind_eq_ok, orAbort_eq_ok, opened_eq_some (T := CertificateVerify) rfl,
    forbid_eq_ok, Prod.exists]
  refine exists₂_congr fun a σ => ?_
  cases scheme a <;> simp
  grind

/-! ## 4.3.11 Pre-shared key extension -/

theorem obfuscatedAge_eq (age add : ℕ) : ((obfuscatedAge age add).val : ZMod (2 ^ 32)) = age + add := by
  rw [← Int.cast_natCast, obfuscatedAge, coe_mod, ZMod.intCast_mod]; simp

theorem recoveredAge_obfuscatedAge {age : ℕ} (h : age < 2 ^ 32) (add) :
    (recoveredAge (obfuscatedAge age add) add).val = age := by
  simp only [recoveredAge, obfuscatedAge, val_mod]; omega

theorem usable_lt {age lifetime} (h : usable age lifetime) : age < 2 ^ 32 := by
  simp only [usable, decide_eq_true_eq] at h; omega

/-- The two readings of the function for the binder agree unless a retry brings another function. -/
theorem binder_readings (PSK external) (retry : Option (Bytes × Bytes)) (M) :
    binder .associated H PSK external (retry.map (H, ·)) M = binder .negotiated H PSK external (retry.map (H, ·)) M := by
  cases retry <;> rfl

/-! ## 5 Record protocol -/

theorem suite_usable {c S} (h : suite c = some S) : Usable S.AEAD := by
  unfold suite at h; split at h <;> cases h <;> exact ⟨by decide, by bound⟩

theorem nonce_eq (iv : Vector Byte n) (s : ℕ) : nonce iv s = digits n s ^^^ iv := by
  conv => rhs; rw [← digits_value iv]
  ext i hi j hj
  simp only [nonce, digits, getElem_xor_bytes, Vector.getElem_ofFn, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor,
    BitVec.getLsbD_ofNat, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_div_two_pow, Nat.testBit_xor]
  simp [hj, Bool.xor_comm]

theorem nonce_injective (h : 8 ≤ n) (iv : Vector Byte n) : Function.Injective fun s : Fin (2 ^ 64) => nonce iv s := by
  intro s t e
  have lt (s : Fin (2 ^ 64)) : value iv ^^^ s < 256 ^ n := by
    rw [show 256 ^ n = 2 ^ (8 * n) from (pow_mul 2 8 n).symm]
    exact Nat.xor_lt_two_pow (by simpa [pow_mul] using value_lt iv) (s.2.trans_le (by gcongr; omega))
  have := congrArg (value ·.toList) e
  simp only [nonce, value_digits, Nat.mod_eq_of_lt (lt _)] at this
  exact Fin.ext (by simpa [← Nat.xor_assoc] using congrArg (value iv ^^^ ·) this)

/-- The additional data are the record header. -/
theorem additionalData_append {t v : ℕ} (h : Record.write (t, v, X) = some Y) :
    Y = (additionalData t v X.length).toList ++ X := by
  simp only [Ty.write, prefixed, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, ⟨-, rfl⟩, _, ⟨_, ⟨hv, rfl⟩, _, ⟨hX, rfl⟩, rfl⟩, rfl⟩ := h
  rw [additionalData, show t * 256 ^ 4 + v * 256 ^ 2 = (t * 256 ^ 2 + v) * 256 ^ 2 by ring,
    digits_append 3 2 _ _ (by omega), digits_append 1 2 _ _ hv]
  simp only [List.append_assoc]; rfl

theorem unpadded_eq_some {c} : unpadded X = some c ↔ c.type ≠ 0 ∧ ∃ padding, X = c.inner padding := by
  have last {m : ℕ} (p : Fin m → Bool) (i) :
      ((List.finRange m).filter p).getLast? = some i ↔ p i ∧ ∀ j > i, ¬p j := by
    have sorted : ((List.finRange m).filter p).Pairwise (· < ·) := (List.pairwise_lt_finRange m).filter p
    have top {j} (h : ((List.finRange m).filter p).getLast? = some j) : p j ∧ ∀ k > j, ¬p k := by
      obtain ⟨l, e⟩ := List.getLast?_eq_some_iff.1 h
      have mem (k) : k ∈ l ++ [j] ↔ p k := by simp [← e]
      refine ⟨(mem j).1 (by simp), fun k hk hp => ?_⟩
      rw [e, List.pairwise_append] at sorted
      rcases List.mem_append.1 ((mem k).2 hp) with h | h
      · exact hk.not_gt (sorted.2.2 k h j (by simp))
      · simp_all
    refine ⟨top, fun h => ?_⟩
    obtain e | ⟨j, e⟩ := Option.eq_none_or_eq_some ((List.finRange m).filter p).getLast?
    · simp_all
    · have := top e; rw [e]; rcases lt_trichotomy i j with l | rfl | l <;> simp_all
  simp only [unpadded, Option.map_eq_some_iff, last, Content.inner]
  constructor
  · rintro ⟨i, ⟨h, zero⟩, rfl⟩
    refine ⟨by simpa using h, X.length - (i + 1), ?_⟩
    rw [toList_first, Fin.getElem_fin, getElem_first, ← List.take_succ_eq_append_getElem]
    refine (List.take_append_drop (i + 1) X).symm.trans (congrArg _ (List.eq_replicate_iff.2 ?_))
    refine ⟨by simp, List.forall_mem_iff_forall_getElem.2 fun j hj => ?_⟩
    simpa using zero ⟨i + 1 + j, by simp at hj; omega⟩ (by simp [Fin.lt_def]; omega)
  · rintro ⟨h, padding, rfl⟩
    refine ⟨⟨c.fragment.length, by simp⟩, ⟨by simpa using h, fun j hj => ?_⟩, by simp⟩
    have : c.fragment.length < j := hj
    simp [List.getElem_append_right this.le, List.getElem_cons, Nat.sub_ne_zero_of_lt this]

variable {A : AEAD} {k : Keys A} {s limit c}

theorem deprotect_eq_ok {validated bound t v C} : deprotect validated bound k s (t, v, C) limit = .ok c ↔
    t = 23 ∧ (validated → v = 0x0303) ∧ C.length ≤ 2 ^ 14 + 256 ∧ c.type ∈ [21, 22, 23] ∧ ¬c.void ∧ ∃ padding,
      A.tryDecrypt k.key (nonce k.iv s) (additionalData t v C.length) C = some (c.inner padding) ∧
      c.fragment.length + 1 + (if bound = .plaintext then padding else 0) ≤ min limit (2 ^ 14 + 1) := by
  simp only [deprotect, bind_eq_ok, forbid_eq_ok, orAbort_eq_ok, exists_const]
  constructor
  · rintro ⟨a, P, e, b, u⟩
    obtain ⟨-, padding, rfl⟩ := unpadded_eq_some.1 u
    simp only [u] at b
    cases bound <;> simp [Content.inner] at * <;> grind
  · rintro ⟨rfl, a, b, t, v, padding, e, l⟩
    have u := (unpadded_eq_some (c := c)).2 ⟨by rintro h; simp [h] at t, padding, rfl⟩
    refine ⟨by simp; grind, _, e, ?_, u⟩
    simp only [u]
    cases bound <;> simp [Content.inner] at * <;> grind

theorem deprotect_protect [A.Correct] {padding R} (h : protect k s c padding limit = some R) (validated bound) :
    ∃ r, Record.parse R = some r ∧ deprotect validated bound k s r limit = .ok c := by
  simp only [protect, guard, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_right_eq_some, Option.failure_eq_none] at h
  obtain ⟨-, ⟨⟨t, v, l, m⟩, -⟩, C, e, w⟩ := h
  refine ⟨_, (Ty.parse_eq_some rfl).2 w, deprotect_eq_ok.2 ⟨rfl, fun _ => rfl, by simpa, t, v, padding, ?_, ?_⟩⟩
  · simpa using A.tryDecrypt_tryEncrypt _ _ _ _ e
  · simp only [Content.inner, List.length_append, List.length_singleton, List.length_replicate] at l
    split <;> omega

/-- A receiver that bounds the whole plaintext accepts less. -/
theorem deprotect_bound {validated r} (h : deprotect validated .plaintext k s r limit = .ok c) :
    deprotect validated .content k s r limit = .ok c := by
  obtain ⟨t, v, C⟩ := r
  rw [deprotect_eq_ok] at *
  grind

theorem withinGCM_iff (n : ℕ) : withinGCM n ↔ (n : ℝ) ≤ 2 ^ (24.5 : ℝ) := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, ← Real.rpow_mul_natCast zero_le_two,
    withinGCM, decide_eq_true_eq]
  norm_num
  norm_cast

/-! ## 4.3.8, 7.4 Key shares and shared secrets -/

section
variable {p g : ℕ} [NeZero p]

theorem value_power (y x : ℕ) : value (digits (width p) (powMod y x p)) = y ^ x % p := by
  rw [value_digits, powMod_eq, Nat.mod_eq_of_lt ((Nat.mod_lt _ (NeZero.pos p)).trans (width_isLeast p).1.2)]

theorem finiteField_agree (checked) (x : ℕ) (Y : Vector Byte (width p)) : (finiteField p g checked).agree x Y =
    if (1 < value Y ∧ value Y + 1 < p) ∧ (checked → 1 < value Y ^ x % p ∧ value Y ^ x % p + 1 < p) then
      some (digits (width p) (value Y ^ x % p)) else none := by
  simp only [finiteField, guard, powMod_eq]
  split_ifs <;> first | rfl | tauto

/-- Both sides compute `g ^ (a * b)`. -/
theorem finiteField_shared {checked} {a b : ℕ} {B Z : Vector Byte (width p)}
    (hB : (finiteField p g checked).share b = some B) (h : (finiteField p g checked).agree a B = some Z) :
    (value Z : ZMod p) = g ^ (a * b) := by
  rw [finiteField_agree] at h
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  cases hB
  rw [← powMod_eq, value_power, value_power, mul_comm a, pow_mul]
  simp

/-- For a safe prime and an exponent in the range of SP 800-56A, the test on Z never fails. -/
theorem finiteField_checked {q x : ℕ} (hp : p.Prime) (hq : q.Prime) (e : p = 2 * q + 1) (hx : 1 ≤ x ∧ x < q)
    (Y : Vector Byte (width p)) :
    (finiteField p g true).agree x Y = (finiteField p g false).agree x Y := by
  have := Fact.mk hp
  have cast {z : ℕ} (h : z < p) (h0 : (z : ZMod p) ≠ 0) : (z : ZMod p) ^ 2 ≠ 1 ↔ 1 < z ∧ z + 1 < p := by
    have a : (z : ZMod p) = 1 ↔ z = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hp.one_lt]
    have b : (z : ZMod p) = -1 ↔ z + 1 = p := by
      rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_succ, ZMod.natCast_eq_zero_iff]
      exact ⟨fun d => by have := Nat.le_of_dvd z.succ_pos d; omega, fun e => e ▸ dvd_rfl⟩
    have : z ≠ 0 := by rintro rfl; simp at h0
    rw [Ne, sq_eq_one_iff, a, b]; omega
  simp only [finiteField_agree]
  refine if_congr (and_congr_right fun h => ?_) rfl rfl
  have h0 : (value Y : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).1 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have : 1 < value Y ^ x % p ∧ value Y ^ x % p + 1 < p := by
    rw [← cast (Nat.mod_lt _ hp.pos) (by simp [h0])]
    refine mt (fun z => ?_) ((cast (by omega) h0).2 h)
    have := pow_gcd_eq_one.2 ⟨show (value Y : ZMod p) ^ (2 * x) = 1 by simpa [mul_comm 2, pow_mul] using z,
      show _ ^ (2 * q) = 1 by simpa [show p - 1 = 2 * q by omega] using ZMod.pow_card_sub_one_eq_one h0⟩
    rwa [Nat.gcd_mul_left, (Nat.coprime_of_lt_prime (by omega) hx.2 hq).symm.gcd_eq_one] at this
  simp [this]

end

namespace NistCurve
variable (E : NistCurve)

theorem coordinateLength_eq : E.coordinateLength = width E.field.q := by cases E <;> decide +kernel

theorem val_lt (a : E.field) : Fq.val a < 256 ^ E.coordinateLength :=
  (Fq.val_lt a).trans (E.coordinateLength_eq ▸ (width_isLeast _).1.2)

/-- The number is the structure UncompressedPointRepresentation. -/
theorem represent_eq (Q) : (Ty.constant 1 4 ⨾ .uint E.coordinateLength ⨾ .uint E.coordinateLength).write
    ((), Fq.val Q.1, Fq.val Q.2) = some (E.represent Q).toList := by
  have := digits_append (1 + E.coordinateLength) _ (4 * 256 ^ E.coordinateLength + Fq.val Q.1) _ (E.val_lt Q.2)
  rw [digits_append _ _ _ _ (E.val_lt Q.1), add_assoc, ← two_mul] at this
  simp [Ty.write, val_lt, represent, this]

theorem point_eq_some {share Q} : E.point share = some Q ↔ share = E.represent Q ∧ E.domain.OnCurve (some Q) := by
  obtain ⟨x, y⟩ := Q
  have hx := E.val_lt x; have hy := E.val_lt y
  have pos : 0 < 256 ^ E.coordinateLength := by positivity
  have : (4 * 256 ^ E.coordinateLength + Fq.val x) * 256 ^ E.coordinateLength + Fq.val y <
      256 ^ (1 + 2 * E.coordinateLength) := by rw [pow_add, two_mul, pow_add]; nlinarith
  rw [← Vector.toList_inj, represent, eq_digits_iff this]
  simp only [point, guard, Option.bind_eq_bind, Option.bind_eq_some_iff, Fq.ofNat?_eq_some, Option.pure_def,
    Option.ite_none_right_eq_some, Option.failure_eq_none, Option.some.injEq, Prod.mk.injEq, Vector.length_toList]
  generalize 256 ^ E.coordinateLength = b at *
  constructor
  · rintro ⟨-, ⟨h, -⟩, _, h₁, _, h₂, -, ⟨h₃, -⟩, rfl, rfl⟩
    refine ⟨⟨trivial, ?_⟩, h₃⟩
    rw [← h, ← h₁, ← h₂, Nat.div_add_mod', Nat.div_add_mod']
  · rintro ⟨⟨-, e⟩, h⟩
    have d {u v : ℕ} (h : v < b) : (u * b + v) / b = u := by
      rw [add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt h, zero_add]
    simp [e, d hx, d hy, Nat.mul_add_mod_of_lt hx, Nat.mul_add_mod_of_lt hy, h]

end NistCurve

end Standards.Rfc9846Second
