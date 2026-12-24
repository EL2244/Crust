import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.PEquiv
import Mathlib.Algebra.Order.Floor.Div
import Standards.Basic.Lemmas
import Standards.Rfc7515Second

/-! # RFC 7515, second text: formats as partial equivalences, base64 as digits and bits, validity as a relation -/
namespace Standards.Rfc7515Second
variable {R S α V : Type} {w : ℕ}

/-! ## 1.1 -/

namespace Format
variable {f : Format R S} {g : Format S α}

/-- What is written is read back, and nothing else is read. -/
def Lawful (f : Format R α) : Prop := ∀ a, f.read (f.write a) = some a
def Exact (f : Format R α) : Prop := ∀ r a, f.read r = some a → f.write a = r
def Bijective (f : Format R α) : Prop := ∀ r a, f.read r = some a ↔ r = f.write a

theorem bijective_iff : f.Bijective ↔ f.Lawful ∧ f.Exact :=
  ⟨fun h => ⟨fun _ => (h ..).2 rfl, fun _ _ e => ((h ..).1 e).symm⟩, fun h _ _ => ⟨fun e => (h.2 _ _ e).symm, (· ▸ h.1 _)⟩⟩

/-- Such a format is a partial equivalence of Mathlib whose inverse is total. -/
def Bijective.toPEquiv (h : f.Bijective) : R ≃. S where
  toFun := f.read
  invFun a := some (f.write a)
  inv r a := by simp [h r a, eq_comm]

theorem Lawful.injective (h : f.Lawful) : Function.Injective f.write := fun a b e =>
  Option.some.inj (by rw [← h a, e, h b])

theorem Lawful.comp (hf : f.Lawful) (hg : g.Lawful) : (f ≫ g).Lawful := fun a => by simp [Format.comp, hf _, hg _]

theorem Bijective.comp (hf : f.Bijective) (hg : g.Bijective) : (f ≫ g).Bijective := fun r a => by
  simp [Format.comp, Option.bind_eq_some_iff, hf _, hg _]

theorem Lawful.exact [DecidableEq R] (h : f.Lawful) : f.exact.Bijective := fun r a => by
  simp only [Format.exact, Option.filter_eq_some_iff, decide_eq_true_eq]
  exact ⟨fun e => e.2.symm, by rintro rfl; exact ⟨h a, rfl⟩⟩

theorem Lawful.each (h : f.Lawful) : f.each.Lawful := fun l => by
  induction l <;> simp_all [Format.each, h _]

theorem Bijective.each (h : f.Bijective) : f.each.Bijective := fun r a => by
  induction r generalizing a <;> cases a <;> simp_all [Format.each, Option.bind_eq_some_iff, h _]

theorem among_bijective [DecidableEq R] {write : α → R} {all : List α} (h : Function.Injective write)
    (complete : ∀ a, a ∈ all) : (among write all).Bijective := fun r a => by
  refine ⟨fun e => (by simpa using List.find?_some e : write a = r).symm, fun e => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 
    ((List.find?_isSome (p := fun b => decide (write b = r))).2 ⟨a, complete a, decide_eq_true e.symm⟩)
  rw [h ((by simpa using List.find?_some hb : write b = r).trans e)] at hb; exact hb

theorem only_bijective (p : α → Prop) [DecidablePred p] : (only p).Bijective := fun r ⟨a, ha⟩ => by
  simp only [only]; split <;> simp_all; rintro rfl; contradiction

theorem length_bijective (n : ℕ) : (length (α := α) n).Bijective := fun r a => by
  simp only [length]; split
  · simp_all [← Vector.toList_inj, List.take_of_length_le]
  · simp only [reduceCtorEq, false_iff]; rintro rfl; simp_all

@[simp] theorem length_read {n} (K : Vector α n) : (length n).read K.toList = some K := (length_bijective n _ K).2 rfl

end Format
open Format

theorem utf8_bijective : utf8.Bijective := fun X s => by
  simp only [utf8, String.fromUTF8?]
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; simp [String.fromUTF8, Function.comp_def]
    · rintro rfl; simp [String.fromUTF8, Function.comp_def]
  next h =>
    simp only [reduceCtorEq, false_iff]; rintro rfl
    exact h (by simpa [Function.comp_def] using s.isValidUTF8)

/-- A character with its code. -/
def character : Format Char (Fin 128) := ⟨fun c => .ofNat c.val, fun c => if h : c.toNat < 128 then some (code c h) else none⟩

theorem character_bijective : character.Bijective := fun c a => by
  have (a : Fin 128) : (Char.ofNat a.val).toNat = a := by revert a; decide
  simp only [character]; split
  · simp only [Option.some.injEq]
    exact ⟨by rintro rfl; simp [code], by rintro rfl; exact Fin.ext (this a)⟩
  · simp only [reduceCtorEq, false_iff]; rintro rfl; simp_all

theorem ascii_bijective : ascii.Bijective := fun s a => by
  refine (character_bijective.each s.toList a).trans ⟨fun e => ?_, fun e => ?_⟩
  · rw [← String.ofList_toList (s := s), e]; rfl
  · rw [e]; exact String.toList_ofList

theorem ascii_append (a b : Ascii) : ascii.write (a ++ b) = ascii.write a ++ ascii.write b := by simp [ascii]

/-- On ASCII strings the two notations agree. -/
theorem UTF8_ascii (s : Ascii) : UTF8 (ascii.write s) = ASCII s := by
  have append (a b : String) : UTF8 (a ++ b) = UTF8 a ++ UTF8 b := by simp [UTF8, utf8]
  have one (c : Fin 128) : UTF8 (ascii.write [c]) = ASCII [c] := by revert c; decide +kernel
  induction s with
  | nil => decide +kernel
  | cons c s ih => rw [← List.singleton_append, ascii_append, append, one, ih]; simp [ASCII]

/-! ## 2 -/

theorem number_append (X : List (BitVec w)) (x) : number (X ++ [x]) = 2 ^ w * number X + x.toNat := by simp [number]

theorem number_eq_ofDigits (X : List (BitVec w)) : number X = Nat.ofDigits (2 ^ w) (X.reverse.map (·.toNat)) := by
  induction X using List.reverseRecOn <;> simp_all [number_append, Nat.ofDigits_cons, add_comm]; rfl

theorem number_bytes (X : Bytes) : number X = natOfBytesBE X := by
  induction X using List.reverseRecOn <;> simp_all [number_append, natOfBytesBE, natOfBytesLE, add_comm]; rfl

/-- The bits of a string of digits. -/
def bits (X : List (BitVec w)) : Bits := X.flatMap fun x => bitsMsb x

theorem length_bits (X : List (BitVec w)) : (bits X).length = w * X.length := by
  induction X <;> simp_all [bits, Nat.mul_succ, add_comm]

theorem natOfBitsMsb_append (X Y : Bits) : natOfBitsMsb (X ++ Y) = 2 ^ Y.length * natOfBitsMsb X + natOfBitsMsb Y := by
  simp [natOfBitsMsb, natOfBitsLsb_append, add_comm]

theorem natOfBitsMsb_bits (X : List (BitVec w)) : natOfBitsMsb (bits X) = number X := by
  induction X using List.reverseRecOn with
  | nil => rfl
  | append_singleton X x ih =>
    simp only [bits, List.flatMap_append] at *
    rw [natOfBitsMsb_append, ih, number_append]
    simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem natOfBitsMsb_lt (X : Bits) : natOfBitsMsb X < 2 ^ X.length := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [natOfBitsMsb, testBit_natOfBitsLsb, List.getElem?_eq_none (by simpa)]; rfl

theorem natOfBitsMsb_inj {X Y : Bits} (h : X.length = Y.length) (e : natOfBitsMsb X = natOfBitsMsb Y) : X = Y := by
  have (Z : Bits) (n) (h : Z.length = n) : (bitsMsb (.ofNat n (natOfBitsMsb Z))).toList = Z := by
    subst h; exact congrArg Vector.toList (bitsMsb_ofNat_natOfBitsMsb ⟨Z.toArray, rfl⟩)
  rw [← this X _ h, e, this Y _ rfl]

theorem number_lt (X : List (BitVec w)) : number X < 2 ^ (w * X.length) := by
  rw [← natOfBitsMsb_bits, ← length_bits]; exact natOfBitsMsb_lt _

theorem digits_succ (k N : ℕ) : (digits w (k + 1) N).toList = (digits w k (N / 2 ^ w)).toList ++ [.ofNat w N] := by
  simp only [digits, Vector.toList_ofFn, List.ofFn_succ_last]
  simp [Nat.div_div_eq_div_mul, ← pow_add, Fin.rev_castSucc, mul_add, add_comm]

theorem number_digits (k N : ℕ) : number (digits w k N).toList = N % 2 ^ (w * k) := by
  induction k generalizing N with
  | zero => simp [Nat.mod_one]; rfl
  | succ k ih => rw [digits_succ, number_append, ih, Nat.mul_succ, add_comm (w * k), pow_add, Nat.mod_mul]; simp [add_comm]

theorem digits_number (X : List (BitVec w)) : (digits w X.length (number X)).toList = X := by
  induction X using List.reverseRecOn with
  | nil => rfl
  | append_singleton X x ih =>
    rw [List.length_append, List.length_singleton, digits_succ, number_append, Nat.mul_add_div (Nat.two_pow_pos w),
      Nat.div_eq_of_lt x.isLt, add_zero, ih]
    simp [← BitVec.toNat_inj]

theorem number_inj {X Y : List (BitVec w)} (h : X.length = Y.length) (e : number X = number Y) : X = Y := by
  rw [← digits_number X, h, e, digits_number]

theorem digits_eq_bytesBE {n x : ℕ} (h : x < 2 ^ (8 * n)) : digits 8 n x = bytesBE (.ofNatLT x h) := by
  refine Vector.toList_inj.1 (number_inj (by simp) ?_)
  rw [number_digits, number_bytes, ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_bytesBE, Nat.mod_eq_of_lt h]
  simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem length_groups (X : Bytes) : (groups.write X).length = (4 * X.length) ⌈/⌉ 3 := by
  simp only [groups, Vector.length_toList, ceilDiv, Nat.ceilDiv_eq_add_pred_div]; omega

/-- RFC 4648, 4: zero bits are added on the right to form an integral number of 6-bit groups. -/
theorem bits_groups (X : Bytes) :
    bits (groups.write X) = bitsOfBytesMsb X ++ zeros (6 * ceilDiv (8 * X.length) 6 - 8 * X.length) := by
  have := le_ceilDiv_mul (8 * X.length) 6
  have zero (k) : natOfBitsMsb (List.replicate k false) = 0 := by
    induction k <;> simp_all [List.replicate_succ', natOfBitsMsb_append] <;> rfl
  refine natOfBitsMsb_inj (by simp [length_bits, groups]; omega) ?_
  rw [natOfBitsMsb_bits, natOfBitsMsb_append, natOfBitsMsb_bitsOfBytesMsb, ← number_bytes]
  simp only [groups, number_digits, Vector.toList_replicate, bit_zero, zero, List.length_replicate, add_zero, mul_comm (2 ^ _)]
  refine Nat.mod_eq_of_lt (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (number_lt X) (Nat.two_pow_pos _)) ?_)
  rw [← pow_add]; congr 1; omega

/-- The octets that are read are the whole octets in the bits. -/
theorem groups_read {G X} : groups.read G = some X ↔
    G.length % 4 ≠ 1 ∧ bitsOfBytesMsb X = (bits G).take (8 * (6 * G.length / 8)) := by
  have split := List.take_append_drop (8 * (6 * G.length / 8)) (bits G)
  have e := congrArg natOfBitsMsb split
  have l := length_bits G
  have lt := natOfBitsMsb_lt ((bits G).take (8 * (6 * G.length / 8)))
  have lt' := natOfBitsMsb_lt ((bits G).drop (8 * (6 * G.length / 8)))
  rw [natOfBitsMsb_append, natOfBitsMsb_bits] at e
  rw [List.length_take, min_eq_left (by omega)] at lt
  rw [List.length_drop, l] at e lt'
  simp only [groups, Option.ite_none_left_eq_some, Option.some.injEq, and_congr_right_iff]
  rw [← e, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt lt', add_zero]
  refine fun _ => ⟨?_, fun h => number_inj (by have := congrArg List.length h; simp at this ⊢; omega) ?_⟩
  · rintro rfl
    refine natOfBitsMsb_inj (by simp; omega) ?_
    rw [natOfBitsMsb_bitsOfBytesMsb, ← number_bytes, number_digits, Nat.mod_eq_of_lt lt]
  · rw [number_digits, Nat.mod_eq_of_lt lt, ← h, natOfBitsMsb_bitsOfBytesMsb, number_bytes]

theorem groups_lawful : groups.Lawful := fun X => by
  have := length_groups X
  rw [Nat.ceilDiv_eq_add_pred_div] at this
  rw [groups_read, bits_groups, List.take_left' (by simp; omega)]
  exact ⟨by omega, rfl⟩

theorem alphabet_url : (alphabet (code '-') (code '_')).Bijective :=
  among_bijective (by intro a b; revert a b; decide +kernel) (by decide +kernel)

theorem alphabet_standard : (alphabet (code '+') (code '/')).Bijective :=
  among_bijective (by intro a b; revert a b; decide +kernel) (by decide +kernel)

theorem base64url_bijective : base64url.Bijective :=
  ((bijective_iff.1 alphabet_url).1.each.comp groups_lawful).exact

/-- The encoding of the empty sequence is empty, and no encoding has a period or a pad character. -/
theorem BASE64URL_eq_nil {X} : BASE64URL X = [] ↔ X = [] :=
  ⟨fun e => (bijective_iff.1 base64url_bijective).1.injective (e.trans (by decide +kernel)), by rintro rfl; decide +kernel⟩

theorem not_mem_BASE64URL (X) : period ∉ BASE64URL X ∧ code '=' ∉ BASE64URL X := by
  have (v : BitVec 6) :
      (alphabet (code '-') (code '_')).write v ≠ period ∧ (alphabet (code '-') (code '_')).write v ≠ code '=' := by
    revert v; decide +kernel
  simp [BASE64URL, base64url, exact, base64url.lenient, comp, each, this]

/-- The two decoders differ on some strings. -/
theorem lenient_ne : base64url.lenient.read [code 'A', code 'B'] = some [0] ∧ base64url.read [code 'A', code 'B'] = none := by
  decide +kernel

theorem required_read {name} {f : Format V α} {m a} :
    (required name f).read m = some a ↔ ∃ v, m.lookup name = some v ∧ f.read v = some a := Option.bind_eq_some_iff

theorem optional_read {name} {f : Format V α} {m a} : (optional name f).read m = some a ↔
    m.lookup name = none ∧ a = none ∨ ∃ b, (required name f).read m = some b ∧ a = some b := by
  simp only [optional, required]; cases m.lookup name <;> simp [eq_comm]

@[simp] theorem toOption_require (r) (a : Option α) : (require r a).toOption = a := by cases a <;> rfl

@[simp] theorem toOption_ensure (r) (p : Prop) [Decidable p] : (ensure r p).toOption = guard p := by
  unfold ensure guard; split <;> rfl

@[simp] theorem toOption_bind {β} (x : Result α) (f : α → Result β) :
    (x >>= f).toOption = x.toOption >>= fun a => (f a).toOption := by cases x <;> rfl

@[simp] theorem toOption_map {β} (x : Result α) (f : α → β) : (f <$> x).toOption = f <$> x.toOption := by cases x <;> rfl

@[simp] theorem toOption_pure (a : α) : (pure a : Result α).toOption = some a := rfl

@[simp] theorem toOption_ok (a : α) : (.ok a : Result α).toOption = some a := rfl

@[simp] theorem toOption_error (r) : (.error r : Result α).toOption = none := rfl

@[simp] theorem toOption_throw (r) : (throw r : Result α).toOption = none := rfl

@[simp] theorem toOption_ite (p : Prop) [Decidable p] (x y : Result α) :
    (if p then x else y).toOption = if p then x.toOption else y.toOption := by split <;> rfl

@[simp] theorem toOption_dite (p : Prop) [Decidable p] (x : p → Result α) (y) :
    (dite p x y).toOption = if h : p then (x h).toOption else (y h).toOption := by split <;> rfl

theorem toOption_mapM {β : Type} (f : α → Result β) (l : List α) : (l.mapM f).toOption = l.mapM fun a => (f a).toOption := by
  induction l <;> simp_all [Option.map_eq_bind]

@[simp] theorem guard_bind (p : Prop) [Decidable p] (f : Unit → Option α) :
    (guard p : Option Unit).bind f = if p then f () else none := by unfold guard; split <;> rfl

/-- The same for long chains, which `simp` traverses once in this form. -/
theorem guard_then (p : Prop) [Decidable p] (f : Unit → Option α) :
    (guard p >>= f) = if p then f () else none := guard_bind p f

theorem some_then {β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem none_then {β : Type} (f : α → Option β) : (none >>= f) = none := rfl

theorem then_congr {β : Type} {x : Option α} {f g : α → Option β} (h : ∀ a, x = some a → f a = g a) :
    (x >>= f) = (x >>= g) := by cases x; exacts [rfl, h _ rfl]

theorem then_eq_some {β : Type} {x : Option α} {f : α → Option β} {b} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

@[simp] theorem isSome_guard (p : Prop) [Decidable p] : (guard p : Option Unit).isSome = decide p := by
  unfold guard; split <;> simp [*]

@[simp] theorem guard_eq_some (p : Prop) [Decidable p] (u) : (guard p : Option Unit) = some u ↔ p := by
  unfold guard; split <;> simp [*]

theorem isOk_eq (x : Result α) : x.isOk = x.toOption.isSome := by cases x <;> rfl

theorem eq_ok {x : Result α} {a} : x = .ok a ↔ x.toOption = some a := by cases x <;> simp [Except.toOption]

variable [Json V]

/-- The formats of a model of JSON are injections whose images they read. -/
structure Json.Lawful (V : Type) [Json V] : Prop where
  string : (string (V := V)).Bijective
  integer : (integer (V := V)).Bijective
  array : (array (V := V)).Bijective
  members : (members (V := V)).Bijective

theorem encoded_bijective (h : Json.Lawful V) : (encoded (V := V)).Bijective :=
  h.string.comp (ascii_bijective.comp base64url_bijective)

/-! ## 4 -/

/-- The JOSE Header is the disjoint union of its parts. -/
theorem joseHeader_eq_ok {P} {U : List (Object V)} {h} : joseHeader P U = .ok h ↔
    ∃ m, parse P = .ok m ∧ h.val = m ++ U.flatMap (·.val) := by
  simp only [joseHeader, eq_ok, toOption_bind, toOption_require, Option.bind_eq_bind, Option.bind_eq_some_iff,
    only_bijective _ _]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-! ## 4.1.6 -/

theorem base64_bijective : base64.Bijective := by
  have (v : BitVec 6) : (alphabet (code '+') (code '/')).write v ≠ code '=' := by revert v; decide +kernel
  refine Lawful.exact fun X => ?_
  have law := (bijective_iff.1 alphabet_standard).1.each.comp groups_lawful X
  simp only [comp, padding, Function.comp, Option.bind_eq_bind, Option.bind_some] at law ⊢
  rw [List.takeWhile_append_of_pos (by simp [each, this]), List.takeWhile_replicate]
  simpa using law

theorem x5c_bijective (h : Json.Lawful V) : (x5c (V := V)).Bijective :=
  h.array.comp ((h.string.comp (ascii_bijective.comp base64_bijective)).each.comp (only_bijective _))

/-! ## 4.1.9 -/

theorem mediaType_read_write (t : String) (h : '/' ∈ t.toList) : mediaType.read (mediaType.write t) = some t := by
  simp only [mediaType]; split
  next short =>
    obtain ⟨⟨r, e⟩, hr⟩ := short
    have : t.toList.drop "application/".length = r := by rw [← e]; exact List.drop_left' (by decide +kernel)
    simp only [this] at hr ⊢
    simp [hr, ← String.toList_inj, ← e]
  next => simp

/-! ## 4.1.11 -/

/-- What a strict recipient accepts, a lenient one accepts too. -/
theorem check_of_strict {f d U} {h : Object V} (e : Support.check ⟨f, true⟩ d U h = .ok ()) :
    Support.check ⟨f, false⟩ d U h = .ok () := by
  simp only [Support.check, eq_ok, toOption_bind, toOption_require, toOption_ensure, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at *
  obtain ⟨l, hl, e⟩ := e
  exact ⟨l, hl, by simp at e ⊢; exact fun a ha => (e a ha).1⟩

/-! ## 7.1 -/

theorem segments_bijective (n : ℕ) [NeZero n] : (segments n).Bijective := fun s v => by
  simp only [segments, comp, periods, Option.bind_eq_bind, Option.bind_eq_some_iff, ascii_bijective _,
    base64url_bijective.each _, length_bijective _ _, Option.some.injEq, Function.comp, exists_eq_left']
  constructor
  · rintro ⟨a, rfl, _, e, rfl⟩; rw [← e, List.intercalate_splitOn]
  · rintro rfl
    refine ⟨_, rfl, _, List.splitOn_intercalate _ ?_ ?_, rfl⟩
    · simp only [each, List.forall_mem_map]; exact fun X _ => (not_mem_BASE64URL X).1
    · have := NeZero.ne n; simp [each, length, ← List.length_eq_zero_iff, this]

theorem compact_bijective : compact.Bijective := (segments_bijective 3).comp fun ⟨⟨v⟩, hv⟩ ⟨P, p, s⟩ => by
  match v, hv with | [a, b, c], _ => simp [Option.bind_eq_some_iff, utf8_bijective _]

/-- The string of 3.1, 5.1 and 7.1. Its part before the second period is the JWS Signing Input (A.1.2). -/
theorem compact_write (c : Compact) : compact.write c = ascii.write
    (BASE64URL (UTF8 c.protectedHeader) ++ [period] ++ BASE64URL c.payload ++ [period] ++ BASE64URL c.signature) := by
  simp [compact, segments, comp, periods, each, length, List.intercalate]

theorem signingInput_prefix (c : Compact) : UTF8 (compact.write c) =
    signingInput c.protectedHeader c.payload ++ ASCII (period :: BASE64URL c.signature) := by
  simp [compact_write, UTF8_ascii, signingInput, encodedHeader, ASCII]

/-! ## 5.2 -/

/-- A signature is valid if the header is accepted and its algorithm validates. -/
def Valid (S : Support V) (validator : Validator V) (payload : Bytes) (s : Signed V) : Prop :=
  ∃ h alg, s.accept S = .ok h ∧ (required "alg" (Json.string ≫ ascii)).read h.val = some alg ∧
    validator alg h (signingInput s.protectedHeader payload) s.signature = .ok ()

variable {S : Support V} {validator : Validator V}

theorem validate_iff {payload} {s : Signed V} : s.validate S validator payload = .ok () ↔ Valid S validator payload s := by
  simp [Signed.validate, Valid, eq_ok, Option.bind_eq_some_iff, algorithm]

theorem validateCompact_iff {r payload} : validateCompact S validator r = .ok payload ↔
    ∃ P signature, r = compact.write ⟨P, payload, signature⟩ ∧ Valid S validator payload ⟨⟨P, .empty⟩, signature⟩ := by
  simp only [validateCompact, eq_ok, ← validate_iff, toOption_bind, toOption_require, toOption_pure, Option.bind_eq_bind,
    Option.bind_eq_some_iff, compact_bijective _, Option.some.injEq]
  exact ⟨fun ⟨⟨P, _, s⟩, e, _, v, rfl⟩ => ⟨P, s, e, v⟩, fun ⟨_, _, e, v⟩ => ⟨_, e, _, v, rfl⟩⟩

/-- A JWS in a JSON serialization is accepted only with a valid signature. -/
theorem exists_valid {r payload outcomes} (e : validateJSON S validator r = .ok (payload, outcomes)) :
    ∃ s, Valid S validator payload s := by
  simp only [validateJSON, eq_ok, toOption_bind, toOption_require, toOption_pure, toOption_ensure, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, -, _, -, _, -, _, -, _, any, rfl, -⟩ := e
  simp [isOk_eq, Option.isSome_iff_exists, Option.bind_eq_some_iff, ← eq_ok] at any
  obtain ⟨_, -, _, s, -, v⟩ := any
  exact ⟨s, validate_iff.1 v⟩

/-! ## C -/

/-- The padding depends on the length of the string without it. -/
theorem padCharacters_eq (X : Bytes) : ∃ k, padCharacters (BASE64URL X).length = some k ∧
    (base64.write X).length = (BASE64URL X).length + k := by
  have := length_groups X
  rw [Nat.ceilDiv_eq_add_pred_div] at this
  simp only [BASE64URL, base64url, base64, exact, base64url.lenient, comp, each, padding, Function.comp, List.length_map,
    List.length_append, List.length_replicate, val_mod, padCharacters]
  split <;> simp at * <;> omega

/-! ## F -/

theorem withPayload_compact (field) (P payload signature : Bytes) :
    withPayload field (periods.write [BASE64URL P, BASE64URL payload, BASE64URL signature]) =
      periods.write [BASE64URL P, field, BASE64URL signature] := by
  rw [withPayload, periods, List.splitOn_intercalate _ (by simp [not_mem_BASE64URL]) (by simp)]; rfl

/-- A detached JWS has the form of one with an empty payload, and re-insertion restores it. -/
theorem attach_detach (P payload signature : Bytes) :
    let s := periods.write [BASE64URL P, BASE64URL payload, BASE64URL signature]
    detach s = periods.write [BASE64URL P, BASE64URL [], BASE64URL signature] ∧ attach payload (detach s) = s := by
  have : [] = BASE64URL [] := (BASE64URL_eq_nil.2 rfl).symm
  simp only [detach, attach, this, withPayload_compact, and_self]

end Standards.Rfc7515Second
