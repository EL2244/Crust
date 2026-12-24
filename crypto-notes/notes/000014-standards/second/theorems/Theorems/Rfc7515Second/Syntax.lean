import Standards.Rfc5116.Lemmas
import Standards.Rfc7515
import Theorems.Rfc7515Second.Mathematics

/-! # RFC 7515: the two texts agree on encodings, headers and serializations

The JSON values of the first text are a model of `Json`. It has one error, so results are compared after
`Except.toOption`, and it keeps ASCII strings as strings, which `ascii.write` gives. -/
namespace Standards.Rfc7515Second.Agree
open Format Rfc4648
open Rfc7515 (Implementation)
variable {α : Type}

/-! ## 1.1 -/

theorem utf8_eq : utf8 = ⟨Rfc7515.UTF8, Rfc7515.UTF8.decode⟩ := rfl

theorem ASCII_eq (s : Ascii) : Rfc7515.ASCII (ascii.write s) = ASCII s := by
  have (c : Fin 128) : BitVec.ofNat 8 (Char.ofNat c.val).toNat = .ofNatLT c.val (by omega) := by revert c; decide +kernel
  simp [Rfc8032.ascii, ascii, ASCII, this]

theorem sized_eq (n : ℕ) : Rfc7515.sized n = (length n).read := rfl

/-! ## 2 -/

/-- An encoding of RFC 4648 with groups of six bits, and its table. -/
abbrev six (A : Vector Char (2 ^ 6)) : Encoding := ⟨6, 4, A, by decide⟩

def table (A : Vector Char (2 ^ 6)) : Format Char (Fin (2 ^ 6)) := ⟨(A[·]), A.finIdxOf?⟩

theorem blocks_bits (G : List (BitVec 6)) :
    ((List.finRange ((bits G).length / 6)).map fun i => BitVec.ofNat 6 (natOfBitsMsb (block 6 (bits G) i))) = G := by
  refine List.ext_getElem (by simp [length_bits]) fun i h h' => ?_
  have : ((bits G).drop (6 * i)).take 6 = bits [G[i]] := by
    have l := length_bits (G.take i)
    conv => lhs; rw [← List.take_append_drop i G, List.drop_eq_getElem_cons h']
    simp only [bits, List.flatMap_append, List.flatMap_cons] at *
    rw [List.drop_left' (l.trans (by simp; omega)), List.take_left' (by simp)]; simp
  simp [this, natOfBitsMsb_bits, number]

theorem encode_eq {A T} (hT : ∀ v : BitVec 6, A[v.toFin] = T v) (X) : (six A).encode X = .ofList
    ((groups.write X).map T ++ .replicate (ceilDiv (groups.write X).length 4 * 4 - (groups.write X).length) '=') := by
  have := bits_groups X
  rw [mul_comm 6, ← length_bitsOfBytesMsb] at this
  have (B) (e : B = bits (groups.write X)) : ((List.finRange (B.length / 6)).map fun i =>
      A[(BitVec.ofNat 6 (natOfBitsMsb (block 6 B i))).toFin]) = (groups.write X).map T := by
    subst e; conv => rhs; rw [← blocks_bits (groups.write X), List.map_map]
    exact List.map_congr_left fun _ _ => hT _
  simp only [Encoding.encode, Encoding.padding]
  rw [this _ (Eq.symm ‹_›), List.length_map]

theorem decode_iff {A} (hA : (table A).Bijective) (pad : ∀ i : Fin (2 ^ 6), A[i] ≠ '=') {s X} :
    (six A).decode true s = some X ↔ s = (six A).encode X := by
  have map (l : List Char) (g) : l.mapM A.finIdxOf? = some g ↔ l = g.map (A[·]) := hA.each l g
  have flat (g : List (Fin (2 ^ 6))) :
    (g.flatMap fun g => (bitsMsb (BitVec.ofFin g : BitVec 6)).toList) = bits (g.map .ofFin) := by simp [bits, List.flatMap_map]
  simp only [Encoding.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, map, flat, encode_eq fun _ => rfl, guard_bind,
    Option.pure_def, Option.ite_none_right_eq_some, Option.some.injEq, forall_const, Rfc5116.bytesOfBitsMsb_eq_iff,
    toList_first, Encoding.padding]
  constructor
  · rintro ⟨g, e, ⟨hl, hs⟩, zero, hX⟩
    have l := length_bits (g.map fun g => (.ofFin g : BitVec 6))
    have n := congrArg List.length hX
    simp only [e, List.length_map, List.length_take, length_bitsOfBytesMsb] at hl l n hs
    have : bits (g.map .ofFin) = bits (groups.write X) := by
      rw [bits_groups, ← hX]
      conv => lhs; rw [← List.take_append_drop (8 * ((bits (g.map BitVec.ofFin)).length / 8)) (bits _)]
      refine congrArg _ (List.eq_replicate_iff.2 ⟨?_, zero⟩)
      have n : (bits (g.map BitVec.ofFin)).length / 8 = X.length := by omega
      rw [List.length_drop, n, l, hl, n]
    have G : g.map .ofFin = groups.write X := number_inj
      (by have := congrArg List.length this; simp only [length_bits] at this; omega)
      (by rw [← natOfBitsMsb_bits, this, natOfBitsMsb_bits])
    rw [← G, ← String.ofList_toList (s := s), hs]; simp [Function.comp_def]
  · rintro rfl
    have take (k) : ((groups.write X).map (A[·.toFin]) ++ .replicate k '=').takeWhile (· ≠ '=') =
        (groups.write X).map (A[·.toFin]) := by
      rw [List.takeWhile_append_of_pos (by simpa using fun (a : BitVec 6) _ => pad a.toFin), List.takeWhile_replicate]; simp
    have n : (bits (groups.write X)).length / 8 = X.length := by simp [bits_groups, ceilDiv]; omega
    refine ⟨(groups.write X).map (·.toFin), ?_⟩
    simp only [String.toList_ofList, take, List.map_map, Function.comp_def, BitVec.ofFin_toFin, List.map_id', n,
      List.length_map, true_and]
    rw [bits_groups, List.drop_left' (by simp), List.take_left' (by simp)]
    simp [groups]

theorem table_bijective {A : Vector Char (2 ^ 6)} (h : ∀ i : Fin (2 ^ 6), A.finIdxOf? A[i] = some i) :
    (table A).Bijective := fun _ _ => by
  refine ⟨fun e => ?_, by rintro rfl; exact h _⟩
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (Array.finIdxOf?_eq_some_iff.1 hi).1.symm

theorem base64_write (X) : Rfc4648.base64.encode X = ascii.write (base64.write X) := by
  refine (encode_eq (T := fun v => .ofNat ((alphabet (code '+') (code '/')).write v).val) (by decide +kernel) X).trans ?_
  simp only [ascii, base64, exact, comp, padding, each, Function.comp_def, List.map_append,
    List.map_map, List.map_replicate, List.length_map, val_mod, ceilDiv]
  congr 3; omega

theorem base64_read : Rfc4648.base64.decode true = (ascii ≫ base64).read := by
  ext s X
  rw [ascii_bijective.comp base64_bijective s X, show (ascii ≫ base64).write X = _ from (base64_write X).symm]
  exact decode_iff (table_bijective (by decide +kernel)) (by decide +kernel)

theorem base64url_encode (X) : ∃ k, Rfc7515.padding (BASE64URL X).length = some (.ofList (.replicate k '=')) ∧
    Rfc4648.base64url.encode X = ascii.write (BASE64URL X) ++ .ofList (.replicate k '=') := by
  have l := length_groups X
  rw [Nat.ceilDiv_eq_add_pred_div] at l
  refine ⟨ceilDiv (groups.write X).length 4 * 4 - (groups.write X).length, ?_,
    (encode_eq (T := fun v => .ofNat ((alphabet (code '-') (code '_')).write v).val) (by decide +kernel) X).trans ?_⟩
  all_goals simp only [ascii, BASE64URL, base64url, base64url.lenient, exact, comp, each, Function.comp_def,
    List.length_map, Rfc7515.padding, ceilDiv, List.map_map, String.ofList_append]
  replace l : (groups.write X).length % 4 ≠ 1 := by omega
  generalize (groups.write X).length = m at *
  obtain ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ : m % 4 = 0 ∧ (m + (4 - 1)) / 4 * 4 - m = 0 ∨ m % 4 = 2 ∧ (m + (4 - 1)) / 4 * 4 - m = 2 ∨
      m % 4 = 3 ∧ (m + (4 - 1)) / 4 * 4 - m = 1 := by omega
  all_goals rw [h, k]; rfl

theorem pad_not_mem (X) : '=' ∉ (ascii.write (BASE64URL X)).toList := by
  simp only [ascii, String.toList_ofList, List.mem_map, not_exists, not_and]
  exact fun c hc e => (not_mem_BASE64URL X).2
    ((bijective_iff.1 character_bijective).1.injective (a₂ := code '=') e ▸ hc)

theorem takeWhile_pad {s : String} (h : '=' ∉ s.toList) (k) :
    (s ++ .ofList (.replicate k '=')).toList.takeWhile (· ≠ '=') = s.toList := by
  rw [String.toList_append, List.takeWhile_append_of_pos (by simp; rintro c hc rfl; exact h hc), String.toList_ofList,
    List.takeWhile_replicate]; simp

theorem BASE64URL_eq (X) : Rfc7515.BASE64URL X = ascii.write (BASE64URL X) := by
  obtain ⟨k, -, e⟩ := base64url_encode X
  rw [Rfc7515.BASE64URL, e, takeWhile_pad (pad_not_mem X), String.ofList_toList]

theorem decode_eq : Rfc7515.BASE64URL.decode = (ascii ≫ base64url).read := by
  ext s X
  obtain ⟨k, hk, e⟩ := base64url_encode X
  have iff {s} : Rfc4648.base64url.decode true s = some X ↔ s = Rfc4648.base64url.encode X :=
    decode_iff (table_bijective (by decide +kernel)) (by decide +kernel)
  rw [ascii_bijective.comp base64url_bijective s X]
  simp only [Rfc7515.BASE64URL.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, iff, e, guard_bind,
    Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨hs, p, hp, e⟩
    obtain ⟨j, rfl⟩ : ∃ j, p = .ofList (.replicate j '=') := by
      unfold Rfc7515.padding at hp; split at hp <;> cases hp
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
    rw [← String.toList_inj, ← takeWhile_pad hs j, e]; exact takeWhile_pad (pad_not_mem X) k
  · rintro rfl
    exact ⟨pad_not_mem X, _, by rw [← hk]; simp [ascii, comp], rfl⟩

/-- The decoder that ignores pad bits is the other choice in RFC 4648, 3.5. -/
theorem lenient_eq (s : String) : (do
    guard ('=' ∉ s.toList)
    Rfc4648.base64url.decode false (s ++ (← Rfc7515.padding s.length))) = (ascii ≫ base64url.lenient).read s := by
  let T (v : BitVec 6) : Char := .ofNat ((alphabet (code '-') (code '_')).write v).val
  have table (v : BitVec 6) : Rfc4648.base64url.alphabet[v.toFin] = T v ∧ T v ≠ '=' := by revert v; decide +kernel
  have map (l : List Char) (g) : l.mapM Rfc4648.base64url.alphabet.finIdxOf? = some g ↔
    l = g.map (Rfc4648.base64url.alphabet[·]) := (table_bijective (by decide +kernel)).each l g
  have flat (g : List (Fin (2 ^ 6))) :
    (g.flatMap fun g => (bitsMsb (BitVec.ofFin g : BitVec 6)).toList) = bits (g.map .ofFin) := by simp [bits, List.flatMap_map]
  ext X
  simp only [base64url.lenient, comp, then_eq_some, guard_eq_some, exists_const, ascii_bijective _, alphabet_url.each _,
    groups_read, ← exists_and_left]
  change (∃ p, _ ∧ _ ∧ (six _).decode false _ = _) ↔ _
  simp only [Encoding.decode, then_eq_some, guard_eq_some, exists_const, Option.pure_def, Option.some.injEq, flat,
    Rfc5116.bytesOfBitsMsb_eq_iff, toList_first, Bool.false_eq_true, false_imp_iff, true_and, length_bits, List.length_map]
  constructor
  · rintro ⟨p, hs, hp, g, e, ⟨l, -⟩, hX⟩
    obtain ⟨j, rfl⟩ : ∃ j, p = .ofList (.replicate j '=') := by
      unfold Rfc7515.padding at hp; split at hp <;> cases hp
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
    rw [takeWhile_pad hs] at e l
    replace e := (map ..).1 e
    refine ⟨_, g.map .ofFin, ?_, rfl, ?_, by simpa using hX.symm⟩
    · rw [← String.toList_inj, e]; simp only [ascii, each, String.toList_ofList, List.map_map]
      exact List.map_congr_left fun i _ => (table (.ofFin i)).1
    · have : g.length = ceilDiv (8 * (6 * g.length / 8)) 6 := ((congrArg List.length e).trans (List.length_map _)).symm.trans l
      simp only [List.length_map, ceilDiv] at this ⊢; omega
  · rintro ⟨_, G, rfl, rfl, l, hX⟩
    have chars : (ascii.write ((alphabet (code '-') (code '_')).each.write G)).toList = G.map T := by simp [ascii, each, T]
    have hs : '=' ∉ G.map T := by simpa using fun v _ => (table v).2
    refine ⟨.ofList (.replicate (ceilDiv G.length 4 * 4 - G.length) '='), chars ▸ hs, ?_, G.map (·.toFin), ?_⟩
    · rw [← String.length_toList, chars, List.length_map, Rfc7515.padding, ceilDiv]
      generalize G.length = m at *
      obtain ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ : m % 4 = 0 ∧ (m + (4 - 1)) / 4 * 4 - m = 0 ∨
        m % 4 = 2 ∧ (m + (4 - 1)) / 4 * 4 - m = 2 ∨ m % 4 = 3 ∧ (m + (4 - 1)) / 4 * 4 - m = 1 := by omega
      all_goals rw [h, k]; rfl
    · rw [takeWhile_pad (chars ▸ hs), String.toList_append, chars]
      refine ⟨(map ..).2 (.trans (List.map_congr_left fun v _ => (table v).1.symm) List.map_map.symm), ⟨?_, ?_⟩, ?_⟩
      · simp only [List.length_map, ceilDiv]
        obtain ⟨q, r, hr, e⟩ : ∃ q r, r < 4 ∧ G.length = 4 * q + r := ⟨_, _, Nat.mod_lt _ (by decide), (Nat.div_add_mod ..).symm⟩
        obtain rfl | rfl | rfl : r = 0 ∨ r = 2 ∨ r = 3 := by omega
        all_goals omega
      · simp [Encoding.padding]
      · simpa [Function.comp_def] using hX.symm

theorem decode_eq_some {s X} : Rfc7515.BASE64URL.decode s = some X ↔ s = Rfc7515.BASE64URL X := by
  rw [decode_eq, BASE64URL_eq]; exact ascii_bijective.comp base64url_bijective s X

/-- The implementation whose parser the model of JSON has. -/
class Given where
  I : Implementation

open Given

abbrev J := Rfc7515.Json

variable [Given]

instance : Json J where
  text := I.parse
  string := ⟨.string, Rfc7515.Json.string?⟩
  integer := ⟨.integer, fun | .integer n => n | _ => none⟩
  array := ⟨.array, fun | .array l => l | _ => none⟩
  members := ⟨.object, fun | .object m => m | _ => none⟩

theorem lawful : Json.Lawful J := by
  constructor <;> intro v a <;> cases v <;> simp [Json.string, Json.integer, Json.array, Json.members, Rfc7515.Json.string?]

omit [Given] in
theorem required_eq (name) (f : Format J α) (m) : (required name f).read m = Rfc7515.Object.required m name f.read := rfl

omit [Given] in
theorem optional_eq (name) (f : Format J α) (m) : (optional name f).read m = Rfc7515.Object.optional m name f.read := rfl

theorem record_eq : (record (V := J)).read = Rfc7515.Json.object? := by
  funext v; cases v <;> try rfl
  simp only [record, object, comp, Json.members, only, Rfc7515.Json.object?, Rfc7515.Object.names, Option.bind_eq_bind,
    Option.bind_some]
  split <;> simp [*]

theorem array_eq (f : Format J α) : (Json.array ≫ f.each).read = Rfc7515.Json.array? f.read := by
  funext v; cases v <;> rfl

theorem encoded_eq : (encoded (V := J)).read = Rfc7515.Json.octets? := by
  funext v; rw [Rfc7515.Json.octets?, decode_eq]; rfl

theorem encoded_write (X) : encoded.write X = Rfc7515.Json.string (Rfc7515.BASE64URL X) := by rw [BASE64URL_eq]; rfl

omit [Given] in
theorem encodedHeader_eq (P) : Rfc7515.encodedHeader P = ascii.write (encodedHeader P) := by
  cases P; exacts [rfl, BASE64URL_eq _]

omit [Given] in
theorem period_eq : "." = ascii.write [period] := by decide +kernel

omit [Given] in
theorem signingInput_eq : Rfc7515.JWS_Signing_Input = signingInput := by
  funext P X
  rw [Rfc7515.JWS_Signing_Input, encodedHeader_eq, BASE64URL_eq, period_eq, ← ascii_append, ← ascii_append, ASCII_eq]; rfl

omit [Given] in
theorem StringOrURI_eq : Rfc7515.StringOrURI = StringOrURI := rfl

/-! ## 4.1 -/

omit [Given] in
theorem registered_eq : Rfc7515.registered = registered := rfl

/-! ## 4.1.1 -/

theorem algorithm_eq (h : Object J) (name) :
    (algorithm h name).toOption = Rfc7515.Object.required h.val name Rfc7515.Json.ascii? >>= ascii.read := by
  have (s : String) (h : ¬∀ c ∈ s.toList, c.toNat < 128) : ascii.read s = none :=
    Option.eq_none_iff_forall_ne_some.2 fun a e => h fun c hc => by
      rw [(ascii_bijective ..).1 e] at hc
      simp only [ascii, String.toList_ofList, List.mem_map] at hc
      obtain ⟨a, -, rfl⟩ := hc; revert a; decide +kernel
  simp only [algorithm, required, comp, Rfc7515.Object.required, toOption_require, Json.string, bind_assoc]
  refine congrArg _ (funext fun v => ?_)
  cases v <;> try rfl
  simp only [Rfc7515.Json.ascii?, Rfc7515.Json.string?, Option.filter]
  split; exacts [rfl, this _ (mt decide_eq_true ‹_›)]

/-! ## 4.1.6 -/

theorem x5c_write (c) : x5c.write c = Rfc7515.x5c c.val c.2 := by
  simp [x5c, Rfc7515.x5c, comp, each, only, base64_write, Json.array, Json.string]

theorem x5c_read (v : J) : (·.val) <$> x5c.read v = Rfc7515.x5c.chain v := by
  have : x5c.read v = (v.array? fun v => v.string? >>= Rfc4648.base64.decode true) >>= (only _).read := by
    rw [base64_read]; cases v <;> rfl
  rw [this, Rfc7515.x5c.chain]; cases Rfc7515.Json.array? .. <;> simp [only, Option.filter]; split <;> simp [*]

/-! ## 4.1.7 -/

omit [Given] in
theorem x5t_eq (c h) : Rfc7515.x5t c h = .string (ascii.write (x5t c h)) ∧
    Rfc7515.x5t_S256 c h = .string (ascii.write (x5t_S256 c h)) :=
  ⟨congrArg _ (BASE64URL_eq _), congrArg _ (BASE64URL_eq _)⟩

/-! ## 4.1.9 -/

omit [Given] in
theorem mediaType_eq : mediaType = ⟨Rfc7515.shorten, fun s => Rfc7515.mediaType s⟩ := by
  simp only [mediaType, Rfc7515.mediaType, ite_not]; rfl

/-! ## 4.1.11 -/

omit [Given] in
theorem mem_names {m : Members J} {n} : n ∈ Rfc7515.Object.names m ↔ (m.lookup n).isSome := by
  rw [List.lookup_isSome_iff, Rfc7515.Object.names, List.mem_map]
  exact exists_congr fun _ => and_congr_right fun _ => by rw [beq_iff_eq, eq_comm]

omit [Given] in
theorem Proper_iff (d) (U : List (Object J)) (h l) :
    Proper d U h l ↔ Rfc7515.crit.allowed d h.val (U.flatMap (·.val)) l := by
  have : "crit" ∈ Rfc7515.Object.names (U.flatMap (·.val)) ↔ ∃ u ∈ U, "crit" ∈ Rfc7515.Object.names u.val := by
    simp only [Rfc7515.Object.names, List.map_flatMap, List.mem_flatMap]
  simp only [Proper, Rfc7515.crit.allowed, decide_eq_true_eq, this]
  simp only [mem_names, not_exists, not_and, Bool.not_eq_true, Option.isSome_eq_false_iff]
  tauto

/-- What the implementation supports. -/
def support : Support J := ⟨fun h n => I.understands n h.val, I.strict⟩

theorem crit_eq (m) : (optional "crit" crit).read m = Rfc7515.crit m := by rw [optional_eq, crit, array_eq]; rfl

theorem check_support (d U) (h : Object J) :
    (support.check d U h).toOption = Rfc7515.crit.process I d h.val (U.flatMap (·.val)) := by
  simp only [Support.check, Rfc7515.crit.process, toOption_bind, toOption_require, toOption_ensure, crit_eq, Proper_iff]
  cases Rfc7515.crit h.val with
  | none => rfl
  | some l => cases l <;> simp [support, ← Bool.not_eq_true, ← imp_iff_not_or]

theorem check_producer (d U) (h : Object J) :
    (Support.producer.check d U h).toOption = Rfc7515.crit.produce d h.val (U.flatMap (·.val)) := by
  simp only [Support.check, Rfc7515.crit.produce, toOption_bind, toOption_require, toOption_ensure, crit_eq, Proper_iff]
  cases Rfc7515.crit h.val with
  | none => rfl
  | some l => cases l <;> simp [Support.producer]

/-! ## 4 -/

theorem joseHeader_iff {P} {U : List (Object J)} {h} : joseHeader P U = .ok h ↔ ∃ m, I.members P = some m ∧
    Rfc7515.JOSE_Header m (U.flatMap (·.val)) = some h.val := by
  have left {m : Members J} (e : h.val = m ++ U.flatMap (·.val)) : (Rfc7515.Object.names m).Nodup := by
    have := h.2; rw [e, Unique, List.map_append] at this; exact this.of_append_left
  have union {m : Members J} : Rfc7515.JOSE_Header m (U.flatMap (·.val)) = some h.val ↔ h.val = m ++ U.flatMap (·.val) := by
    simp only [Rfc7515.JOSE_Header, Rfc7515.Json.object?, Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun e => e.2.symm, fun e => ⟨e ▸ h.2, e.symm⟩⟩
  simp only [joseHeader_eq_ok, union]
  refine exists_congr fun m => ?_
  cases P with
  | none => simp [parse, Implementation.members, eq_ok]
  | some t =>
    simp only [parse, eq_ok, Implementation.members, Json.text]
    rcases I.parse t with _ | v
    · simp
    · cases v <;> simp [Json.members, Rfc7515.Json.nonEmptyObject?, Rfc7515.Json.object?, Option.filter_eq_some_iff]
      exact fun e => ⟨by rintro ⟨n, rfl⟩; exact ⟨⟨left e, rfl⟩, n⟩, by rintro ⟨⟨-, rfl⟩, n⟩; exact ⟨n, rfl⟩⟩

/-- A function of the JOSE Header, computed in the order of the first text. -/
theorem joseHeader_bind {P} {U : List (Object J)} {f : Object J → Option α} {g : Members J → Option α}
    (e : ∀ h, f h = g h.val) : (joseHeader P U).toOption >>= f = (do
      let m ← I.members P
      g (← Rfc7515.JOSE_Header m (U.flatMap (·.val)))) := by
  ext a
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ← eq_ok, joseHeader_iff, e]
  refine ⟨fun ⟨h, ⟨m, a, c⟩, d⟩ => ⟨m, a, _, c, d⟩, fun ⟨m, a, h, c, d⟩ => ⟨⟨h, ?_⟩, ⟨m, a, c⟩, d⟩⟩
  simp only [Rfc7515.JOSE_Header, Rfc7515.Json.object?, Option.ite_none_right_eq_some, Option.some.injEq] at c
  exact c.2 ▸ c.1

/-! ## 7.1 -/

omit [Given] in
theorem parts_iff {s} {l : List Bytes} : Rfc7515.parts s = l.map (ascii ≫ base64url).write ↔
    l ≠ [] ∧ s = ascii.write ([period].intercalate (l.map BASE64URL)) := by
  have map (L : List Ascii) : (ascii.write ([period].intercalate L)).toList =
      ['.'].intercalate (L.map fun a => (ascii.write a).toList) := by
    simp only [ascii, String.toList_ofList, List.intercalate]
    induction L with
    | nil => rfl
    | cons a L ih => cases L <;> simp_all; rfl
  constructor
  · intro e
    refine ⟨by rintro rfl; simp [Rfc7515.parts, List.splitOn_ne_nil] at e, ?_⟩
    rw [← String.toList_inj, map, ← List.intercalate_splitOn (xs := s.toList) '.']
    have := congrArg (List.map String.toList) e
    simp only [Rfc7515.parts, List.map_map, Function.comp_def, String.toList_ofList, List.map_id'] at this
    rw [this, List.map_map]; rfl
  · rintro ⟨hl, rfl⟩
    rw [Rfc7515.parts, map, List.splitOn_intercalate _ _ (by simpa)]
    · simp [comp, Function.comp_def]
    · simp only [List.map_map, ascii, Function.comp, String.toList_ofList, List.mem_map]
      rintro _ ⟨X, -, rfl⟩
      simp only [List.mem_map, not_exists, not_and]
      exact fun c hc e => (not_mem_BASE64URL X).1
        ((bijective_iff.1 character_bijective).1.injective (a₂ := period) e ▸ hc)

omit [Given] in
theorem segments_eq (n s) [NeZero n] :
    (segments n).read s = (Rfc7515.parts s).mapM Rfc7515.BASE64URL.decode >>= (length n).read := by
  ext v
  have (l : List Bytes) : (Rfc7515.parts s).mapM (ascii ≫ base64url).read = some l ↔ _ :=
    ((ascii_bijective.comp base64url_bijective).each _ l).trans parts_iff
  simp only [segments_bijective n s v, decode_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, length_bijective _ _, this,
    exists_eq_right]
  exact (and_iff_right (by have := NeZero.ne n; simp [length, ← List.length_eq_zero_iff, this])).symm

/-- The serialized values of the first text. -/
def signature (s : Signed J) : Rfc7515.Signature :=
  ⟨s.protectedHeader.map fun P => Rfc7515.encodedHeader (some P), s.unprotectedHeader.val, Rfc7515.BASE64URL s.signature⟩

def jws (j : JWS J) : Rfc7515.JWS := ⟨Rfc7515.BASE64URL j.payload, j.signatures.map signature⟩

omit [Given] in
theorem compact_write_eq (c : Compact) : (jws ⟨c.payload, [c.signed]⟩).compact = some (compact.write c) := by
  simp only [compact_write, ascii_append, ← BASE64URL_eq, ← period_eq]; rfl

omit [Given] in
theorem ofCompact_write (c : Compact) : Rfc7515.JWS.ofCompact (compact.write c) = some (jws ⟨c.payload, [c.signed]⟩) := by
  rw [Rfc7515.JWS.ofCompact, 
    (parts_iff (s := compact.write c) (l := [UTF8 c.protectedHeader, c.payload, c.signature])).2 ⟨by simp, rfl⟩]
  simp only [jws, signature, Compact.signed, Rfc7515.encodedHeader, BASE64URL_eq, List.map, Option.map]; rfl

/-! ## 7.2.1 -/

theorem unprotected_write (name) (U : Object J) :
    (unprotected name).write U = Rfc7515.member name (Rfc7515.nonEmptyObject U.val) := by
  simp only [unprotected, unlessEmpty, comp, Function.comp, Rfc7515.nonEmptyObject]; split <;> rfl

theorem protected_write (P) :
    «protected».write P = Rfc7515.member "protected" ((P.map fun P => Rfc7515.encodedHeader (some P)).map .string) := by
  cases P; exacts [rfl, congrArg (fun v => [("protected", v)]) (encoded_write _)]

theorem members_write (s) : Signed.members.write s = (signature s).members := by
  simp only [Signed.members, Headers.members, unprotected_write, protected_write, required, encoded_write]; rfl

theorem general_eq (j : JWS J) : general j = .object (jws j).general := by
  simp [general, record, required, encoded_write, comp, each, members_write, jws, Rfc7515.JWS.general, Json.members,
    Json.array, Function.comp_def]

theorem unprotected_read (name) (m : Members J) :
    (·.val) <$> (unprotected name).read m = Rfc7515.Object.withDefault m name Rfc7515.Json.nonEmptyObject? [] := by
  simp only [unprotected, unlessEmpty, comp, optional, Rfc7515.Object.withDefault]
  rcases m.lookup name with _ | v
  · rfl
  · simp only [Option.elim, Rfc7515.Json.nonEmptyObject?, ← record_eq, record]
    rcases e' : object.read v with _ | ⟨_ | _, h⟩ <;> simp [e', Option.filter]

/-- The text of a JSON serialization. The empty object fails later in this text. -/
theorem members_eq (r) : I.members (some r) = (Json.text r >>= record.read).filter (¬·.isEmpty) := by
  rw [record_eq]; simp only [Implementation.members, Json.text]; cases I.parse r <;> rfl

theorem protected_read (m : Members J) : «protected».read m = (do
    (← (← Rfc7515.Object.optional m "protected" Rfc7515.Json.string?).mapM Rfc7515.BASE64URL.decode).mapM
      Rfc7515.UTF8.decode) := by
  simp only [«protected», optional, Rfc7515.Object.optional, comp, encoded_eq, Rfc7515.Json.octets?, utf8_eq]
  cases m.lookup "protected" <;> simp [Option.bind_assoc, Option.map_eq_bind]

/-! ## 7.2.2 -/

theorem flattened_eq (p s) : (jws ⟨p, [s]⟩).flattened.map .object = some (flattened p s) := by
  simp [flattened, record, required, encoded_write, members_write, jws, Rfc7515.JWS.flattened, Json.members]

theorem elements_eq (name) (m : Members J) (f : Members J → Option α) : elements name m >>= List.mapM f =
    if name ∈ Rfc7515.Object.names m then Rfc7515.Object.required m name (Rfc7515.Json.array? (·.object? >>= f))
    else (fun a => [a]) <$> f m := by
  have (l : List J) : (l.mapM Rfc7515.Json.object?).bind (List.mapM f) = l.mapM fun v => v.object?.bind f := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      simp only [List.mapM_cons, ← ih]
      cases v.object? <;> cases l.mapM Rfc7515.Json.object? <;> simp
  simp only [elements, optional, array_eq, record_eq, mem_names, Rfc7515.Object.required]
  rcases m.lookup name with _ | v
  · simp [Option.map_eq_bind]
  · cases v <;> simp [Rfc7515.Json.array?, ← this, Option.map_eq_bind, Option.bind_assoc]

end Standards.Rfc7515Second.Agree
