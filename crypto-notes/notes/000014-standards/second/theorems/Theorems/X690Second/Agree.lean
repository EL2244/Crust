import Theorems.X690
import Theorems.X690Second.Basic

/-! The two texts of X.690 agree. A value of the first text carries its tags, and `image` is its encoding in the terms
of the second. The first text has fewer tags, and `Known` names the encodings that it has. -/
namespace Standards.X690Second.Agree
open Mathematics
open X690 (Value Syntax Lawful OID value)

theorem greater (x y : Bytes) : X690.greater x y ↔ Greater x y := by rw [X690.greater_iff_lt, greater_iff]

theorem ordered (x y : Bytes) : X690.ordered x y ↔ Ascending x y := by
  rw [X690.ordered, Ascending, ← greater]; simp

theorem number_8 (x : Bytes) : number 8 x = natOfBytesBE x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x o ih => rw [number_concat, X690.natOfBytesBE_concat, ih, bits_81]; rfl

theorem unsigned (n : ℕ) : X690.unsigned n = base256 (places 8 n) n := by
  have l : (X690.unsigned n).length = places 8 n :=
    le_antisymm ((X690.length_unsigned_le ..).2 ⟨places_pos .., lt_places (w := 8) (by decide) n⟩)
      (have := (X690.length_unsigned_le n _).1 le_rfl; (places_le_iff (w := 8) (by decide) this.1).2 this.2)
  rw [← l]; nth_rw 3 [← X690.natOfBytesBE_unsigned n]; rw [← number_8, base256_number]

theorem lengthOctets (n : ℕ) : X690.lengthOctets n = length n := by
  simp [X690.lengthOctets, length, unsigned, BitVec.ofNat_add]

theorem msb (o : Byte) : o.msb = true ↔ bits 8 8 o = 1 := by
  have := o.isLt; simp [BitVec.msb_eq_decide, bits_88]; omega

theorem not_msb (o : Byte) : o.msb = false ↔ bits 8 8 o = 0 := by
  have := o.isLt; simp [BitVec.msb_eq_decide, bits_88]

theorem signed (c : Bytes) : X690.signed c = X690Second.signed c := by
  induction c using List.reverseRecOn with
  | nil => rfl
  | append_singleton c b ih =>
    cases c with
    | nil =>
      have := b.isLt
      rw [List.nil_append, X690.signed_single]; simp [X690Second.signed, number, bits_71, bits_88, BitVec.toInt]; omega
    | cons a c =>
      rw [X690.signed_concat (by simp), ih]; simp [X690Second.signed, number_concat, bits_81]; ring

theorem twosComplement (z : ℤ) : X690.twosComplement z = integerContents z := by
  obtain ⟨h, nine, e⟩ := X690.twosComplement_eq_iff.1 (rfl : X690.twosComplement z = _)
  exact integer_iff.1 ⟨h, signed _ ▸ e, by simpa only [X690.FirstNineBitsDiffer, msb, not_msb] using nine⟩

theorem bitStringContents (v : Bits) : X690.bitStringContents v = bitContents v := by
  obtain ⟨u, s, e, h, b⟩ := X690.bitStringContents_spec v
  exact bit_iff.1 ⟨u, s, _, e, b, by simp, by simpa, by simp⟩

theorem subidentifier (n : ℕ) : X690.subidentifier n = base128 n := by
  obtain ⟨x, b, e, h, hb, g, head⟩ := X690.subidentifier_eq_iff.1 (rfl : X690.subidentifier n = _)
  have groups (s : Bytes) : X690.groups s = number 7 s := by
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton s o ih =>
      rw [number_concat, ← ih, bits_71]
      simp [X690.groups, natOfBitsMsb, natOfBitsLsb_append, bitsMsb, natOfBitsLsb_bitsLsb, add_comm]
  exact subidentifier_iff.1 ⟨⟨x, b, e, by simpa only [msb] using h, (not_msb b).1 hb⟩, groups _ ▸ g, head⟩

/-- An identifier as the list of its components, and back. -/
def arcs (o : Oid) : OID := o.X :: o.Y :: o.rest

def oid? : OID → Option Oid
  | X :: Y :: rest => if h : _ then some ⟨X, Y, rest, h⟩ else none
  | _ => none

@[simp] theorem oid?_arcs (o : Oid) : oid? (arcs o) = some o := dif_yes o.allocated ..

theorem oid?_eq_some {l o} : oid? l = some o ↔ l = arcs o :=
  ⟨by fun_cases oid? l <;> rintro ⟨⟩; rfl, fun h => h ▸ oid?_arcs o⟩

theorem oidContents (l : OID) : X690.oidContents l = (oid? l).map (·.subidentifiers.flatMap base128) := by
  match l with
  | [] | [_] => rfl
  | X :: Y :: rest =>
    simp only [X690.oidContents, oid?, subidentifier, ← Nat.lt_succ_iff (m := X) (n := 1)]
    split <;> simp [Oid.subidentifiers, *]

theorem removeTrailingZeros (b : Bits) : X690.removeTrailingZeros b = trimmed (natOfBitsLsb b) := by
  obtain ⟨k, e, last⟩ := X690.removeTrailingZeros_spec b
  refine trimmed_iff.1 ⟨fun i => ?_, last⟩
  generalize X690.removeTrailingZeros b = y at *
  rw [testBit_natOfBitsLsb, e]; grind [bit_one]

/-! ## Values -/

def tag : Value → Tag
  | .boolean _ => universal 1 | .integer _ => universal 2 | .bitString _ => universal 3 | .octetString _ => universal 4
  | .null => universal 5 | .oid _ => universal 6 | .sequence _ => universal 16 | .set _ => universal 17
  | .string x _ => universal x.val | .primitive n _ | .constructed n _ => context n

def form : Value → Form
  | .sequence _ | .set _ | .constructed .. => .constructed
  | _ => .primitive

def image (v : Value) : Option Encoding := v.contents.map (⟨tag v, form v, ·⟩)

theorem identifier (v : Value) : [v.identifier] = X690Second.identifier (tag v) (form v) := by
  cases v <;> simp only [Value.identifier, tag, form]
  case string x _ => obtain ⟨x, -⟩ := x; decide +revert +kernel
  all_goals decide +revert +kernel

theorem encode (v : Value) : v.encode = (image v).bind (·.octets) := by
  cases h : v.contents <;>
    simp [Value.encode, image, h, X690.encoding, Encoding.octets, ← identifier, lengthOctets, Option.map_eq_bind]

theorem encodeAll (l : List Value) : X690.encodeAll l = (l.mapM image).bind series := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [X690.encodeAll_cons, ih, encode]
    cases h : image v <;> cases h' : l.mapM image <;> simp [h, h', series]
    rename_i e es; cases e.octets <;> cases es.mapM Encoding.octets <;> rfl

@[simp] theorem image_boolean (b) : image (.boolean b) = Ty.boolean.write b := rfl
@[simp] theorem image_integer (z) : image (.integer z) = Ty.integer.write z := by
  simp [image, Value.contents, twosComplement, Ty.write, tag, form]
@[simp] theorem image_bitString (b) : image (.bitString b) = Ty.bitString.write b := by
  simp [image, Value.contents, bitStringContents, Ty.write, tag, form]
@[simp] theorem image_octetString (x) : image (.octetString x) = Ty.octetString.write x := rfl
@[simp] theorem image_null : image .null = Ty.null.write () := rfl
@[simp] theorem image_oid (l) : image (.oid l) = (oid? l).bind Ty.objectIdentifier.write := by
  cases h : oid? l <;> simp [image, Value.contents, oidContents, h, Ty.write, tag, form]
@[simp] theorem image_string (x s) : image (.string x s) = (Ty.characterString x.val).write s := rfl
@[simp] theorem image_sequence (l) :
    image (.sequence l) = ((l.mapM image).bind series).map (⟨universal 16, .constructed, ·⟩) := by
  rw [← encodeAll]; rfl
@[simp] theorem image_set (l) :
    image (.set l) = ((l.mapM image).bind series).map (⟨universal 17, .constructed, ·⟩) := by
  rw [← encodeAll]; rfl
theorem image_constructed (n l) :
    image (.constructed n l) = ((l.mapM image).bind series).map (⟨context n, .constructed, ·⟩) := by
  rw [← encodeAll]; rfl

@[simp] theorem image_tagged (n v) :
    image (.tagged n v) = ((image v).bind (·.octets)).map (⟨context n, .constructed, ·⟩) := by
  rw [← encode, ← Value.contents_tagged n]; rfl

@[simp] theorem image_implicit (n v) : image (v.implicit n) = (image v).map ({· with tag := context n}) := by
  rw [image, image, Value.contents_implicit]
  cases h : v.contents <;> cases v <;> simp_all [Value.implicit, tag, form]

/-! ## Open types -/

/-- The tags of the first text, at every depth. -/
inductive Known : Encoding → Prop
  | mk {e : Encoding} : e.tag.number ≤ 30 →
      (e.tag.class = .contextSpecific ∨ e.tag.class = .universal ∧ e.tag.number ∉ [7, 8, 9, 10, 11, 13, 14, 15, 29]) →
      (∀ es, e.form = .constructed → series es = some e.contents → ∀ e' ∈ es, Known e') → Known e

theorem series_inj {es es' x} (h : series es = some x) (h' : series es' = some x) : es = es' :=
  Option.some.inj ((split_iff.2 h).symm.trans (split_iff.2 h'))

theorem nested_image (v : Value) : ∀ {e}, image v = some e → Nested .distinguished e ∧ Known e := by
  have prim {t c} (h : typed ⟨t, .primitive, c⟩) (a b) :
      Nested .distinguished ⟨t, .primitive, c⟩ ∧ Known ⟨t, .primitive, c⟩ := ⟨.primitive (typed_iff.2 h), .mk a b nofun⟩
  have cons {t} {l : List Value} {e} (ih : ∀ v ∈ l, ∀ {e}, image v = some e → Nested .distinguished e ∧ Known e)
      (h : ((l.mapM image).bind series).map (Encoding.mk t .constructed) = some e)
      (ht : ∀ c, typed ⟨t, .constructed, c⟩) (a : t.number ≤ 30)
      (b : t.class = .contextSpecific ∨ t.class = .universal ∧ t.number ∉ [7, 8, 9, 10, 11, 13, 14, 15, 29]) :
        Nested .distinguished e ∧ Known e := by
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c, ⟨es, h, s⟩, rfl⟩ := h
    have all (e) (he : e ∈ es) : Nested .distinguished e ∧ Known e := (mem_mapM h he).elim fun v hv => ih v hv.1 hv.2
    exact ⟨.constructed es (typed_iff.2 (ht c)) (series_iff.2 s) fun e he => (all e he).1,
      .mk a b fun _ _ s' e he => (all e (series_inj s s' ▸ he)).2⟩
  induction v using Value.rec
    (motive_2 := fun l => ∀ v ∈ l, ∀ {e}, image v = some e → Nested .distinguished e ∧ Known e)
  case nil => simp_all
  case cons v l ih ih' w hw _ e => exact (List.mem_cons.1 hw).elim (fun h => ih (h ▸ e)) (ih' w · e)
  case sequence l ih => exact fun h => cons ih (image_sequence l ▸ h) (by simp [typed]) (by decide) (by decide)
  case set l ih => exact fun h => cons ih (image_set l ▸ h) (by simp [typed]) (by decide) (by decide)
  case constructed n l ih =>
    exact fun h => cons ih (image_constructed n l ▸ h) (by simp [typed]) (Nat.le_of_lt_succ n.isLt) (.inl rfl)
  case boolean b => rintro _ ⟨⟩; exact prim (by cases b <;> decide) (by simp [tag]) (by simp [tag])
  case integer z =>
    rw [image_integer]; rintro _ ⟨⟩; exact prim (by simp [typed, signed_integerContents]) (by simp) (by simp)
  case bitString b =>
    rw [image_bitString]; rintro _ ⟨⟩; exact prim (by simp [typed, usedBits_eq (bit_iff.2 rfl)]) (by simp) (by simp)
  case octetString => rintro _ ⟨⟩; exact prim (by simp [typed, tag]) (by simp [tag]) (by simp [tag])
  case null => rintro _ ⟨⟩; exact prim (by decide) (by decide) (by decide)
  case oid l =>
    rw [image_oid]; cases oid? l <;> rintro _ ⟨⟩
    refine prim ?_ (by simp) (by simp)
    simp only [typed, subidentifiers_flatMap]; simp [Oid.subidentifiers, base128, places]
  case string x _ =>
    have := x.2
    rintro _ ⟨⟩; exact prim (by simp [typed, tag]; omega) (by simp [tag]; omega) (by simp [tag]; omega)
  case primitive n _ => rintro _ ⟨⟩; exact prim (by simp [typed, tag]) (Nat.le_of_lt_succ n.isLt) (.inl rfl)

theorem exists_image {e} (h : Nested .distinguished e) (k : Known e) : ∃ v, image v = some e := by
  induction h with
  | @primitive t c h =>
    obtain ⟨c', n⟩ := t
    obtain ⟨le, rfl | ⟨rfl, no⟩, -⟩ := k
    · exact ⟨.primitive ⟨n, Nat.lt_succ_of_le le⟩ c, rfl⟩
    obtain ⟨h0, h1, h2, h3, h5, h6, h16, -⟩ := h n rfl
    by_cases s : n = 12 ∨ 18 ≤ n ∧ n ≤ 28 ∨ n = 30
    · exact ⟨.string ⟨⟨n, Nat.lt_succ_of_le le⟩, by simpa [Fin.ext_iff, Fin.le_def] using s⟩ c, rfl⟩
    obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by
      simp at no le h16; omega
    · obtain ⟨-, b, h⟩ := h1 rfl; exact ⟨.boolean b, by rw [show c = _ from boolean_iff.1 h]; rfl⟩
    · obtain ⟨-, z, h⟩ := h2 (.inl rfl); exact ⟨.integer z, by rw [show c = _ from integer_iff.1 h, image_integer]; rfl⟩
    · obtain ⟨v, h⟩ := h3 rfl; exact ⟨.bitString v, image_bitString v ▸ (encodes_iff .bitString trivial).1 h⟩
    · exact ⟨.octetString c, rfl⟩
    · exact ⟨.null, by rw [show c = _ from (h5 rfl).2]; rfl⟩
    · obtain ⟨-, o, h⟩ := h6 rfl; exact ⟨.oid (arcs o), by rw [show c = _ from oid_iff.1 h]; simp [Ty.write]⟩
  | @constructed t c es h s _ ih =>
    obtain ⟨c', n⟩ := t
    obtain ⟨le, known, inner⟩ := k
    have s := series_iff.1 s
    obtain ⟨l, hl⟩ := exists_mapM fun e he => ih e he (inner es rfl s e he)
    obtain rfl | ⟨rfl, no⟩ := known
    · exact ⟨.constructed ⟨n, Nat.lt_succ_of_le le⟩ l, by simp [image_constructed, hl, s]⟩
    obtain rfl | rfl : n = 16 ∨ n = 17 := by have := typed_iff.1 h; simp [typed] at this no le; omega
    · exact ⟨.sequence l, by simp [hl, s]⟩
    · exact ⟨.set l, by simp [hl, s]⟩

/-! ## Types -/

variable {α β : Type}

@[simp] theorem write_sequence (C : Components α) (v) :
    (Ty.sequence C).write v = ((C.write v).bind series).map (⟨universal 16, .constructed, ·⟩) := rfl
@[simp] theorem write_implicit (t) (T : Ty α) (v) : (Ty.implicit t T).write v = (T.write v).map ({· with tag := t}) :=
  rfl
@[simp] theorem write_via (T : Ty α) (f : β → α) (g h v) : (Ty.via T f g h).write v = T.write (f v) := rfl

/-- The values `val a` of the first text are the values `φ a` of the type `T`. -/
def Agrees (val : α → Option Value) (T : Ty β) (φ : α → Option β) : Prop :=
  ∀ a, (val a).bind image = (φ a).bind T.write

/-- The same for a type with a `Syntax`. -/
abbrev Same [Syntax α] (T : Ty β) (φ : α → Option β) : Prop := ∀ a, image (value a) = (φ a).bind T.write

theorem Agrees.encode {val T} {φ : α → Option β} (h : Agrees val T φ) (a : α) :
    (val a).bind Value.encode = (φ a).bind T.encode := by
  have := congrArg (·.bind (·.octets)) (h a)
  simp only [Option.bind_assoc] at this
  exact (congrArg _ (funext Agree.encode)).trans this

theorem Agrees.decode {val T} {φ : α → Option β} (h : Agrees val T φ) (d : Valid T) {read : Bytes → Option α}
    (lawful : ∀ x a, read x = some a ↔ (val a).bind Value.encode = some x) (x : Bytes) (a : α) :
    read x = some a ↔ ∃ b, φ a = some b ∧ T.decode x = some b := by
  simp [lawful, h.encode, Option.bind_eq_some_iff, decode_eq_some d]

theorem Same.encode [Syntax α] {T} {φ : α → Option β} (h : Same T φ) (a : α) : X690.encode a = (φ a).bind T.encode :=
  Agrees.encode (val := (some <| value ·)) h a

theorem Same.decode [Syntax α] [Lawful α] {T} {φ : α → Option β} (h : Same T φ) (d : Valid T) (x : Bytes) (a : α) :
    X690.decode x = some a ↔ ∃ b, φ a = some b ∧ T.decode x = some b :=
  Agrees.decode (val := (some <| value ·)) h d (fun _ _ => X690.decode_eq_some) x a

@[simp] theorem image_any (v : Value) : (image v).bind Ty.any.write = image v := by
  cases h : image v
  · rfl
  · exact (encodes_iff .any trivial).1 ⟨rfl, (nested_image v h).1⟩

theorem openType : Same (α := Value) .any image := fun v => (image_any v).symm

/-- The first text reads the strings that the second reads and that have known tags. -/
theorem decode (x : Bytes) : (Value.decode x).isSome ↔ ∃ e, Ty.any.decode x = some e ∧ Known e := by
  simp only [Option.isSome_iff_exists, show Value.decode x = X690.decode x by simp [X690.decode, X690.ofValue, value,
    Syntax.guess],
    openType.decode trivial]
  constructor
  · rintro ⟨v, e, h, d⟩; exact ⟨e, d, (nested_image v h).2⟩
  · rintro ⟨e, d, k⟩
    obtain ⟨_, ⟨rfl, n⟩, -⟩ := (decode_iff (T := .any) trivial).1 d
    exact (exists_image n k).imp fun v h => ⟨_, h, d⟩

/-- The value 0 of an enumerated type is an encoding that the first text does not have. -/
theorem enumerated : Value.decode [0x0a, 1, 0] = none ∧ (Ty.any.decode [0x0a, 1, 0]).isSome := by
  have : Ty.any.decode [0x0a, 1, 0] = some ⟨universal 10, .primitive, [0]⟩ := 
    (decode_eq_some (T := .any) trivial).2 (by decide)
  refine ⟨Option.not_isSome_iff_eq_none.1 fun h => ?_, this ▸ rfl⟩
  obtain ⟨e, h, k⟩ := (decode _).1 h
  cases this.symm.trans h; cases k; simp_all

theorem sized (n : ℕ) : Same (Ty.octetString.sized n) some := fun _ => rfl

theorem namedBits (n : ℕ) : Same (α := X690.NamedBits n) .namedBits fun b => some (natOfBitsLsb b.bits) := fun b => by
  simp [value, removeTrailingZeros, Ty.write]

/-- The members of a set, without their order. -/
def bag [Syntax α] (φ : α → Option β) (s : X690.SetOf α) : Option (Bag β) := (s.components.mapM φ).map (Quotient.mk _)

theorem setOf [Syntax α] {T} {φ : α → Option β} (h : Same T φ) : Same (.setOf T) (bag φ) := fun ⟨l, ascending⟩ => by
  have e : l.mapM X690.encode = (l.mapM φ).bind (·.mapM T.encode) := by rw [← mapM_bind, ← funext h.encode]
  have e' : ((l.map value).mapM image).bind (·.mapM Encoding.octets) = l.mapM X690.encode := by
    rw [← mapM_bind, List.mapM_map]; congr; ext1 a; exact (encode _).symm
  have filter {xs} (h : l.mapM X690.encode = some xs) : l.filterMap X690.encode = xs := by
    clear ascending e e'; induction l generalizing xs <;> simp_all [Option.bind_eq_some_iff]; grind
  have : image (value (⟨l, ascending⟩ : X690.SetOf α)) =
      (l.mapM X690.encode).map (⟨universal 17, .constructed, ·.flatten⟩) := by
    simp only [value, image_set, series, ← e', Option.map_bind, Function.comp_def, Option.map_map]
  rw [this]
  ext1 x
  simp only [bag, Option.bind_map, Function.comp_def, Ty.write, Option.map_eq_some_iff, Option.bind_eq_some_iff,
    sorted_mk]
  have sorted {xs} (h : l.mapM X690.encode = some xs) : xs.Pairwise (· ≤ ·) := by
    obtain ⟨es, -, h'⟩ := Option.bind_eq_some_iff.1 (e'.trans h)
    exact (pairwise_ascending h').1 (filter h ▸ ascending.imp (ordered _ _).1)
  constructor
  · rintro ⟨xs, h, rfl⟩
    obtain ⟨m, hm, h'⟩ := Option.bind_eq_some_iff.1 (e ▸ h)
    exact ⟨m, hm, xs, ⟨xs, h', .refl _, sorted h⟩, rfl⟩
  · rintro ⟨m, hm, xs, ⟨ys, h, p, s⟩, rfl⟩
    have h : l.mapM X690.encode = some ys := by rw [e, hm]; exact h
    exact ⟨xs, h.trans (congrArg _ (List.Perm.eq_of_pairwise (fun _ _ _ _ => List.le_antisymm) (sorted h) s p.symm)),
      rfl⟩

theorem member {T : Ty β} {l x b} (h : (Ty.setOf T).write (Quotient.mk _ l) = some x) (hb : b ∈ l) :
    ∃ e, T.write b = some e := by
  simp only [Ty.write, Option.map_eq_some_iff, sorted_mk] at h
  obtain ⟨_, ⟨ys, h, -⟩, -⟩ := h
  induction l generalizing ys <;> simp_all [Option.bind_eq_some_iff]; grind

/-- Every set that has an encoding is the image of a set, if its members are images. -/
theorem setOf_onto [Syntax α] [Lawful α] {T} {φ : α → Option β} (h : Same T φ) (l : List β)
    (encodes : ((Ty.setOf T).write (Quotient.mk _ l)).isSome) (onto : ∀ b ∈ l, ∃ a, φ a = some b) :
    ∃ s, bag φ s = some (Quotient.mk _ l) := by
  obtain ⟨m, hm⟩ := exists_mapM onto
  obtain ⟨xs, hx⟩ : ∃ xs, m.mapM X690.encode = some xs := by
    simp only [Ty.write, Option.isSome_map, Option.isSome_iff_exists, sorted_mk] at encodes
    obtain ⟨_, ys, e, -⟩ := encodes
    exact ⟨ys, by rw [funext h.encode, mapM_bind, hm]; exact e⟩
  obtain ⟨s, p, -⟩ := X690.SetOf.existsUnique_perm m fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := forall₂_iff_mapM.2 hx
    exact Option.isSome_iff_exists.2 ⟨_, (List.forall₂_iff_get.1 this).2 i hi (this.length_eq ▸ hi)⟩
  obtain ⟨l', h', p'⟩ := List.perm_comp_forall₂ p (forall₂_iff_mapM.2 hm)
  exact ⟨s, by rw [bag, forall₂_iff_mapM.1 h']; exact congrArg some (Quotient.sound p')⟩

/-- 11.5: the component `[n] T DEFAULT d`. -/
theorem withDefault [Syntax α] [Lawful α] [DecidableEq α] {T : Ty α} (h : Same T some) (n : Fin 31) (d a : α) :
    (X690.withDefault n (value d) (value a)).mapM image =
      (Components.default (.explicit (context n) T) d .nil).write (a, ()) := by
  by_cases e : a = d <;> simp [X690.withDefault, X690.value_inj, e, Components.write, Ty.write, h a, Option.map_eq_bind]

end Standards.X690Second.Agree
