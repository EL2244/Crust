import Theorems.Rfc9420Second.Maps
import Theorems.Rfc9420Second.Syntax

/-! The two texts of RFC 9420 encode and decode alike. -/
namespace Standards.Rfc9420Second.Agree
open Format Rfc9420 Mathematics
open Rfc9846 (Reader fixed number bytesBE_one natOfBytesBE_bytesBE)
variable {α β γ : Type} {X : Bytes}

/-- 2.1: both texts, field by field. -/
@[simp] theorem read_bind (T : Reader α) (f : α → Reader β) : (T >>= f) X = (T X).bind fun p => f p.1 p.2 := rfl
@[simp] theorem read_pure (a : α) : (pure a : Reader α) X = some (a, X) := rfl
@[simp] theorem read_map (f : α → β) (T : Reader α) : (f <$> T) X = (T X).map fun p => (f p.1, p.2) := by
  simp [Functor.map, StateT.map, Option.map_eq_bind, Function.comp_def]
@[simp] theorem read_failure : (failure : Reader α) X = none := rfl
@[simp] theorem read_lift (x : Option α) : (liftM x : Reader α) X = x.map (·, X) := by cases x <;> rfl
@[simp] theorem struct_nil : Rfc9420.struct [] = some [] := rfl
@[simp] theorem struct_cons (x : Option Bytes) (l) :
    Rfc9420.struct (x :: l) = x.bind fun a => (Rfc9420.struct l).map (a ++ ·) := by
  cases x <;> cases h : l.mapM id <;> simp [Rfc9420.struct, h]

@[simp] theorem encode_seq (T : Format α) (U : α → Format β) (a b) : ((seq T U).encode (a, b)).toOption =
    (T.encode a).toOption.bind fun x => ((U a).encode b).toOption.map (x ++ ·) := by simp [encode]
@[simp] theorem encode_pair (T : Format α) (U : Format β) (a b) : ((T ⊗ U).encode (a, b)).toOption =
    (T.encode a).toOption.bind fun x => (U.encode b).toOption.map (x ++ ·) := encode_seq ..
@[simp] theorem encode_view (T : Format α) (lower : β → Option α) (raise h b) :
    ((view T lower raise h).encode b).toOption = (lower b).bind fun a => (T.encode a).toOption := by simp [encode]
@[simp] theorem encode_made (T : Format α) (make : α → β) (fields h b) :
    ((made T make fields h).encode b).toOption = (fields b).bind fun a => (T.encode a).toOption := encode_view ..
@[simp] theorem encode_empty (u) : (empty.encode u).toOption = some [] := rfl
@[simp] theorem read_seq (T : Format α) (U : α → Format β) :
    (seq T U).read X = (T.read X).bind fun p => ((U p.1).read p.2).map fun q => ((p.1, q.1), q.2) := by
  simp [Format.read, Option.map_eq_bind, Function.comp_def]
@[simp] theorem read_pair (T : Format α) (U : Format β) :
    (T ⊗ U).read X = (T.read X).bind fun p => (U.read p.2).map fun q => ((p.1, q.1), q.2) := read_seq ..
@[simp] theorem read_view (T : Format α) (lower : β → Option α) (raise h) :
    (view T lower raise h).read X = (T.read X).bind fun p => (raise p.1).map (·, p.2) := by
  simp [Format.read, Option.map_eq_bind, Function.comp_def]
@[simp] theorem read_made (T : Format α) (make : α → β) (fields h) :
    (made T make fields h).read X = (T.read X).map fun p => (make p.1, p.2) := by
  simp [made, Option.map_eq_bind, Function.comp_def]
@[simp] theorem read_empty : empty.read X = some ((), X) := rfl
@[simp] theorem read_void : (void : Format α).read X = none := rfl
@[simp] theorem write_unit (u : Unit) : write u = some [] := rfl
@[simp] theorem read_unit : (read : Reader Unit) X = some ((), X) := rfl

/-- 2.1. -/
theorem exactly (n : Nat) (X : Bytes) : (exactly n X).toOption = decode (Vector Byte n) X := by
  show _ = Rfc9846.decode (fixed n) X
  unfold Rfc9420Second.exactly Rfc9846.decode fixed
  split
  · subst n; simp
  · split <;> simp; omega

theorem decode [Syntax α] {T : Format β} {f : α → β} (h : Agrees T f) (X : Bytes) :
    (T.decode X).toOption = (decode α X).map f := by
  simp only [Format.decode, Rfc9420.decode, Rfc9846.decode, h.read]
  rcases (read : Reader α) X with _ | ⟨a, _ | _⟩ <;> rfl

private theorem encode_uint (n x : Nat) :
    ((Format.uint n).encode x).toOption = (Rfc9420.uint (8 * n) x).map fun v => (bytesBE v).toList := by
  simp only [encode, digits, Rfc9420.uint]; split <;> rfl

private theorem uint_toNat {w : Nat} (x : BitVec w) : Rfc9420.uint w x.toNat = some x := by
  simp [Rfc9420.uint, x.isLt]

private theorem read_uint (n : Nat) : (Format.uint n).read X = (number n X).map fun p => (p.1.toNat, p.2) := by
  ext ⟨x, rest⟩
  simp only [read_iff, encode, bind_ok, pure_ok, digits_iff, Option.map_eq_some_iff, Prod.exists,
    Rfc9846.number_eq_some, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨v, rfl, rfl⟩, rfl⟩
    have := Rfc8439.natOfBytesLE_lt v.toList.reverse
    exact ⟨_, rest, by rw [Rfc9846.bytesBE_ofNat], Nat.mod_eq_of_lt (by simpa [natOfBytesBE] using this), rfl⟩
  · rintro ⟨v, _, rfl, rfl, rfl⟩
    exact ⟨_, ⟨_, natOfBytesBE_bytesBE v, rfl⟩, rfl⟩

theorem encode_uint16 (x : Nat) : (uint16.encode x).toOption = uint 16 x >>= write := by
  rw [encode_uint]; cases uint 16 x <;> rfl
theorem encode_uint32 (x : Nat) : (uint32.encode x).toOption = uint 32 x >>= write := by
  rw [encode_uint]; cases uint 32 x <;> rfl

theorem number8 : Agrees uint8 (BitVec.toNat : Rfc9846.uint8 → Nat) :=
  ⟨fun x => by rw [encode_uint, uint_toNat]; rfl, fun _ => read_uint 1⟩
theorem number16 : Agrees uint16 (BitVec.toNat : Rfc9846.uint16 → Nat) :=
  ⟨fun x => by rw [encode_uint, uint_toNat]; rfl, fun _ => read_uint 2⟩
theorem number32 : Agrees uint32 (BitVec.toNat : Rfc9846.uint32 → Nat) :=
  ⟨fun x => by rw [encode_uint, uint_toNat]; rfl, fun _ => read_uint 4⟩
theorem number64 : Agrees uint64 (BitVec.toNat : Rfc9846.uint64 → Nat) :=
  ⟨fun x => by rw [encode_uint, uint_toNat]; rfl, fun _ => read_uint 8⟩
theorem array (n : Nat) : Agrees (array n) (id : Vector Byte n → _) :=
  ⟨fun _ => rfl, fun X => by show fixed n X = (fixed n X).map _; simp⟩

/-- 2.1: what the first text writes determines the value, as the second text reads it. -/
theorem write_inj [Syntax α] {T : Format β} {f : α → β} (h : Agrees T f) {a a' : α} {X : Bytes}
    (ha : write a = some X) : write a' = some X ↔ f a' = f a := by
  rw [← h.write, ← eq_ok] at *
  exact ⟨fun h' => encode_inj T h' ha, fun e => e ▸ ha⟩

/-- 2.1.2. -/
theorem header (n : Nat) : (header n).toOption = WriteVarint n := by
  ext e
  rw [← eq_ok, header_cases]
  have (m : Nat) (x : BitVec (8 * m)) : (bytesBE x).toList = e ↔ e.length = m ∧ natOfBytesBE e = x.toNat := by
    refine ⟨by rintro rfl; simp [natOfBytesBE_bytesBE], ?_⟩
    rintro ⟨rfl, h⟩
    have := Rfc9846.bytesBE_ofNat (first e.length e)
    simp only [toList_first, List.take_length, h, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    simp [this]
  unfold WriteVarint
  repeat' split
  all_goals
    simp only [write, Option.some.injEq, this, reduceCtorEq, BitVec.toNat_append, BitVec.toNat_ofNatLT]
    try rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    simp; omega

private theorem next_nil : next_byte [] = none := rfl
private theorem next_cons (a : Byte) : next_byte (a :: X) = some (a.toNat, X) := by
  simp [next_byte, number, fixed, natOfBytesBE, natOfBytesLE, -List.foldr_reverse, -Vector.foldr_toList]

private theorem varint (a : Byte) : ReadVarint (a :: X) = match a.toNat / 64, X with
    | 0, X => some (a.toNat % 64, X)
    | 1, b :: X => let v := a.toNat % 64 * 256 + b.toNat; if v < 64 then none else some (v, X)
    | 2, b :: c :: d :: X =>
      let v := ((a.toNat % 64 * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat
      if v < 16384 then none else some (v, X)
    | _, _ => none := by
  have mask (x : Nat) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
  have : a.toNat / 64 < 4 := by omega
  simp only [ReadVarint, read_bind, next_cons, Option.bind_some, ← Nat.shiftRight_eq_div_pow _ 6] at *
  generalize a.toNat >>> 6 = k at *
  match k, X with
  | 0, _ | 1, [] | 1, _ :: _ | 2, [] | 2, [_] | 2, [_, _] | 2, _ :: _ :: _ :: _ | 3, _ =>
    simp [List.finRange_succ, next_cons, next_nil, mask, Nat.shiftLeft_eq] <;> split <;> rfl

theorem readHeader (X : Bytes) : readHeader X = ReadVarint X := by
  ext ⟨n, rest⟩
  simp only [readHeader_iff, header_cases]
  constructor
  · rintro ⟨e, ⟨_, l, v⟩ | ⟨_, _, l, v⟩ | ⟨_, _, l, v⟩, rfl⟩
    · match e, l with
      | [a], _ =>
        simp [natOfBytesBE, natOfBytesLE] at v
        simp [varint, show a.toNat / 64 = 0 by omega]; omega
    · match e, l with
      | [a, b], _ =>
        simp [natOfBytesBE, natOfBytesLE] at v
        simp [varint, show a.toNat / 64 = 1 by omega]; omega
    · match e, l with
      | [a, b, c, d], _ =>
        simp [natOfBytesBE, natOfBytesLE] at v
        simp [varint, show a.toNat / 64 = 2 by omega]; omega
  · rcases X with _ | ⟨a, X⟩
    · nofun
    rw [varint]
    split <;> simp only [Option.ite_none_left_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_imp_iff]
    · rintro ⟨rfl, rfl⟩
      exact ⟨[a], .inl (by simp [natOfBytesBE, natOfBytesLE]; omega), rfl⟩
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨[a, _], .inr (.inl (by simp [natOfBytesBE, natOfBytesLE]; omega)), rfl⟩
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨[a, _, _, _], .inr (.inr (by simp [natOfBytesBE, natOfBytesLE]; omega)), rfl⟩

private theorem encode_framed (x : Bytes) : (framed x).toOption = Rfc9420.struct [WriteVarint x.length, x] := by
  simp [framed, header, Option.map_eq_bind, Function.comp_def]

private theorem read_unframed :
    unframed X = (ReadVarint X).bind fun p => (fixed p.1 p.2).map fun q => (q.1.toList, q.2) := by
  simp [unframed, readHeader, Option.map_eq_bind, Function.comp_def]; rfl

theorem octets : Agrees octets (id : Bytes → Bytes) :=
  ⟨encode_framed, fun X => by
    show unframed X = Option.map _ ((_ >>= _ : Reader _) X)
    simp [read_unframed, Option.map_bind, Function.comp_def]⟩

private theorem elements_map (T : Reader α) (f : α → β) (U) (h : ∀ X, U X = (T X).map fun p => (f p.1, p.2)) :
    elements U X = (Rfc9846.elements T X).map (·.map f) := by
  fun_induction Rfc9846.elements T X with
  | case1 => rw [Rfc9420Second.elements]; rfl
  | case2 X ne ih =>
    rw [Rfc9420Second.elements, if_no ne, h]
    rcases T X with _ | ⟨a, rest⟩
    · rfl
    · by_cases lt : rest.length < X.length <;> simp [lt]
      rw [ih rest lt]; cases Rfc9846.elements T rest <;> rfl

/-- 2.1.2: vectors of elements that take at least one octet. -/
theorem vector [Syntax α] {T : Format β} {f : α → β} (h : Agrees T f) (nonempty : T.read [] = none := by rfl) :
    Agrees (vector T) fun x : List α => x.map f where
  write x := by
    have parts : (x.map f).mapM (fun b => (T.encode b).toOption) = (x.map write).mapM id := by
      simp [List.mapM_map, Function.comp_def, h.write]
    have full (l : List β) (p) (hp : l.mapM (fun b => (T.encode b).toOption) = some p) : [] ∉ p := by
      induction l generalizing p with
      | nil => cases hp; simp
      | cons b l ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hp
        obtain ⟨e, he, s, hs, ⟨rfl⟩⟩ := hp
        have := (read_iff T (a := b) (rest := [])).2 ⟨e, eq_ok.2 he, rfl⟩
        refine List.not_mem_cons_of_ne_of_not_mem (fun e0 => ?_) (ih s hs)
        simp [← e0, nonempty] at this
    show _ = (Rfc9420.struct _ >>= _)
    simp only [encode, toOption_bind, toOption_mapM, toOption_require, encode_framed, Rfc9420.struct, ← parts]
    cases hp : (x.map f).mapM (fun b => (T.encode b).toOption) 
    · rfl
    · simp [guard, full _ _ hp]
  read X := by
    show _ = Option.map _ ((_ >>= _ : Reader _) X)
    simp [Format.read, read_unframed, elements_map _ f _ h.read, Option.bind_assoc, Function.comp_def,
      Option.map_eq_bind]

/-- 2.1: the combinators. -/
@[simp] theorem encode_onlyIf (p : Prop) [Decidable p] (T : Format α) (x) : ((onlyIf p T).encode x).toOption =
    if p then x.bind fun a => (T.encode a).toOption else if x.isNone then some [] else none := by
  unfold onlyIf; split <;> simp; split <;> rfl
@[simp] theorem read_onlyIf (p : Prop) [Decidable p] (T : Format α) : (onlyIf p T).read X =
    if p then (T.read X).map fun q => (some q.1, q.2) else some (none, X) := by
  unfold onlyIf; split <;> simp

theorem versioned_write (T : Format α) (a) :
    ((versioned T).encode a).toOption = Rfc9420.struct [write Rfc9420.mls10, (T.encode a).toOption] := by
  simp [versioned, after, ← number16.write]; rfl
theorem versioned_read (T : Format α) :
    (versioned T).read X = ((read : Reader Version) X).bind fun p => T.read p.2 := by
  show _ = Option.bind ((_ >>= _ : Reader _) X) _
  simp only [versioned, after, read_view, read_pair, number16.read, read_bind, Option.bind_map, Option.bind_assoc]
  refine congrArg _ (funext fun ⟨v, r⟩ => ?_)
  have : v.toNat = mls10 ↔ v = Rfc9420.mls10 := ⟨fun e => BitVec.eq_of_toNat_eq e, fun e => e ▸ rfl⟩
  by_cases h : v = Rfc9420.mls10 <;> cases e : T.read r <;> simp [e, h, this, show Rfc9420.mls10.toNat = mls10 from rfl]

/-- 2.1.1. -/
theorem optional [Syntax α] {T : Format β} {f : α → β} (h : Agrees T f) :
    Agrees (optional T) fun x : Option α => x.map f where
  write x := by cases x <;> simp [Format.optional, select, h.write, write] <;> rfl
  read X := by
    show _ = Option.map _ ((_ >>= _ : Reader _) X)
    simp only [Format.optional, select, read_view, read_seq, number8.read, read_bind, Option.bind_map,
      Option.bind_assoc, Option.map_bind]
    refine congrArg _ (funext fun ⟨v, r⟩ => ?_)
    dsimp only [Function.comp]
    split
    · have : v.toNat = 0 ∨ v.toNat = 1 := by omega
      obtain rfl | rfl : v = 0 ∨ v = 1 := this.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
      · rfl
      · simp [h.read, Function.comp_def, Option.map_eq_bind, Option.bind_assoc]
    · split <;> simp_all

/-- 2.1: an enumerated type of the first text is a number among the values that it lists. -/
theorem enumerated {n : Nat} {τ : Type} [DecidableEq τ] {_ : Syntax (BitVec (8 * n))}
    (number : Agrees (Format.uint n) (BitVec.toNat (w := 8 * n))) (l : List (τ × BitVec (8 * n))) (code : τ → Nat)
    (values : List Nat) (h : (∀ p ∈ l, code p.1 = p.2.toNat) ∧ values = l.map (code ·.1) := by decide)
    (all : ∀ t, (l.lookup t).isSome := by intro t; cases t <;> rfl) :
    @Agrees τ Nat (enum _ l) (among (.uint n) values) code := by
  obtain ⟨h, rfl⟩ := h
  have mem {a b : Type} [BEq a] [LawfulBEq a] {l : List (a × b)} {x y} (e : l.lookup x = some y) : (x, y) ∈ l := by
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp
  refine @Agrees.mk _ _ (enum _ l) _ _ (fun t => ?_) fun X => ?_
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (all t)
    show _ = l.lookup t >>= write
    have := h _ (mem e)
    rw [among, encode_view, if_yes (List.mem_map_of_mem (mem e)), e, this]; exact number.write v
  · show _ = Option.map _ ((_ >>= _ : Reader _) X)
    simp only [among, read_view, number.read, read_bind, Option.bind_map, Option.map_bind, read_lift]
    refine congrArg _ (funext fun ⟨v, r⟩ => ?_)
    dsimp only [Function.comp]
    cases e : (l.map Prod.swap).lookup v with
    | some t =>
      obtain ⟨p, hp, ⟨rfl⟩⟩ := List.mem_map.1 (mem e)
      rw [if_yes (List.mem_map.2 ⟨p, hp, h p hp⟩), ← h p hp]; rfl
    | none =>
      rw [if_no]; · rfl
      intro m
      obtain ⟨p, hp, e'⟩ := List.mem_map.1 m
      have := List.lookup_eq_none_iff.1 e _ (List.mem_map_of_mem hp)
      simp [BitVec.eq_of_toNat_eq ((h p hp).symm.trans e')] at this

/-- 2.1: the format is that of a selector with the type that depends on it. -/
abbrev Selects {τ : Type} [Syntax τ] {Select : τ → Type} [∀ t, Syntax (Select t)] (T : Format β)
    (g : ∀ t, Select t → β) : Prop :=
  (∀ t x, (T.encode (g t x)).toOption = Rfc9420.struct [write t, write x]) ∧ ∀ X, T.read X =
    ((read : Reader τ) X).bind fun p => ((read : Reader (Select p.1)) p.2).map fun q => (g p.1 q.1, q.2)

theorem selected {n : Nat} {τ : Type} [Syntax τ] {Select : τ → Type} [∀ t, Syntax (Select t)] {code : τ → Nat} {values}
    (tag : Agrees (among (.uint n) values) code) {selector : β → Nat} {case : Nat → Format β} (g : ∀ t, Select t → β)
    (cases : ∀ t, Agrees (case (code t)) (g t)) (selects : ∀ t x, selector (g t x) = code t ∧ code t ∈ values)
    (others : ∀ v ∉ values, ∀ X, (case v).read X = none) :
    Selects (select n selector case) g := by
  refine ⟨fun t x => ?_, fun X => ?_⟩
  · have := tag.write t
    simp [among, (selects t x).2] at this
    simp [select, (selects t x).1, this, (cases t).write]
  · have := tag.read X
    simp only [among, read_view] at this
    simp only [select, read_view, read_seq]
    rcases e : (read : Reader τ) X with _ | ⟨t, r⟩ <;> rcases e' : (Format.uint n).read X with _ | ⟨v, r'⟩ <;>
      simp [e, e'] at this ⊢
    · simp [others v this]
    · obtain ⟨-, rfl, rfl⟩ := this
      simp [(cases t).read, Option.bind_assoc, Function.comp_def, (selects t _).1, Option.map_eq_bind]

/-- 2.1.2: the same for strings of octets. -/
theorem write_octets (x : Bytes) : (Format.octets.encode x).toOption = write x := octets.write x
theorem read_octets : Format.octets.read X = (read : Reader Bytes) X := by simp [octets.read]

/-- The formats of the fields agree. -/
local macro "by_case " "[" unfolded:ident,* "]" "[" fields:term,* "]" : tactic => do
  let (fields, unfolded) := (fields.getElems.push (← `(number8)), unfolded.getElems)
  `(tactic| (
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simp [$[$unfolded:ident],*, signed, write_octets, $[Agrees.write $fields],*] <;>
        first | rfl | simp [Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
    · simp [$[$unfolded:ident],*, signed, read_octets, $[Agrees.read $fields],*, Option.map_eq_bind, Option.bind_assoc,
        Function.comp_def] <;> first | rfl | exact (Option.bind_fun_some _).symm))

private theorem unfolded [Syntax α] {T : Format β} {f : α → β} {l : α → List (Option Bytes)} {U : Reader γ}
    {V : γ → Reader α} (h : @Agrees _ _ ⟨fun x => Rfc9420.struct (l x), U >>= V⟩ T f)
    (e : ‹Syntax α› = ⟨fun x => Rfc9420.struct (l x), U >>= V⟩ := by rfl) : Agrees T f := e ▸ h

/-- The same for a structure of the first text. -/
local macro "by_fields " "[" names:ident,* "]" "[" fields:term,* "]" : tactic =>
  `(tactic| (refine unfolded ?_ rfl; by_case [$names,*] [$fields,*]))

/-- A selector and its case make up a structure of the first text. -/
local macro "by_select " h:term : tactic =>
  `(tactic| (
    refine unfolded (@Agrees.mk _ _ (_) _ _ (fun _ => (And.left $h) _ _) fun X => ((And.right $h) X).trans ?_) rfl
    simp [Option.map_eq_bind, Option.bind_assoc, Function.comp_def]))

/-- 5.3. -/
theorem certificate : Agrees Format.octets Certificate.cert_data := by by_fields [id] []

theorem credentialType : Agrees (among uint16 [1, 2]) fun t : CredentialType => t.value.toNat :=
  enumerated number16 _ _ _

theorem credential : Agrees Credential.format Rfc9420.Credential.second := by
  by_select selected credentialType (fun t x => Rfc9420.Credential.second ⟨t, x⟩)
    (by intro t; cases t <;> by_case [CredentialType.value, Rfc9420.Credential.second] [vector certificate])
    (by intro t; cases t <;> simp [CredentialType.value, Rfc9420.Credential.second, Credential.type])
    (by intro v h X; split <;> simp_all)

/-- 7.1. -/
theorem parentNode : Agrees ParentNode.format Rfc9420.ParentNode.second := by
  by_fields [ParentNode.format, Rfc9420.ParentNode.second] [vector number32]
/-- 7.2. -/
theorem capabilities : Agrees Capabilities.format Rfc9420.Capabilities.second := by
  by_fields [Capabilities.format, Rfc9420.Capabilities.second] [vector number16]
theorem extension_format : Agrees Extension.format Rfc9420.Extension.second := by
  by_fields [Extension.format, Rfc9420.Extension.second] [number16]

private def sourceCode : LeafNodeSource → Nat | .key_package => 1 | .update => 2 | .commit => 3

private theorem source : Selects Source.format LeafNode.source :=
  selected (enumerated number8 _ sourceCode [1, 2, 3]) _
    (by intro t; cases t
        · by_fields [sourceCode, LeafNode.source] [number64]
        all_goals by_case [sourceCode, LeafNode.source] [])
    (by intro t; cases t <;> simp [sourceCode, LeafNode.source, Source.type])
    (by intro v h X; split <;> simp_all)

theorem leafNode : Agrees LeafNode.format Rfc9420.LeafNode.second := by
  have ⟨written, parsed⟩ := source
  by_fields [LeafNode.format, Leaf.format, Rfc9420.LeafNode.second, written, parsed]
    [credential, capabilities, vector extension_format]

theorem leafNodeTBS (x : Rfc9420.LeafNode) (group_id : Bytes) (L : Nat) :
    (LeafNodeTBS.encode (x.second.fields.toBeSigned group_id L)).toOption = Rfc9420.LeafNodeTBS x group_id L := by
  obtain ⟨_, _, _, _, _ | _ | _, _, _, _⟩ := x <;>
    simp [LeafNodeTBS, Leaf.toBeSigned, Leaf.format, Rfc9420.LeafNode.second, Rfc9420.LeafNodeTBS, source.1,
      write_octets, credential.write, capabilities.write, (vector extension_format).write, encode_uint32,
      show ∀ x, (LeafNode.source .key_package x).type = 1 from fun _ => rfl,
      show ∀ x, (LeafNode.source .update x).type = 2 from fun _ => rfl,
      show ∀ x, (LeafNode.source .commit x).type = 3 from fun _ => rfl,
      Option.map_eq_bind, Option.bind_assoc, Function.comp_def]

/-- 7.6. -/
theorem hpkeCiphertext : Agrees HPKECiphertext.format Rfc9420.HPKECiphertext.second := by
  by_fields [HPKECiphertext.format, Rfc9420.HPKECiphertext.second] []
theorem updatePathNode : Agrees UpdatePathNode.format Rfc9420.UpdatePathNode.second := by
  by_fields [UpdatePathNode.format, Rfc9420.UpdatePathNode.second] [vector hpkeCiphertext]
theorem updatePath_format : Agrees UpdatePath.format Rfc9420.UpdatePath.second := by
  by_fields [UpdatePath.format, Rfc9420.UpdatePath.second] [leafNode, vector updatePathNode]

/-- 8.1. -/
theorem groupContext : Agrees GroupContext.format Rfc9420.GroupContext.second := by
  by_fields [GroupContext.format, Rfc9420.GroupContext.second, versioned_write, versioned_read]
    [number16, number64, vector extension_format]

private def pskCode : PSKType → Nat | .external => 1 | .resumption => 2

/-- 8.4. -/
theorem preSharedKeyID : Agrees PreSharedKeyID.format Rfc9420.PreSharedKeyID.second := by
  have : Selects PSKName.format Rfc9420.PreSharedKeyID.name :=
    selected (enumerated number8 _ pskCode [1, 2]) _
      (by intro t; cases t
          · by_case [pskCode, Rfc9420.PreSharedKeyID.name] []
          · by_fields [pskCode, Rfc9420.PreSharedKeyID.name] [number64])
      (by intro t; cases t <;> simp [pskCode, Rfc9420.PreSharedKeyID.name])
      (by intro v h X; split <;> simp_all)
  have ⟨written, parsed⟩ := this
  by_fields [PreSharedKeyID.format, Rfc9420.PreSharedKeyID.second, written, parsed] []

/-- 10. -/
theorem keyPackage : Agrees KeyPackage.format Rfc9420.KeyPackage.second := by
  by_fields [KeyPackage.format, KeyPackageTBS.format, Rfc9420.KeyPackage.second]
    [number16, leafNode, vector extension_format]

theorem keyPackageTBS (x : Rfc9420.KeyPackage) :
    (KeyPackageTBS.format.encode x.second.fields).toOption = Rfc9420.KeyPackageTBS x := by
  simp [KeyPackageTBS.format, Rfc9420.KeyPackage.second, Rfc9420.KeyPackageTBS, write_octets, number16.write,
    leafNode.write, (vector extension_format).write]

/-- 11.1. -/
theorem requiredCapabilities : Agrees RequiredCapabilities.format Rfc9420.RequiredCapabilities.second := by
  by_fields [RequiredCapabilities.format, Rfc9420.RequiredCapabilities.second] [vector number16]

private def proposalCode : ProposalType → Nat
  | .add => 1 | .update => 2 | .remove => 3 | .psk => 4 | .reinit => 5 | .external_init => 6
  | .group_context_extensions => 7

/-- 12.1. -/
theorem proposal : Agrees Proposal.format Rfc9420.Proposal.second := by
  by_select selected (enumerated number16 _ proposalCode [1, 2, 3, 4, 5, 6, 7])
    (fun t x => Rfc9420.Proposal.second ⟨t, x⟩)
    (by intro t; cases t <;> by_fields [proposalCode, Proposal.case, Rfc9420.Proposal.second]
          [keyPackage, leafNode, number16, number32, preSharedKeyID, vector extension_format])
    (by intro t; cases t <;> simp [proposalCode, Rfc9420.Proposal.second, Proposal.type])
    (by intro v h X; unfold Proposal.case; split <;> simp_all)

/-- 12.1.8.1. -/
theorem external_senders :
    Agrees external_senders fun x : Rfc9420.external_senders => x.map (·.second) :=
  vector (by by_fields [ExternalSender.second] [credential])

private def referenceCode : ProposalOrRefType → Nat | .proposal => 1 | .reference => 2

/-- 12.4. -/
theorem proposalOrRef : Agrees ProposalOrRef.format Rfc9420.ProposalOrRef.second := by
  by_select selected (enumerated number8 _ referenceCode [1, 2]) (fun t x => Rfc9420.ProposalOrRef.second ⟨t, x⟩)
    (by intro t; cases t <;> by_case [referenceCode, Rfc9420.ProposalOrRef.second] [proposal])
    (by intro t; cases t <;> simp [referenceCode, Rfc9420.ProposalOrRef.second])
    (by intro v h X; split <;> simp_all)

theorem commit_format : Agrees Commit.format Rfc9420.Commit.second := by
  by_fields [Commit.format, Rfc9420.Commit.second] [vector proposalOrRef, optional updatePath_format]

/-- 12.4.3. -/
theorem groupInfo : Agrees GroupInfo.format Rfc9420.GroupInfo.second := by
  by_fields [GroupInfo.format, GroupInfoTBS.format, Rfc9420.GroupInfo.second]
    [groupContext, number32, vector extension_format]

theorem groupInfoTBS (x : Rfc9420.GroupInfo) :
    (GroupInfoTBS.format.encode x.second.fields).toOption = Rfc9420.GroupInfoTBS x := by
  simp [GroupInfoTBS.format, Rfc9420.GroupInfo.second, Rfc9420.GroupInfoTBS, write_octets, number32.write,
    groupContext.write, (vector extension_format).write]

/-- 12.4.3.1. -/
theorem groupSecrets : Agrees GroupSecrets.format Rfc9420.GroupSecrets.second := by
  have : Agrees Format.octets PathSecret.path_secret := by by_fields [id] []
  by_fields [GroupSecrets.format, Rfc9420.GroupSecrets.second] [optional this, vector preSharedKeyID]

theorem welcome_format : Agrees Welcome.format Rfc9420.Welcome.second := by
  have : Agrees (Format.octets ⊗ HPKECiphertext.format) EncryptedGroupSecrets.second := by
    by_fields [EncryptedGroupSecrets.second] [hpkeCiphertext]
  by_fields [Welcome.format, Rfc9420.Welcome.second] [number16, vector this]

/-- 12.4.3.2. -/
theorem externalPub : Agrees ExternalPub Rfc9420.ExternalPub.external_pub := by by_fields [ExternalPub] []

private def nodeCode : NodeType → Nat | .leaf => 1 | .parent => 2

/-- 12.4.3.3. -/
theorem entry : Agrees Entry.format Rfc9420.Node.second := by
  by_select selected (enumerated number8 _ nodeCode [1, 2]) (fun t x => Rfc9420.Node.second ⟨t, x⟩)
    (by intro t; cases t <;> by_case [nodeCode, Rfc9420.Node.second] [leafNode, parentNode])
    (by intro t; cases t <;> simp [nodeCode, Rfc9420.Node.second])
    (by intro v h X; split <;> simp_all)

theorem ratchet_tree :
    Agrees ratchet_tree fun x : List (Option Rfc9420.Node) => x.map (Option.map (·.second)) :=
  vector (optional entry)

private def senderCode : SenderType → Nat
  | .member => 1 | .external => 2 | .new_member_proposal => 3 | .new_member_commit => 4

/-- 6. -/
theorem sender_format : Agrees Sender.format Rfc9420.Sender.second := by
  by_select selected (enumerated number8 _ senderCode [1, 2, 3, 4]) (fun t x => Rfc9420.Sender.second ⟨t, x⟩)
    (by intro t; cases t <;> by_case [senderCode, Rfc9420.Sender.second] [number32])
    (by intro t; cases t <;> simp [senderCode, Rfc9420.Sender.second, Sender.type])
    (by intro v h X; split <;> simp_all)

theorem contentType : Agrees (among uint8 [1, 2, 3]) ContentType.second := enumerated number8 _ _ _

theorem wireFormat : Agrees (among uint16 [1, 2, 3, 4, 5]) WireFormat.second := enumerated number16 _ _ _

theorem content (t : ContentType) : Agrees (Content.case t.second) (Rfc9420.FramedContent.content t) := by
  cases t <;> by_case [ContentType.second, Content.case, Rfc9420.FramedContent.content] [proposal, commit_format]

@[simp] theorem content_type (t : ContentType) (x) : (Rfc9420.FramedContent.content t x).type = t.second := by
  cases t <;> rfl

theorem framedContent : Agrees FramedContent.format Rfc9420.FramedContent.second := by
  have ⟨written, parsed⟩ := selected (selector := Content.type) contentType _ content
    (by intro t; cases t <;> simp [ContentType.second]) (by intro v h X; unfold Content.case; split <;> simp_all)
  by_fields [FramedContent.format, Rfc9420.FramedContent.second, written, parsed] [number64, sender_format]

@[simp] theorem framed_type (x : Rfc9420.FramedContent) : x.second.content.type = x.content_type.second :=
  content_type ..

/-- 6.1. -/
theorem authData (t : ContentType) :
    Agrees (FramedContentAuthData.format t.second) (Rfc9420.FramedContentAuthData.second (t := t)) := by
  cases t <;> by_fields [ContentType.second, FramedContentAuthData.format, Rfc9420.FramedContentAuthData.second] []

/-- 6. -/
theorem authenticatedContent : Agrees AuthenticatedContent.format Rfc9420.AuthenticatedContent.second := by
  by_fields [AuthenticatedContent.format, Rfc9420.AuthenticatedContent.second]
    [wireFormat, framedContent, authData _]

/-- 6.2. -/
theorem membership (s : Rfc9420.Sender) :
    Agrees (onlyIf (s.second.type = 1) Format.octets) (PublicMessage.tag s.sender_type) := by
  obtain ⟨_ | _ | _ | _, _⟩ := s <;> by_case [Rfc9420.Sender.second, Sender.type, PublicMessage.tag] []

theorem publicMessage : Agrees PublicMessage.format Rfc9420.PublicMessage.second := by
  have sender (x : Rfc9420.FramedContent) : x.second.sender = x.sender.second := rfl
  refine unfolded (@Agrees.mk _ _ (_) _ _ (fun _ => ?_) fun _ => ?_) rfl
  · simp [-encode_onlyIf, PublicMessage.format, Rfc9420.PublicMessage.second, framedContent.write, (authData _).write,
      sender, (membership _).write]
  · simp [-read_onlyIf, PublicMessage.format, Rfc9420.PublicMessage.second, framedContent.read, (authData _).read,
      sender, (membership _).read, Option.map_eq_bind, Option.bind_assoc, Function.comp_def]

/-- 6.3. -/
theorem privateMessage : Agrees PrivateMessage.format Rfc9420.PrivateMessage.second := by
  by_fields [PrivateMessage.format, Rfc9420.PrivateMessage.second] [number64, contentType]

/-- 6.3.2. -/
theorem senderData : Agrees SenderData.format Rfc9420.SenderData.second := by
  have written (x : Vector Byte 4) : ((Format.array 4).encode x).toOption = write x := rfl
  by_fields [SenderData.format, Rfc9420.SenderData.second, written] [number32, array 4]

/-- 6. -/
theorem mlsMessage : Agrees MLSMessage.format Rfc9420.MLSMessage.second := by
  obtain ⟨T, e, written, parsed⟩ : ∃ T, MLSMessage.format = versioned T ∧
      Selects T fun t x => Rfc9420.MLSMessage.second ⟨{}, t, x⟩ := ⟨_, rfl, selected wireFormat _
    (by intro t; cases t <;> by_case [WireFormat.second, Rfc9420.MLSMessage.second]
          [publicMessage, privateMessage, welcome_format, groupInfo, keyPackage])
    (by intro t; cases t <;> simp [WireFormat.second, Rfc9420.MLSMessage.second, MLSMessage.wire_format])
    (by intro v h X; split <;> simp_all)⟩
  rw [e]
  refine unfolded (@Agrees.mk _ _ (_) _ _ (fun x => ?_) fun X => ?_) rfl
  · rw [versioned_write, written x.wire_format x.select]; simp; rfl
  · simp [versioned_read, parsed, Option.map_eq_bind, Option.bind_assoc, Function.comp_def]

/-- 7.8. -/
theorem leafInput (i : Nat) (l : Option Rfc9420.LeafNode) :
    (TreeHashInput.format.encode (.leaf i (l.map (·.second)))).toOption =
      Rfc9420.TreeHashInput .leaf (LeafNodeHashInput i l) := by
  simp [TreeHashInput.format, select, Rfc9420.TreeHashInput, LeafNodeHashInput, (optional leafNode).write,
    encode_uint32]; rfl
theorem parentInput (p : Option Rfc9420.ParentNode) (left right : Bytes) :
    (TreeHashInput.format.encode (.parent (p.map (·.second)) left right)).toOption =
      Rfc9420.TreeHashInput .parent (ParentNodeHashInput p left right) := by
  simp [TreeHashInput.format, select, Rfc9420.TreeHashInput, ParentNodeHashInput, (optional parentNode).write,
    write_octets]; rfl
/-- 7.9. -/
theorem parentHashInput (a b c : Bytes) :
    (ParentHashInput.encode (a, b, c)).toOption = Rfc9420.ParentHashInput a b c := by
  simp [ParentHashInput, Rfc9420.ParentHashInput, write_octets]

/-- 13.4. -/
theorem extension [Syntax α] {T : Format β} {f : α → β} (h : Agrees T f) (type : ExtensionType)
    (l : List Rfc9420.Extension) : (extension T type.toNat (l.map (·.second))).toOption =
      (Rfc9420.extension l type).mapM fun data => (Rfc9420.decode α data).map f := by
  simp only [Rfc9420Second.extension, Rfc9420.extension, toOption_optionMapM, decode h, List.find?_map,
    Function.comp_def, Rfc9420.Extension.second, BitVec.toNat_inj]
  cases l.find? _ <;> rfl

end Standards.Rfc9420Second.Agree
