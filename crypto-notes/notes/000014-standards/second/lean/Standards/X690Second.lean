import Standards.Basic

/-!
# ITU-T X.690, ASN.1 encoding rules (February 2021), second text

This text states the rules as relations between values and octets. Clause 8 leaves options to the sender, and
clauses 10 and 11 take them away. An ASN.1 type is a term of `Ty α`, and its values are those of `α`. The functions
at the end run: `encode` gives the distinguished encoding in closed form, and `decode` inverts it.
-/
namespace Standards.X690Second

/-! ## 6 Convention -/

/-- 6.2: bits `high` to `low` of an octet, as an unsigned number. Bit `n` has the weight `2^(n - 1)`. -/
def bits (high low : Nat) (o : Byte) : Nat := 2 * o.toNat % 2 ^ (high + 1) / 2 ^ low

/-- 6.1: bits `w` to 1 of each octet in turn, as an unsigned number. -/
def number (w : Nat) (x : Bytes) : Nat := x.foldl (fun n o => 2 ^ w * n + bits w 1 o) 0

/-- 6.3. -/
def Greater (S₁ S₂ : Bytes) : Prop :=
  -- a.
  (∃ more, more ≠ [] ∧ S₁ = S₂ ++ more) ∨
    -- b.
    ∃ same a r₁ b r₂, S₁ = same ++ a :: r₁ ∧ S₂ = same ++ b :: r₂ ∧ b.toNat < a.toNat

/-- 7: the rules that a sender follows. -/
inductive Rules
  | basic | distinguished
  deriving DecidableEq

/-- 8.9.2: two lists whose members are related one by one. -/
def Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Pairs R as bs
  | _, _ => False

/-! ## 8.1 General rules -/

/-- Table 1: the constructors are in the order of their codes. -/
inductive Class
  | universal | application | contextSpecific | «private»
  deriving DecidableEq

def Class.code : Class → Nat
  | universal => 0b00
  | application => 0b01
  | contextSpecific => 0b10
  | «private» => 0b11

/-- 8.1.2.1. -/
structure Tag where
  «class» : Class
  number : Nat
  deriving DecidableEq

abbrev universal := Tag.mk .universal
abbrev application := Tag.mk .application
abbrev context := Tag.mk .contextSpecific

/-- 8.1.2.5. -/
inductive Form
  | primitive | constructed
  deriving DecidableEq

def Form.code : Form → Nat
  | primitive => 0
  | constructed => 1

/-- 8.1.2.4.2: bit 8 is one in each octet but the last. -/
def Chained (s : Bytes) : Prop := ∃ most last, s = most ++ [last] ∧ (∀ o ∈ most, bits 8 8 o = 1) ∧ bits 8 8 last = 0

/-- 8.1.2.2, 8.1.2.4: the identifier octets. -/
def Identifier (t : Tag) (f : Form) (x : Bytes) : Prop :=
  ∃ leading s, x = leading :: s ∧ bits 8 7 leading = t.class.code ∧ bits 6 6 leading = f.code ∧
    if t.number ≤ 30 then bits 5 1 leading = t.number ∧ s = []
    else bits 5 1 leading = 0b11111 ∧ Chained s ∧ number 7 s = t.number ∧ ∀ o ∈ s.head?, bits 7 1 o ≠ 0

/-- 8.1.3.4. -/
def ShortForm (n : Nat) (x : Bytes) : Prop := ∃ o, x = [o] ∧ bits 8 8 o = 0 ∧ bits 7 1 o = n

/-- 8.1.3.5. -/
def LongForm (n : Nat) (x : Bytes) : Prop :=
  ∃ initial s, x = initial :: s ∧ s ≠ [] ∧ bits 8 8 initial = 1 ∧ bits 7 1 initial = s.length ∧ initial ≠ 0b11111111 ∧
    number 8 s = n

/-- 8.1.3.3. -/
def Definite (n : Nat) (x : Bytes) : Prop := ShortForm n x ∨ LongForm n x

/-- 10.1. -/
def Fewest (n : Nat) (x : Bytes) : Prop := ∀ y, Definite n y → x.length ≤ y.length

/-- 8.1.1: what an encoding says, apart from the form of its length. -/
structure Encoding where
  tag : Tag
  form : Form
  contents : Bytes
  deriving DecidableEq

/-- 8.1.1: the complete octets of Figure 1 or Figure 2. -/
def Encoding.Octets (r : Rules) (e : Encoding) (x : Bytes) : Prop :=
  ∃ i, Identifier e.tag e.form i ∧
    ((∃ l, Definite e.contents.length l ∧ (r = .distinguished → Fewest e.contents.length l) ∧
        x = i ++ l ++ e.contents) ∨
      r = .basic ∧ e.form = .constructed ∧ x = i ++ [0b10000000] ++ e.contents ++ [0, 0])

/-- 3.2: the complete octets of encodings, one after another. -/
def Series (r : Rules) (es : List Encoding) (x : Bytes) : Prop := ∃ xs, Pairs (·.Octets r) es xs ∧ x = xs.flatten

/-! ## 8.2 to 8.19 Contents octets -/

/-- 8.2, 11.1. -/
def BooleanContents (r : Rules) (b : Bool) (c : Bytes) : Prop :=
  ∃ o, c = [o] ∧ (b = false ↔ o = 0) ∧ (r = .distinguished → b → o = 0xff)

/-- 8.3.3: bit 8 of the first octet counts as negative. -/
def signed : Bytes → Int
  | [] => 0
  | o :: s => (bits 7 1 o - 128 * bits 8 8 o : Int) * 256 ^ s.length + number 8 s

/-- 8.3. -/
def IntegerContents (z : Int) (c : Bytes) : Prop :=
  c ≠ [] ∧ signed c = z ∧
    ∀ o₁ o₂ s, c = o₁ :: o₂ :: s → ¬(o₁ = 0xff ∧ bits 8 8 o₂ = 1) ∧ ¬(o₁ = 0 ∧ bits 8 8 o₂ = 0)

/-- 8.6.2, 11.2.1. -/
def BitContents (r : Rules) (v : Bits) (c : Bytes) : Prop :=
  ∃ initial s unused, c = initial :: s ∧ bitsOfBytesMsb s = v ++ unused ∧ initial.toNat = unused.length ∧
    unused.length ≤ 7 ∧ (r = .distinguished → ∀ b ∈ unused, b = 0)

/-- 8.6.1, 8.6.3, 8.6.4, 8.7.1, 8.7.3, 10.2: a string with the universal tag `n`, whole or in segments. Each segment
but the last has a multiple of `k` members. -/
inductive Segmented {γ : Type} (r : Rules) (n k : Nat) (Contents : List γ → Bytes → Prop) : List γ → Encoding → Prop
  | primitive {v c} : Contents v c → Segmented r n k Contents v ⟨universal n, .primitive, c⟩
  | constructed {c} (segments : List (List γ × Encoding)) : r = .basic →
      (∀ s ∈ segments, Segmented r n k Contents s.1 s.2) → (∀ s ∈ segments.dropLast, k ∣ s.1.length) →
      Series r (segments.map (·.2)) c →
      Segmented r n k Contents (segments.flatMap (·.1)) ⟨universal n, .constructed, c⟩

/-- 8.6. -/
abbrev BitString (r : Rules) := Segmented r 3 8 (BitContents r)

/-- 8.7. -/
abbrev OctetString (r : Rules) := Segmented (γ := Byte) r 4 1 Eq

/-- 8.19.4: the components of an object identifier. -/
structure Oid where
  (X Y : Nat)
  rest : List Nat
  allocated : X ≤ 2 ∧ (X < 2 → Y ≤ 39) := by decide
  deriving DecidableEq

/-- 8.19.5: `{ o n }`. -/
def Oid.child (o : Oid) (n : Nat) : Oid := {o with rest := o.rest ++ [n]}

/-- 8.19.3 to 8.19.5. -/
def Oid.subidentifiers (o : Oid) : List Nat := (o.X * 40 + o.Y) :: o.rest

/-- 8.19.2. -/
def Subidentifier (n : Nat) (s : Bytes) : Prop := Chained s ∧ number 7 s = n ∧ s.head? ≠ some 0x80

def OidContents (o : Oid) (c : Bytes) : Prop := ∃ xs, Pairs Subidentifier o.subidentifiers xs ∧ c = xs.flatten

/-- 8.23.3, 8.25: the universal tags of the types that are encoded as octet strings. -/
abbrev IsString (n : Nat) : Prop := n = 4 ∨ n = 7 ∨ n = 12 ∨ 18 ≤ n ∧ n ≤ 28 ∨ n = 30

/-- 8.15: a universal tag tells the type, and `e` encodes a value of this type. -/
def Typed (r : Rules) (e : Encoding) : Prop :=
  ∀ n, e.tag = universal n → n ≠ 0 ∧
    (n = 1 → e.form = .primitive ∧ ∃ b, BooleanContents r b e.contents) ∧
    (n = 2 ∨ n = 10 → e.form = .primitive ∧ ∃ z, IntegerContents z e.contents) ∧
    (n = 3 → ∃ v, BitString r v e) ∧
    (n = 5 → e.form = .primitive ∧ e.contents = []) ∧
    (n = 6 → e.form = .primitive ∧ ∃ o, OidContents o e.contents) ∧
    (n = 16 ∨ n = 17 → e.form = .constructed) ∧
    (IsString n → ∃ v, OctetString r v {e with tag := universal 4})

/-- 8.15: an encoding of a value whose type is known from its tags only. -/
inductive Nested (r : Rules) : Encoding → Prop
  | primitive {t c} : Typed r ⟨t, .primitive, c⟩ → Nested r ⟨t, .primitive, c⟩
  | constructed {t c} (es : List Encoding) : Typed r ⟨t, .constructed, c⟩ → Series r es c → (∀ e ∈ es, Nested r e) →
      Nested r ⟨t, .constructed, c⟩

/-! ## Types -/

/-- 8.12.3: lists whose order has no significance. -/
abbrev Bag (α : Type) := Quotient (List.isSetoid α)

mutual
/-- 5: the types. The value of `namedBits` is the set of the bits that are one, as the number in which these bits
are one. `via` names or restricts the values of a type. -/
inductive Ty : Type → Type 1
  | boolean : Ty Bool
  | integer : Ty Int
  | bitString : Ty Bits
  | namedBits : Ty Nat
  | octetString : Ty Bytes
  | null : Ty Unit
  | objectIdentifier : Ty Oid
  | sequence {α : Type} : Components α → Ty α
  | sequenceOf {α : Type} : Ty α → Ty (List α)
  | set {α : Type} : Components α → Ty α
  | setOf {α : Type} : Ty α → Ty (Bag α)
  | choice {α β : Type} : Ty α → Ty β → Ty (α ⊕ β)
  | explicit {α : Type} : Tag → Ty α → Ty α
  | implicit {α : Type} : Tag → Ty α → Ty α
  | any : Ty Encoding
  | containing {α : Type} (der : Bool) : Ty α → Ty α
  | via {α β : Type} (T : Ty α) (f : β → α) (g : α → Option β) (inverse : ∀ b, g (f b) = some b) : Ty β

/-- 5: the components of a sequence or set. Later types may depend on an earlier value. -/
inductive Components : Type → Type 1
  | nil : Components Unit
  | required {α : Type} {β : α → Type} : Ty α → ((a : α) → Components (β a)) → Components ((a : α) × β a)
  | optional {α β : Type} : Ty α → Components β → Components (Option α × β)
  | default {α β : Type} (T : Ty α) (d : α) (C : Components β) (equal : DecidableEq α := by infer_instance) :
      Components (α × β)
end

/-- 8.4. -/
def Ty.enumerated : Ty Int := .implicit (universal 10) .integer

/-- 8.23.3: the value is given by its octets. -/
def Ty.characterString (x : Nat) : Ty Bytes := .implicit (universal x) .octetString

/-- 8.1.1.4: the values of `T` that satisfy a constraint. -/
def Ty.such {α : Type} (T : Ty α) (p : α → Prop) [DecidablePred p] : Ty {a // p a} :=
  .via T (·.val) (fun a => if h : p a then some ⟨a, h⟩ else none) fun b => by simp [b.2]

/-- 8.1.1.4: `(SIZE (n))`, in octets. -/
def Ty.sized (T : Ty Bytes) (n : Nat) : Ty (Vector Byte n) :=
  .via T (·.toList) (fun x => if h : x.length = n then some (first n x) else none) fun b => by
    simp [first, List.take_of_length_le, Vector.toArray_toList]

/-- 8.1.1.4: the values of `T` under other names. -/
def Ty.as {α β : Type} (T : Ty α) (f : β → α) (g : α → β) (inverse : ∀ b, g (f b) = b := by intro; rfl) : Ty β :=
  .via T f (some ∘ g) fun b => by simp [inverse]

/-- 8.9: a sequence of two components. -/
def Ty.pair {α β : Type} (T : Ty α) (U : Ty β) : Ty (α × β) :=
  (Ty.sequence (.required T fun _ => .required U fun _ => .nil)).as (fun v => ⟨v.1, v.2, ()⟩) fun v => (v.1, v.2.1)

/-- 10.3: tags are ordered by class and then by number. -/
def Tag.le (s t : Tag) : Bool := s.class.code < t.class.code ∨ s.class = t.class ∧ s.number ≤ t.number

/-- 11.6: `a` may come before `b`. -/
def Ascending (a b : Bytes) : Prop :=
  ¬Greater (a ++ List.replicate (b.length - a.length) 0) (b ++ List.replicate (a.length - b.length) 0)

mutual
/-- 8.2 to 8.19, 10, 11: `e` encodes the value `v` of a type. -/
def Ty.Encodes (r : Rules) : {α : Type} → Ty α → α → Encoding → Prop
  | _, .boolean, v, e => ∃ c, e = ⟨universal 1, .primitive, c⟩ ∧ BooleanContents r v c
  | _, .integer, v, e => ∃ c, e = ⟨universal 2, .primitive, c⟩ ∧ IntegerContents v c
  | _, .bitString, v, e => BitString r v e
  | _, .namedBits, v, e => ∃ b, BitString r b e ∧ (∀ i, v.testBit i ↔ b[i]? = some 1) ∧
      (r = .distinguished → b.getLast? ≠ some 0)
  | _, .octetString, v, e => OctetString r v e
  | _, .null, _, e => e = ⟨universal 5, .primitive, []⟩
  | _, .objectIdentifier, v, e => ∃ c, e = ⟨universal 6, .primitive, c⟩ ∧ OidContents v c
  | _, .sequence C, v, e => ∃ c es, e = ⟨universal 16, .constructed, c⟩ ∧ C.Encodes r v es ∧ Series r es c
  | _, .sequenceOf T, v, e => ∃ c es, e = ⟨universal 16, .constructed, c⟩ ∧ Pairs (T.Encodes r) v es ∧ Series r es c
  | _, .set C, v, e => ∃ c es sent, e = ⟨universal 17, .constructed, c⟩ ∧ C.Encodes r v es ∧ sent.Perm es ∧
      Series r sent c ∧ (r = .distinguished → sent.Pairwise (·.tag.le ·.tag))
  | _, .setOf T, v, e => ∃ l es xs, e = ⟨universal 17, .constructed, xs.flatten⟩ ∧ v = Quotient.mk _ l ∧
      Pairs (T.Encodes r) l es ∧ Pairs (·.Octets r) es xs ∧ (r = .distinguished → xs.Pairwise Ascending)
  | _, .choice T _, .inl v, e => T.Encodes r v e
  | _, .choice _ T, .inr v, e => T.Encodes r v e
  | _, .explicit t T, v, e => ∃ c base, e = ⟨t, .constructed, c⟩ ∧ T.Encodes r v base ∧ base.Octets r c
  | _, .implicit t T, v, e => ∃ base, e = {base with tag := t} ∧ T.Encodes r v base
  | _, .any, v, e => e = v ∧ Nested r e
  | _, .containing der T, v, e =>
      let r' := if der then .distinguished else r
      ∃ inner x, T.Encodes r' v inner ∧ inner.Octets r' x ∧ OctetString r x e
  | _, .via T f _ _, v, e => T.Encodes r (f v) e

/-- 8.9.2, 8.9.3, 8.11.2, 8.11.3, 11.5: the encodings of the components that are present, in the order of the
definition. -/
def Components.Encodes (r : Rules) : {α : Type} → Components α → α → List Encoding → Prop
  | _, .nil, _, es => es = []
  | _, .required T C, ⟨a, b⟩, es => ∃ e es', es = e :: es' ∧ T.Encodes r a e ∧ (C a).Encodes r b es'
  | _, .optional _ C, (none, b), es => C.Encodes r b es
  | _, .optional T C, (some a, b), es => ∃ e es', es = e :: es' ∧ T.Encodes r a e ∧ C.Encodes r b es'
  | _, .default T d C _, (a, b), es => a = d ∧ C.Encodes r b es ∨
      (r = .distinguished → a ≠ d) ∧ ∃ e es', es = e :: es' ∧ T.Encodes r a e ∧ C.Encodes r b es'
end

/-- 12.1: `x` represents the value `v` of a type. -/
def Ty.Represents {α : Type} (r : Rules) (T : Ty α) (v : α) (x : Bytes) : Prop := ∃ e, T.Encodes r v e ∧ e.Octets r x

/-! ## The distinguished encoding as a function -/

/-- 10.1: the fewest places of `w` bits, but at least one, that hold `n`. -/
def places (w n : Nat) : Nat := n.log2 / w + 1

/-- 8.1.3.5: the last `k` digits of `n` in base 256. -/
def base256 (k n : Nat) : Bytes := (List.range k).reverse.map fun i => .ofNat 8 (n / 256 ^ i)

/-- 8.1.2.4.2, 8.19.2: the digits of `n` in base 128, with bit 8 set in all but the last. -/
def base128 (n : Nat) : Bytes :=
  (List.range (places 7 n)).reverse.map fun i => .ofNat 8 (128 * min i 1 + n / 128 ^ i % 128)

/-- 8.1.2. -/
def identifier (t : Tag) (f : Form) : Bytes :=
  .ofNat 8 (64 * t.class.code + 32 * f.code + min t.number 31) :: if t.number ≤ 30 then [] else base128 t.number

/-- 10.1: there is no definite form for `256^126` octets or more. -/
def length (n : Nat) : Option Bytes :=
  if n ≤ 127 then some [.ofNat 8 n]
  else if places 8 n ≤ 126 then some (.ofNat 8 (128 + places 8 n) :: base256 (places 8 n) n)
  else none

/-- 8.1.1. -/
def Encoding.octets (e : Encoding) : Option Bytes :=
  (length e.contents.length).map (identifier e.tag e.form ++ · ++ e.contents)

def series (es : List Encoding) : Option Bytes := (es.mapM Encoding.octets).map (·.flatten)

/-- 8.3: `z` modulo `256^k`, for the least `k` with `-256^k ≤ 2 z < 256^k`. -/
def integerContents (z : Int) : Bytes :=
  let k := places 8 (2 * (max z (-z - 1)).toNat)
  base256 k (z % 256 ^ k).toNat

/-- 8.6.2. -/
def bitContents (v : Bits) : Bytes :=
  let n := ceilDiv v.length 8
  have := le_ceilDiv_mul v.length 8
  .ofNat 8 (8 * n - v.length) :: bytesOfBitsMsb (n := n) (first _ (v ++ zeros 7) (by simp [n, ceilDiv]; omega))

/-- 11.2.2: the bits up to the last that is one. -/
def trimmed (v : Nat) : Bits := if v = 0 then [] else (List.range (v.log2 + 1)).map v.testBit

/-- 11.6: the images of the members in the order of 6.3, if each has an image. -/
def Bag.sorted {α : Type} (f : α → Option Bytes) : Bag α → Option (List Bytes) :=
  Quotient.lift (fun l => if l.all (f · |>.isSome) then some ((l.filterMap f).mergeSort (· ≤ ·)) else none)
    fun a b (h : a.Perm b) => by
      have sorted (l : List Bytes) := List.pairwise_mergeSort (le := (· ≤ ·))
        (fun a b c => by simpa using List.le_trans) (fun a b => by simpa using List.le_total a b) l
      rw [h.all_eq, List.Perm.eq_of_pairwise (fun a b _ _ => by simpa using List.le_antisymm) (sorted _) (sorted _)
        ((List.mergeSort_perm ..).trans ((h.filterMap f).trans (List.mergeSort_perm ..).symm))]

/-- 8.1.1: the parts of an encoding in the definite form, read where they would be, and what follows them. -/
def parts : Bytes → Option (Encoding × Bytes)
  | [] => none
  | leading :: x =>
    let k := if bits 5 1 leading = 31 then (x.takeWhile (bits 8 8 · = 1)).length + 1 else 0
    match x.drop k with
    | [] => none
    | initial :: y =>
      let m := bits 8 8 initial * bits 7 1 initial
      let n := if m = 0 then bits 7 1 initial else number 8 (y.take m)
      let c := [Class.universal, .application, .contextSpecific, .private][bits 8 7 leading]'(by simp [bits]; omega)
      some (⟨⟨c, if k = 0 then bits 5 1 leading else number 7 (x.take k)⟩,
        if bits 6 6 leading = 0 then .primitive else .constructed, (y.drop m).take n⟩, y.drop (m + n))

/-- 8.1.1: the encoding at the start of `x`, and what follows it. -/
def next (x : Bytes) : Option (Encoding × Bytes) :=
  (parts x).filter fun (e, rest) => e.octets.map (· ++ rest) = some x

theorem next_lt {x e rest} (h : next x = some (e, rest)) : e.contents.length + rest.length < x.length := by
  obtain ⟨l, -, rfl⟩ : ∃ l, _ ∧ _ := by simpa [Encoding.octets] using (Option.filter_eq_some_iff.1 h).2
  simp [identifier]; omega

/-- 3.2: the encodings in a series. -/
def split (x : Bytes) : Option (List Encoding) :=
  match _h : next x with
  | none => if x = [] then some [] else none
  | some (e, rest) => (split rest).map (e :: ·)
termination_by x.length
decreasing_by have := next_lt _h; omega

/-- 8.19.2: the subidentifiers in `x`, where `n` is the part of the first that has been read. -/
def subidentifiers (n : Nat) : Bytes → List Nat
  | [] => []
  | o :: x =>
    if bits 8 8 o = 1 then subidentifiers (128 * n + bits 7 1 o) x else (128 * n + bits 7 1 o) :: subidentifiers 0 x

/-- 8.6.2: the bits that the initial octet leaves in use. -/
def usedBits : Bytes → Bits
  | [] => []
  | initial :: s => (bitsOfBytesMsb s).take (8 * s.length - initial.toNat)

/-- 8.15: contents are right if the value that is read from them gives them again. -/
def typed (e : Encoding) : Bool :=
  let n := e.tag.number
  let c := e.contents
  e.tag.class = .universal → n ≠ 0 ∧
    (n = 1 → c = [0] ∨ c = [0xff]) ∧
    (n = 2 ∨ n = 10 → integerContents (signed c) = c) ∧
    (n = 3 → bitContents (usedBits c) = c) ∧
    (n = 5 → c = []) ∧
    (n = 6 → c ≠ [] ∧ (subidentifiers 0 c).flatMap base128 = c) ∧
    (n = 16 ∨ n = 17 → e.form = .constructed) ∧
    (n ∈ [1, 2, 3, 5, 6, 10] ∨ IsString n → e.form = .primitive)

/-- 8.15: `x` is a series of nested encodings. -/
def nested (x : Bytes) : Bool :=
  match _h : next x with
  | none => x = []
  | some (e, rest) => typed e && (e.form = .primitive || nested e.contents) && nested rest
termination_by x.length
decreasing_by all_goals have := next_lt _h; omega

mutual
/-- 10, 11: the one encoding that is left. -/
def Ty.write : {α : Type} → Ty α → α → Option Encoding
  | _, .boolean, v => some ⟨universal 1, .primitive, [if v then 0xff else 0]⟩
  | _, .integer, v => some ⟨universal 2, .primitive, integerContents v⟩
  | _, .bitString, v => some ⟨universal 3, .primitive, bitContents v⟩
  | _, .namedBits, v => some ⟨universal 3, .primitive, bitContents (trimmed v)⟩
  | _, .octetString, v => some ⟨universal 4, .primitive, v⟩
  | _, .null, _ => some ⟨universal 5, .primitive, []⟩
  | _, .objectIdentifier, v => some ⟨universal 6, .primitive, v.subidentifiers.flatMap base128⟩
  | _, .sequence C, v => ((C.write v).bind series).map (⟨universal 16, .constructed, ·⟩)
  | _, .sequenceOf T, v => ((v.mapM T.write).bind series).map (⟨universal 16, .constructed, ·⟩)
  | _, .set C, v => ((C.write v).bind fun es => series (es.mergeSort (·.tag.le ·.tag))).map
      (⟨universal 17, .constructed, ·⟩)
  | _, .setOf T, v => (v.sorted fun a => (T.write a).bind (·.octets)).map (⟨universal 17, .constructed, ·.flatten⟩)
  | _, .choice T _, .inl v => T.write v
  | _, .choice _ T, .inr v => T.write v
  | _, .explicit t T, v => ((T.write v).bind (·.octets)).map (⟨t, .constructed, ·⟩)
  | _, .implicit t T, v => (T.write v).map ({· with tag := t})
  | _, .any, v => if typed v && (v.form = .primitive || nested v.contents) then some v else none
  | _, .containing _ T, v => ((T.write v).bind (·.octets)).map (⟨universal 4, .primitive, ·⟩)
  | _, .via T f _ _, v => T.write (f v)

def Components.write : {α : Type} → Components α → α → Option (List Encoding)
  | _, .nil, _ => some []
  | _, .required T C, ⟨a, b⟩ => (T.write a).bind fun e => ((C a).write b).map (e :: ·)
  | _, .optional _ C, (none, b) => C.write b
  | _, .optional T C, (some a, b) => (T.write a).bind fun e => (C.write b).map (e :: ·)
  | _, .default T d C _, (a, b) => if a = d then C.write b else (T.write a).bind fun e => (C.write b).map (e :: ·)
end

/-- 12.1. -/
def Ty.encode {α : Type} (T : Ty α) (v : α) : Option Bytes := (T.write v).bind (·.octets)

/-- 8.1.2.1, 8.1.2.6, 8.1.2.7: the tags that an encoding of the type can have. -/
def Ty.tags : {α : Type} → Ty α → Tag → Bool
  | _, .boolean, t => t = universal 1
  | _, .integer, t => t = universal 2
  | _, .bitString, t | _, .namedBits, t => t = universal 3
  | _, .octetString, t | _, .containing .., t => t = universal 4
  | _, .null, t => t = universal 5
  | _, .objectIdentifier, t => t = universal 6
  | _, .sequence _, t | _, .sequenceOf _, t => t = universal 16
  | _, .set _, t | _, .setOf _, t => t = universal 17
  | _, .choice T U, t => T.tags t || U.tags t
  | _, .explicit s _, t | _, .implicit s _, t => t = s
  | _, .any, t => t ≠ universal 0
  | _, .via T .., t => T.tags t

/-- 8.9.2, 8.11.2: the encoding with one of these tags, which in a sequence is the first, and the others. -/
def pick (ordered : Bool) (tags : Tag → Bool) (es : List Encoding) : Option (Encoding × List Encoding) :=
  ((if ordered then es.head?.toList else es).find? (tags ·.tag)).map fun e => (e, es.erase e)

mutual
/-- 1: the only value of which `e` can be the encoding. -/
def Ty.candidate : {α : Type} → Ty α → Encoding → Option α
  | _, .boolean, e => some (e.contents ≠ [0])
  | _, .integer, e => some (signed e.contents)
  | _, .bitString, e => some (usedBits e.contents)
  | _, .namedBits, e => some (natOfBitsLsb (usedBits e.contents))
  | _, .octetString, e => some e.contents
  | _, .null, _ => some ()
  | _, .objectIdentifier, e => match subidentifiers 0 e.contents with
    | [] => none
    | s :: rest => some ⟨min (s / 40) 2, s - min (s / 40) 2 * 40, rest, by omega⟩
  | _, .sequence C, e => (split e.contents).bind (C.candidate true)
  | _, .sequenceOf T, e => (split e.contents).bind (·.mapM T.candidate)
  | _, .set C, e => (split e.contents).bind (C.candidate false)
  | _, .setOf T, e => ((split e.contents).bind (·.mapM T.candidate)).map (Quotient.mk _)
  | _, .choice T U, e => if T.tags e.tag then (T.candidate e).map .inl else (U.candidate e).map .inr
  | _, .explicit _ T, e | _, .containing _ T, e => (next e.contents).bind (T.candidate ·.1)
  | _, .implicit _ T, e => T.candidate e
  | _, .any, e => some e
  | _, .via T _ g _, e => (T.candidate e).bind g

def Components.candidate (ordered : Bool) : {α : Type} → Components α → List Encoding → Option α
  | _, .nil, _ => some ()
  | _, .required T C, es => (pick ordered T.tags es).bind fun (e, es) =>
    (T.candidate e).bind fun a => ((C a).candidate ordered es).map (⟨a, ·⟩)
  | _, .optional T C, es => match pick ordered T.tags es with
    | none => (C.candidate ordered es).map (none, ·)
    | some (e, es) => (T.candidate e).bind fun a => (C.candidate ordered es).map (some a, ·)
  | _, .default T d C _, es => match pick ordered T.tags es with
    | none => (C.candidate ordered es).map (d, ·)
    | some (e, es) => (T.candidate e).bind fun a => (C.candidate ordered es).map (a, ·)
end

/-- 1: the value whose distinguished encoding is `x`. -/
def Ty.decode {α : Type} (T : Ty α) (x : Bytes) : Option α :=
  ((next x).bind (T.candidate ·.1)).filter (T.encode · = some x)

/-! ## 12 Names of the rules -/

/-- 12.2, 12.4. -/
def Rules.name : Rules → Oid
  | basic => {X := 2, Y := 1, rest := [1]}
  | distinguished => {X := 2, Y := 1, rest := [2, 1]}

end Standards.X690Second
