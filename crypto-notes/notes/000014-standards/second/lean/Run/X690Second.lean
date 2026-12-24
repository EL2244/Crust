import Run.Value
import Standards.X690Second

/-! `NAME` encodes and `NAME?` decodes. An identifier is given by its components, an encoding by class, number, form
and contents, a string by its octets, and a Boolean as 0 or 1. -/
namespace Run.X690Second
open Standards Standards.X690Second

def codec {α : Type} (name : String) (T : Ty α) (read : List Value → Option α) (print : α → List Value) : List Op :=
  [(name, fun v => do some [(T.encode (← read v)).elim .fail .bytes]),
   (name ++ "?", fun | [.bytes x] => some ((T.decode x).elim [.fail] print) | _ => none)]

def nat? : Value → Option Nat | .int (.ofNat n) => some n | _ => none
def int? : List Value → Option Int | [.int z] => some z | _ => none
def bytes? : List Value → Option Bytes | [.bytes x] => some x | _ => none
def bool (b : Bool) : Value := .int b.toNat
def nth {α : Type} (l : List α) (i : Value) : Option α := do l[← nat? i]?

def oid? (v : List Value) : Option Oid := do
  let X :: Y :: rest ← v.mapM nat? | none
  if h : _ then some ⟨X, Y, rest, h⟩ else none
def oid (o : Oid) : List Value := (o.X :: o.Y :: o.rest).map fun n : Nat => .int n

def tag? (c n : Value) : Option Tag := do
  some ⟨← nth [.universal, .application, .contextSpecific, .private] c, ← nat? n⟩
def encoding? : List Value → Option Encoding
  | [c, n, f, .bytes x] => do some ⟨← tag? c n, ← nth [.primitive, .constructed] f, x⟩
  | _ => none
def encoding (e : Encoding) : List Value :=
  [.int e.tag.class.code, .int e.tag.number, .int e.form.code, .bytes e.contents]

def visible := Ty.characterString 26
def Type2 := Ty.implicit (application 3) visible
def Type3 := Ty.explicit (context 2) Type2

/-- The types of Annex A. -/
def Name := Ty.implicit (application 1) (.sequence (.required visible fun _ => .required visible fun _ =>
  .required visible fun _ => .nil))
def Child := Ty.set (.required Name fun _ => .required (.explicit (context 0) Type2) fun _ => .nil)
def Record := Ty.implicit (application 0) (.set (.required Name fun _ =>
  .required (.explicit (context 0) visible) fun _ => .required (.implicit (application 2) .integer) fun _ =>
  .required (.explicit (context 1) Type2) fun _ => .required (.explicit (context 2) Name) fun _ =>
  .optional (.implicit (context 3) (.sequenceOf Child)) .nil))

def ops : List Op := List.flatten [[
  ("identifier", fun
    | [c, n, f] => do some [.bytes (identifier (← tag? c n) (← nth [.primitive, .constructed] f))]
    | _ => none),
  ("length", fun | [n] => do some [(length (← nat? n)).elim .fail .bytes] | _ => none),
  ("next", fun | [.bytes x] => some ((next x).elim [.fail] fun (e, rest) => encoding e ++ [.bytes rest]) | _ => none),
  ("split", fun | [.bytes x] => some ((split x).elim [.fail] (·.flatMap encoding)) | _ => none),
  ("rules", fun | [] => some (oid Rules.basic.name ++ oid Rules.distinguished.name) | _ => none),
  -- The number of the employee and the number of children.
  ("record", fun
    | [.bytes x] => some ((Record.decode x).elim [.fail] fun v =>
      [.int v.2.2.1, .int (v.2.2.2.2.2.1.elim 0 (·.length) : Nat)])
    | _ => none)],
  codec "boolean" Ty.boolean (fun | [b] => nth [false, true] b | _ => none) ([bool ·]),
  codec "integer" Ty.integer int? ([.int ·]),
  codec "enumerated" Ty.enumerated int? ([.int ·]),
  codec "bits" Ty.bitString (fun | [.bits b] => some b | _ => none) ([.bits ·]),
  codec "named" Ty.namedBits (fun | [n] => nat? n | _ => none) ([.int ·]),
  codec "octets" Ty.octetString bytes? ([.bytes ·]),
  codec "null" Ty.null (fun _ => some ()) (fun _ => []),
  codec "oid" Ty.objectIdentifier oid? oid,
  codec "any" Ty.any encoding? encoding,
  codec "smith" (Ty.pair (.characterString 22) .boolean)
    (fun | [.bytes x, b] => do some (x, ← nth [false, true] b) | _ => none) (fun v => [.bytes v.1, bool v.2]),
  codec "type1" visible bytes? ([.bytes ·]), codec "type2" Type2 bytes? ([.bytes ·]),
  codec "type3" Type3 bytes? ([.bytes ·]),
  codec "type4" (Ty.implicit (application 7) Type3) bytes? ([.bytes ·]),
  codec "type5" (Ty.implicit (context 2) Type2) bytes? ([.bytes ·]),
  codec "integers" (Ty.sequenceOf .integer) (·.mapM (int? [·])) (·.map .int),
  codec "bag" (Ty.setOf .octetString) (fun v => Quotient.mk _ <$> v.mapM (bytes? [·]))
    (fun b => (b.sorted some).elim [] (·.map .bytes)),
  -- SET { a [3] INTEGER, b CHOICE { c [1] INTEGER, d [5] INTEGER }, e BOOLEAN DEFAULT FALSE }
  codec "set" (Ty.set (.required (.implicit (context 3) .integer) fun _ =>
      .required (.choice (.implicit (context 1) .integer) (.implicit (context 5) .integer)) fun _ =>
      .default .boolean false .nil))
    (fun | [.int a, i, .int b, e] => do some ⟨a, ← nth [.inl b, .inr b] i, ← nth [false, true] e, ()⟩ | _ => none)
    (fun v => [.int v.1, bool v.2.1.isRight, .int (v.2.1.elim id id), bool v.2.2.1]),
  -- SEQUENCE { a INTEGER DEFAULT 20, b [0] EXPLICIT NULL OPTIONAL, c OCTET STRING (CONTAINING INTEGER) }
  codec "default" (Ty.sequence (.default .integer 20 (.optional (.explicit (context 0) .null)
      (.required (.containing false .integer) fun _ => .nil))))
    (fun | [.int a, b, .int c] => do some (a, ← nth [none, some ()] b, ⟨c, ()⟩) | _ => none)
    (fun v => [.int v.1, bool v.2.1.isSome, .int v.2.2.1]),
  codec "four" (Ty.octetString.sized 4) (fun v => do vector? 4 (← bytes? v)) ([.bytes ·])]

end Run.X690Second
