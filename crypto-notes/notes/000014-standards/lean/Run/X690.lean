import Run.Value
import Standards.X690.Requirements

/-! A value is written as its identifier octet followed by an integer, bits, bytes, nothing, or the number of
components and the components. -/
namespace Run.X690
open Standards Standards.X690

partial def write (v : X690.Value) : List Value := .int v.identifier.toNat :: match v with
  | .boolean b => [.int b.toNat]
  | .integer i => [.int i]
  | .bitString x => [.bits x]
  | .octetString x | .string _ x | .primitive _ x => [.bytes x]
  | .null => []
  | .oid l => .int l.length :: l.map fun n : Nat => .int n
  | .sequence l | .set l | .constructed _ l => .int l.length :: l.flatMap write

partial def parse : List Value → Option (X690.Value × List Value)
  | .int 1 :: .int b :: r => some (.boolean (b = 1), r)
  | .int 2 :: .int i :: r => some (.integer i, r)
  | .int 3 :: .bits x :: r => some (.bitString x, r)
  | .int 4 :: .bytes x :: r => some (.octetString x, r)
  | .int 5 :: r => some (.null, r)
  | .int 6 :: .int (.ofNat n) :: r => do
    some (.oid (← (r.take n).mapM fun | .int (.ofNat x) => some x | _ => none), r.drop n)
  | .int (.ofNat (t + 128)) :: .bytes x :: r => some (.primitive (.ofNat 31 t) x, r)
  | .int (.ofNat t) :: .bytes x :: r => if h : _ then some (.string ⟨.ofNat 31 t, h⟩ x, r) else none
  | .int (.ofNat t) :: .int (.ofNat n) :: r => do
    let (l, r) ← (List.range n).foldlM (fun (l, r) _ => do let (v, r) ← parse r; some (l ++ [v], r)) ([], r)
    some (if t = 48 then .sequence l else if t = 49 then .set l else .constructed (.ofNat 31 (t - 160)) l, r)
  | _ => none

/-- A type with a default: a sequence of the component `[1] INTEGER DEFAULT 7` between two nulls. -/
instance : Syntax Int where
  value i := .sequence (.null :: withDefault 1 (.integer 7) (.integer i) ++ [.tagged 2 .null])
  guess | .sequence l => if let .integer i := orDefault 1 (.integer 7) l.reverse then some i else none | _ => none

instance (ℓ x) : Decidable (PermittedSeconds ℓ x) := by unfold PermittedSeconds; infer_instance
instance (x) : Decidable (PermittedFraction x) := by cases x <;> unfold PermittedFraction <;> infer_instance
instance (x) : Decidable (PermittedGeneralizedTime x) := by unfold PermittedGeneralizedTime; infer_instance
instance (x) : Decidable (PermittedUTCTime x) := by unfold PermittedUTCTime; infer_instance

def ops : List Op := [
  ("der-generalized-time", fun | [.bytes x] => some [.bits [PermittedGeneralizedTime x]] | _ => none),
  ("der-utc-time", fun | [.bytes x] => some [.bits [PermittedUTCTime x]] | _ => none),
  ("der-encode", fun args => do
    let (v, []) ← parse args | none
    some [v.encode.elim .fail .bytes]),
  ("der-decode", fun | [.bytes x] => some ((X690.Value.decode x).elim [.fail] write) | _ => none),
  ("der-implicit", fun
    | .int (.ofNat n) :: args => do
      let (v, []) ← parse args | none
      some [(v.implicit (.ofNat 31 n)).encode.elim .fail .bytes]
    | _ => none),
  ("der-retag", fun
    | [.int (.ofNat t), .bytes x] => some ((X690.Value.decode x >>= X690.Value.retag (.ofNat 8 t)).elim [.fail] write)
    | _ => none),
  ("der-equal", fun args => do
    let (v, r) ← parse args
    let (w, []) ← parse r | none
    some [.int (if v = w then 1 else 0)]),
  -- Two nonnegative integers, as in a signature.
  ("der-pair", fun
    | [.bytes x] => match X690.Value.decode x with
      | some (.sequence [.integer (.ofNat r), .integer (.ofNat s)]) => some [.int r, .int s]
      | _ => some [.fail]
    | _ => none),
  ("der-length", fun | [.int (.ofNat L)] => some [(lengthOctets L).elim .fail .bytes] | _ => none),
  ("der-greater", fun | [.bytes x, .bytes y] => some [.int (greater x y).toNat] | _ => none),
  ("der-ordered", fun | [.bytes x, .bytes y] => some [.int (ordered x y).toNat] | _ => none),
  ("der-set-of", fun
    | [.bytes x] => some ((decode x).elim [.fail] fun s : SetOf X690.Value => s.components.flatMap write)
    | _ => none),
  ("der-named", fun
    | [.bits x] => some [(encode (NamedBits.mk x.toArray.toVector)).elim .fail .bytes]
    | [.int (.ofNat n), .bytes x] => some [(decode x).elim .fail fun x : NamedBits n => .bits x.bits]
    | _ => none),
  ("der-sized", fun
    | [.int (.ofNat n), .bytes x] => some [(decode x).elim .fail fun x : Vector Byte n => .bytes x]
    | _ => none),
  ("der-default", fun
    | [.int i] => some [(encode i).elim .fail .bytes]
    | [.bytes x] => some [(decode x).elim .fail .int]
    | _ => none)]

end Run.X690
