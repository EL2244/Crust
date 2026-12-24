import Run.Value
import Standards.Rfc7664Second

/-! A group is `0 p a b q` for a curve and `1 p q` for residues. The text fixes no functions, so the operations take
SHAKE256 for both, on the input with a one and zeros up to a whole byte, and write numbers in `len(p)` bits. A commit is
the scalar, the number of coordinates and the coordinates. -/
namespace Run.Rfc7664Second
open Standards Standards.Rfc7664Second

def shake (X : Bits) (n : Nat) : Vector Bool n :=
  let padded := X ++ [true] ++ .replicate (7 - X.length % 8) false
  let bytes := (bytesBE (.ofNat (8 * (padded.length / 8)) (natOfBitsMsb padded))).toList
  first n (bitsOfBytesMsb (Rfc8032.SHAKE256 bytes n)) (by simp; omega)

def profile (p : Nat) : Profile 12 :=
  let number (x : Nat) : Bits := bitsMsb (.ofNat (len p) x)
  {H := (shake · 12), KDF := fun n k label => shake (k ++ label) n,
   scalar := number, element := (·.flatMap number), secret := number}

def naturals (x : List Value) : Option (List Nat) := x.mapM fun | .int (.ofNat n) => some n | _ => none

def natural (n : Nat) : Value := .int n

def messages : List Value → Option (List Message)
  | [] => some []
  | .bits c :: rest => (.confirm c :: ·) <$> messages rest
  | .int (.ofNat s) :: .int 0 :: rest => (.commit ⟨s, []⟩ :: ·) <$> messages rest
  | .int (.ofNat s) :: .int 1 :: .int (.ofNat X) :: rest => (.commit ⟨s, [X]⟩ :: ·) <$> messages rest
  | .int (.ofNat s) :: .int 2 :: .int (.ofNat x) :: .int (.ofNat y) :: rest => (.commit ⟨s, [x, y]⟩ :: ·) <$> messages rest
  | _ => none

def message : Message → List Value
  | .commit c => .int c.scalar :: .int c.Element.length :: c.Element.map natural
  | .confirm c => [.bits c]

def draw (q : Nat) (a b : Nat) : Option (Draw q) := if h : _ then some ⟨a, b, h⟩ else none

def inGroup {G : Type} [Add G] [Neg G] [SMul Nat G] (D : Group G) : String → List Value → Option (List Value)
  | "valid", X => do some ((D.valid (← naturals X)).elim [.fail] fun X => (D.coordinates X).map natural)
  | "PE", [.bits a, .bits b, .bits password] =>
    some ((PE D (profile D.p) a b password).elim [.fail] fun X => (D.coordinates X).map natural)
  | "seed", [.bits a, .bits b, .bits password, .int (.ofNat c)] =>
    let base := base (profile D.p) a b password (.ofNat 8 c)
    some [.bits base, .int (seed D (profile D.p) base)]
  | "peer", .bits own :: .bits other :: .bits password :: .int (.ofNat a) :: .int (.ofNat b) :: arriving => do
    let d ← draw D.q a b
    let PE ← PE D (profile D.p) own other password
    if h : _ then
      let (sent, result) := (peer D (profile D.p) own other PE ⟨d, h⟩).run (← messages arriving)
      some (sent.flatMap message ++ match result with
        | none => [natural 0]
        | some (.ok mk) => [Value.bits mk]
        | some (.error e) => [Value.fail, natural (e.ctorIdx + 1)])
    else none
  | _, _ => none

def group (name : String) : Op := (name, fun
  | .int 0 :: .int (.ofNat (p + 1)) :: .int (.ofNat a) :: .int (.ofNat b) :: .int (.ofNat (q + 1)) :: rest =>
    inGroup (ecc {a := .ofNat (p + 1) a, b := .ofNat (p + 1) b, G := (0, 0), n := q + 1, h := 1} rfl) name rest
  | .int 1 :: .int (.ofNat (p + 1)) :: .int (.ofNat (q + 1)) :: rest => inGroup (ffc (p + 1) (q + 1)) name rest
  | _ => none)

/-- Draws repeat the list that is given. -/
def ops : List Op := ["valid", "PE", "seed", "peer"].map group ++ [
  ("order", fun | [.bits a, .bits b] => some [.bits (Rfc7664Second.min a b), .bits (Rfc7664Second.max a b)] | _ => none),
  ("len", fun | [.int (.ofNat p)] => some [.int (len p)] | _ => none),
  ("lsb", fun | [.bits a] => some [.int (lsb a)] | _ => none),
  ("lgr", fun | [.int (.ofNat a), .int (.ofNat (p + 1))] => some [.int (lgr (GF.ofNat (p + 1) a))] | _ => none),
  ("labels", fun | [] => some [.bits (profile 0).hunting, .bits (profile 0).derivation] | _ => none),
  ("symbol", fun
    | .int (.ofNat (p + 1)) :: .int s :: random => do
      let random ← naturals random
      some [.int (← withSymbol (p + 1) s fun i => random.getD (i % random.length) 0).val]
    | _ => none),
  ("blinded", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat qr), .int (.ofNat qnr), .int (.ofNat val), .int (.ofNat random)] =>
      some [.bits [is_quadratic_residue (GF.ofNat (p + 1) qr) (.ofNat _ qnr) (.ofNat _ val) random]]
    | _ => none),
  ("keep", fun
    | [.int (.ofNat q), .int (.ofNat a), .int (.ofNat b), .int (.ofNat c), .int (.ofNat d)] =>
      match draw q a b, draw q c d with
      | some x, some y => (keep fun i => if i % 2 = 0 then x else y).map fun k => [.int k.val.private, .int k.val.scalar]
      | _, _ => some [.fail]
    | _ => none)]

end Run.Rfc7664Second
