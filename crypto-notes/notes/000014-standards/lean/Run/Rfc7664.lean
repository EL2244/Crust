import Run.Domain
import Standards.Fips180.Fast
import Standards.Fips202.Fast
import Standards.Rfc2104
import Standards.Rfc7664
import Standards.Sp800186

/-! `H` is SHAKE128 with `x` bits of output, and `KDF-n(k, label)` is `n` bits of SHAKE256 of `label | k | n`, with `n` in 16 bits. They apply to
the number 1 followed by the bits, in big-endian bytes. A number is encoded in 16 bits more than `p` has, after a bit
that tells its role. A group is written `0 p a b G q` or `1 p G q`. -/
namespace Run.Rfc7664
open Standards Standards.Rfc7664 Run.Domain

def shake (F : Bits → (d : Nat) → Vector Bool d) (s : Bits) (n : Nat) : Vector Bool n :=
  let l := s.length / 8 + 1
  let input := bytesBE (n := l) (.ofNat _ (natOfBitsMsb (true :: s)))
  have := le_ceilDiv_mul n 8
  first n (bitsOfBytesMsb (bytesOfBitsLsb (F (bitsOfBytesLsb input) (8 * ceilDiv n 8))))

def ascii (s : String) : Bits := bitsOfBytesMsb (s.toList.map fun c => .ofNat 8 c.toNat)

def functions : Reader Functions := do
  let x ← nat
  pure ⟨x, (shake Fips202.SHAKE128 · x), fun n k label => shake Fips202.SHAKE256 (ascii label ++ k ++ bitsMsb (BitVec.ofNat 16 n)) n⟩

def hmac (key message : Bits) : Nat :=
  let octets (s : Bits) : Bytes := bytesBE (n := s.length / 8) (.ofNat _ (natOfBitsMsb s))
  if h : _ then natOfBytesBE (Rfc2104.HMAC Fips180.SHA256.bytes (octets key) (octets message) h) else 0

/-- The functions of SAE in IEEE 802.11 for a prime of 256 bits. `H` is HMAC under the two addresses. SAE takes the
value of its KDF as the seed, so `KDF` gives one less. -/
def sae (p : Nat) : Functions where
  x := 256
  H s := bitsMsb (.ofNat 256 (hmac (s.take 96) (s.drop 96)))
  KDF n k label := bitsMsb (.ofNat n (hmac k
    (bitsOfBytesMsb [1, 0] ++ ascii label ++ bitsMsb (BitVec.ofNat 256 p) ++ bitsOfBytesMsb [0, 1]) - 1))

def text : Reader String := do pure (String.ofList ((← bytes).map fun b => Char.ofNat b.toNat))
def rest : Reader (List Nat) := fun args => do
  pure (← args.mapM fun | .int (.ofNat x) => some x | _ => none, [])

/-- A group with the means to read and write its elements. -/
structure Written extends Group where
  read : Reader Element
  readNumbers : Reader Numbers
  write : Numbers → List Value
  encode : Numbers → Bits

def number (p n : Nat) : Bits := bitsMsb (BitVec.ofNat (len p + 16) n)

def ecc (p : Nat) [NeZero p] : Reader (Domain (.prime p)) := do
  let (E, x, y) := (← curve (.prime p), ← elem _, ← elem _)
  let (q + 1) ← nat | failure
  pure { E with G := (x, y), n := q + 1, h := 1 }

def ffc (p : Nat) : Reader (FFCDomain p) := do
  let G ← GF.ofNat? p (← nat)
  let (q + 1) ← nat | failure
  pure { G, q := q + 1 }

def group (name : String) (f : Written → Reader (List Value)) : Op := op name do
  let kind ← nat
  let (p + 1) ← nat | failure
  if kind = 0 then
    let D ← ecc (p + 1)
    if h : D.h = 1 then
      f { ECC D h with
        read := point _, readNumbers := pair, write := showPair
        encode := fun P => P.elim [] fun (x, y) => number (p + 1) x ++ number (p + 1) y }
    else failure
  else
    let D ← ffc (p + 1)
    f { FFC D with
      read := do GF.ofNat? _ (← nat)
      readNumbers := nat, write := fun (x : Nat) => [.int x], encode := number (p + 1) }

def Written.encodings (G : Written) : Encodings G.toGroup :=
  ⟨(false :: number G.p ·), (true :: number G.p ·), G.encode⟩
def Written.show (G : Written) (X : G.Element) : List Value := G.write (G.numbers X)
def range (q : Nat) : Reader (Range q) := do
  let n ← nat
  if h : _ then pure ⟨n, h⟩ else failure
def commitOf (G : Written) : Reader (Commit G.toGroup) := do pure ⟨← nat, ← G.readNumbers⟩
def orFail (n : Option Nat) : Value := n.elim .fail fun n => .int n

instance (label) : Decidable (RecommendedLabel label) := by unfold RecommendedLabel; infer_instance
instance (p subkey) : Decidable (RecommendedSubkey p subkey) := by unfold RecommendedSubkey; infer_instance
instance (k) : Decidable (RecommendedK k) := by unfold RecommendedK; infer_instance

def ops : List Op := [
  op "len" do
    let n ← nat
    pure [.int (len n), truth (lsb n)],
  op "lsb" do pure [truth (lsbBits (← bits))],
  op "lgr" do
    let (a, b + 1) := (← nat, ← nat) | failure
    pure [.int (lgr a (b + 1))],
  op "min-max" do
    let (a, b) := (← bits, ← bits)
    pure [.bits (Rfc7664.min a b), .bits (Rfc7664.max a b)],
  group "group" fun G => do
    let (X, Y, x) := (← G.read, ← G.read, ← nat)
    pure ([.int G.p, .int G.q, orFail (G.F X)] ++
      [G.scalar_op x X, G.element_op X Y, G.inverse X, G.iterated X x].flatMap G.show),
  group "validate" fun G => do
    pure ((G.validate (← G.readNumbers)).elim [.bits []] G.show),
  op "cofactor" do
    let ⟨Fq.prime _, D⟩ ← domain | failure
    pure [if h : _ then .int (ECC D h).q else .fail],
  op "labels" do pure [.bits (ascii huntingLabel), .bits (ascii huntingLabelFigures)],
  op "seed" do
    let (f, Alice, Bob, password, label, counter) := (← functions, ← bits, ← bits, ← bits, ← text, ← nat)
    let (p + 2) ← nat | failure
    have : NeZero (p + 2 - 1) := ⟨by omega⟩
    let base := base f Alice Bob password counter
    pure [.bits base, .int (seed f label (p + 2) base)],
  -- The output of KDF is given.
  op "reduce" do
    let (temp, p + 2) := (bitsOfBytesMsb (← bytes), ← nat) | failure
    have : NeZero (p + 2 - 1) := ⟨by omega⟩
    pure [.int (seed ⟨0, fun _ => #v[], fun _ _ _ => .ofFn (temp[·.val]!)⟩ "" (p + 2) [])],
  op "recommendedK" do pure [.int recommendedK],
  op "RecommendedK" do pure [truth (RecommendedK (← nat))],
  op "RecommendedLabel" do pure [truth (RecommendedLabel (← text))],
  op "RecommendedSubkey" do
    let (p, subkey) := (← nat, ← bits)
    pure [truth (RecommendedSubkey p subkey)],
  op "PermittedSenderId" do
    let (Alice, Bob, fromAlice, sender_id) := (← bits, ← bits, ← flag, ← bits)
    pure [truth (@decide (PermittedSenderId Alice Bob fromAlice sender_id) (by unfold PermittedSenderId; infer_instance))],
  op "ECC-PE" do
    let (f, Alice, Bob, password, label, k, sign) := (← functions, ← bits, ← bits, ← bits, ← text, ← nat, ← flag)
    let (p + 2) ← nat | failure
    have : NeZero (p + 2 - 1) := ⟨by omega⟩
    let sqrt (x : GF (p + 2)) := (Sp800186.sqrt x).elim 0 fun y => if sign then -y else y
    let (x, y) ← ECC.PE f Alice Bob password label sqrt (← ecc (p + 2)) k
    pure [.int x.val, .int y.val],
  op "ECC-PE-SAE" do
    let (Alice, Bob, password, label, k) := (← bits, ← bits, ← bits, ← text, ← nat)
    let (p + 2) ← nat | failure
    have : NeZero (p + 2 - 1) := ⟨by omega⟩
    let sqrt (x : GF (p + 2)) := (Sp800186.sqrt x).elim 0 id
    let (x, y) ← ECC.PE (sae (p + 2)) Alice Bob password label sqrt (← ecc (p + 2)) k
    pure [.int x.val, .int y.val],
  op "FFC-PE" do
    let (f, Alice, Bob, password, label, k) := (← functions, ← bits, ← bits, ← bits, ← text, ← nat)
    let (p + 2) ← nat | failure
    have : NeZero (p + 2 - 1) := ⟨by omega⟩
    pure [.int (← FFC.PE f Alice Bob password label (← ffc (p + 2)) k).val],
  op "qr" do
    let (p + 1, random) := (← nat, ← rest) | failure
    pure [.int (← qr (p + 1) (random[·]!)), .int (← qnr (p + 1) (random[·]!))],
  op "is_quadratic_residue" do
    let (val, p + 2) := (← nat, ← nat) | failure
    have : NeZero (p + 2 - 1) := ⟨by omega⟩
    pure [truth (is_quadratic_residue val (p + 2) (← nat) (← nat) (← nat))],
  op "range" do
    let (q, n) := (← nat, ← nat)
    pure [if h : _ then .int (⟨n, h⟩ : Range q).val else .fail],
  group "commit" fun G => do
    let (PE, n) := (← G.read, ← nat)
    let first :: others ← (List.range n).mapM fun _ => do pure (← range G.q, ← range G.q) | failure
    let (private', c) ← commit G.toGroup PE fun i => (first :: others).getD i first
    pure (.int private'.val :: .int c.scalar :: G.write c.Element),
  group "sharedSecret" fun G => do
    pure [orFail (sharedSecret G.toGroup (← G.read) (← range G.q) (← commitOf G) (← commitOf G))],
  group "subkeys" fun G => do
    let f ← functions
    let (kck, mk) := subkeys f G.encodings (← nat)
    pure [.bits kck, .bits mk],
  group "confirm" fun G => do
    let f ← functions
    pure [.bits (confirm f G.encodings (← bits) (← commitOf G) (← commitOf G) (← bits))],
  group "accept" fun G => do
    let f ← functions
    pure [(accept f G.encodings (← nat) (← commitOf G) (← commitOf G) (← bits) (← bits)).elim .fail (.bits ·.toList)]]

end Run.Rfc7664
