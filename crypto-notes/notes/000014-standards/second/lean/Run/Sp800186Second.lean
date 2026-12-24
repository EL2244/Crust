import Run.Curve
import Standards.Fips180.Fast
import Standards.Sp800186Second

/-! An element of GF(2^m) is given as the number that its bit string denotes, in either basis. A polynomial basis
is given as `m r`, and a normal basis as `m T u`. The point at infinity is written `fail` and REJECT `b0`. Each name
begins with `second.`. -/
namespace Run.Sp800186Second
open Standards Standards.Sp800186Second Run.Field Run.Curve

def nats (args : List Value) : Option (List Nat) := args.mapM fun | .int (.ofNat x) => some x | _ => none

/-- The Miller-Rabin test to twelve bases, which is exact below 2^64. -/
def prime (n : Nat) : Bool :=
  if h : n < 2 then false else
    have : NeZero n := ⟨by omega⟩
    let (q, s) := factorTwos (n - 1)
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].all fun a => a % n = 0 && a = n || a % n ≠ 0 &&
      let x := GF.ofNat n a ^ q
      x = 1 || (List.range s).any fun i => x ^ 2 ^ i = -1

/-- Rabin's test for a prime degree, and otherwise a search for a factor. -/
def irreducible (f : Nat) : Bool :=
  let m := f.log2
  if prime m then
    let x : PolyBasis (.ofNat m f) := BitVec.ofNat m 2
    f % 2 = 1 && (List.range (m + 1)).countP f.testBit % 2 = 1 && Nat.repeat (fun y => y * y) m x = x
  else (List.range (m / 2)).all fun d => (List.range (2 ^ (d + 1))).all fun g =>
    (List.range (m - d)).foldr (fun i c => if c.testBit (d + 1 + i) then c ^^^ (2 ^ (d + 1) + g) <<< i else c) f ≠ 0

variable {m : Nat} {α : Type}

def poly {r : BitVec m} (x : PolyBasis r) : Value := .int (binaryToInteger x)
def number (x : Vector Bool m) : Value := .int (natOfBitsMsb x)
def normal {B : NormalBasis m} (x : B.Element) : Value := number x
def pointWith (f : α → Value) (P : Option (α × α)) : List Value := P.elim [.fail] fun P => [f P.1, f P.2]
def accepted (f : α → List Value) (P : Option α) : List Value := P.elim [.bits [0]] f
def readNormal (B : NormalBasis m) (x : Nat) : Option B.Element :=
  if h : x < 2 ^ m then some (.hex x h) else none
def raw : List Value → Option (Option (Int × Int))
  | [.fail] => some none
  | [.int x, .int y] => some (some (x, y))
  | _ => none
def rawNat (Q : List Value) : Option (Option (Nat × Nat)) := (raw Q).map (·.map fun (x, y) => (x.toNat, y.toNat))

/-- An operation on `n` elements in a polynomial basis, and further arguments. -/
def polyOp (name : String) (n : Nat) (f : {m : Nat} → [NeZero m] → {r : BitVec m} → m % 2 = 1 →
    Vector (PolyBasis r) n → List Value → Option (List Value)) : Op :=
  (name, fun
    | .int (.ofNat (m + 1)) :: .int (.ofNat r) :: args => do
      let xs ← (← nats (args.take n)).mapM (PolyBasis.read (.ofNat (m + 1) r))
      if h : _ then f h (← vector? n xs) (args.drop n) else none
    | _ => none)

def normalOp (name : String) (n : Nat) (f : {m : Nat} → [NeZero m] → {B : NormalBasis m} →
    Vector B.Element n → List Value → Option (List Value)) : Op :=
  (name, fun
    | .int (.ofNat (m + 1)) :: .int (.ofNat T) :: .int (.ofNat u) :: args => do
      if h : _ ∧ _ then
        let B : NormalBasis (m + 1) := ⟨T, u, h.1, h.2⟩
        f (B := B) (← vector? n (← (← nats (args.take n)).mapM (readNormal B))) (args.drop n)
      else none
    | _ => none)

def primeOp (name : String) (n : Nat) (f : {p : Nat} → [NeZero p] → Vector (GF p) n → List Value → Option (List Value)) :
    Op :=
  (name, fun
    | .int (.ofNat (p + 1)) :: args => do
      f (← vector? n (← (← nats (args.take n)).mapM (GF.ofNat? (p + 1)))) (args.drop n)
    | _ => none)

def group {F : Type} [Add F] [Sub F] [Mul F] [Div F] [Pow F Nat] [DecidableEq F] [OfNat F 0] (out : F → Value)
    (x : Vector F 6) : List Value → Option (List Value)
  | [.int (.ofNat k)] =>
    let E : BinaryCurve F := ⟨x[0], x[1]⟩
    let (P, Q) := (some (x[2], x[3]), some (x[4], x[5]))
    some ([E.add P Q, E.add P P, E.add P (BinaryCurve.neg P), E.add P none, E.add none Q, BinaryCurve.neg P,
      BinaryCurve.neg none, E.mul k P].flatMap (pointWith out) ++
      [@truth (E.OnCurve (some (x[2], x[3]))) (by unfold BinaryCurve.OnCurve; infer_instance),
       @truth E.IsCurve (by unfold BinaryCurve.IsCurve; infer_instance)])
  | _ => none

def binaryCurve [NeZero m] {r : BitVec m} {B : NormalBasis m} (name : String) (D : BinaryDomain r B)
    (Γ : B.Element) (Δ : PolyBasis r) : List Op := [
  (name, fun
    | [] => some ([.int m, .int (2 ^ m + r.toNat), .int B.T, .int D.h, .int D.n, .int D.tr, poly D.polynomial.a,
        poly D.polynomial.b] ++ pointWith poly (some D.G) ++ [.int (trace (2 ^ m) (D.h * D.n))])
    | _ => none),
  (name ++ "-mul", fun | [.int (.ofNat k)] => some (pointWith poly (D.polynomial.mul k D.G)) | _ => none),
  (name ++ "-partial", fun Q => do
    accepted (pointWith poly ∘ some) (partialBinary (PolyBasis.read r) D.polynomial (← rawNat Q))),
  (name ++ "-full", fun Q => do
    accepted (pointWith poly ∘ some) (fullBinary (PolyBasis.read r) D.polynomial D.n (← rawNat Q))),
  -- The parameters in the normal basis, converted, and whether the base point is on the curve there.
  (name ++ "-normal", fun
    | [] => some ([D.normal.a, D.normal.b, D.normalG.1, D.normalG.2].map (poly ∘ normalToPolynomial Δ) ++
        accepted (fun _ => [.bits [1]]) (partialBinary B.read D.normal (some (D.normalG.1.toList, D.normalG.2.toList))))
    | _ => none),
  -- Whether the base point in the polynomial basis converts to the one in the normal basis.
  (name ++ "-polynomial", fun | [] => some [truth (polynomialToNormal Γ D.G.1 = D.normalG.1)] | _ => none),
  (name ++ "-seed", fun
    | [] => some [D.Seed.elim .fail fun s => .bits [verifyBinary Fips180.SHA1.bytes B D.normal.b s]]
    | _ => none)]

def domain {C : Type → Type} {p : Nat} (name : String) (D : Domain C p) (f : C (GF p) → List (GF p))
    (check : Int × Int → Option (GF p × GF p)) : List Op := [
  (name, fun
    | [] => some ([.int p, .int D.h, .int D.n, .int D.tr] ++ (f D.curve).map elem ++ pair D.G ++
        [.int (trace p (D.h * D.n)), .int (twistCard p D.tr)])
    | _ => none),
  (name ++ "-full", fun | [.int x, .int y] => some (accepted pair (check (x, y))) | _ => none)]

def affine (p : Nat) : List Value → Option (Option (GF p × GF p))
  | [.fail] => some none
  | [.int (.ofNat x), .int (.ofNat y)] => do some (some (← GF.ofNat? p x, ← GF.ofNat? p y))
  | _ => none

def map {p : Nat} (name : String) (f : Option (GF p × GF p) → Option (Option (GF p × GF p))) : Op :=
  (name, fun P => do point (← f (← affine p P)))

def reduction (name : String) (p : Nat) (f : (A : Nat) → A < p ^ 2 → Fin p) : Op :=
  (name, fun | [.int (.ofNat A)] => if h : _ then some [.int (f A h).val] else some [.fail] | _ => none)

def hash? : Nat → Option Hash
  | 160 => some Fips180.SHA1.bytes
  | 256 => some Fips180.SHA256.bytes
  | _ => none

def seeds (n : Nat) (xs : List Value) (i : Nat) : RBG n := do
  let .bytes x ← xs[i]? | none
  vector? n x

def square {p : Nat} [NeZero p] (x : GF p) : Decidable (IsSquare x) :=
  decidable_of_iff (∃ z ∈ GF.elements p, x = z ^ 2) ⟨fun ⟨z, _, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨z, List.mem_finRange z, h⟩⟩

def bit : Int → Option (Fin 2) | 0 => some 0 | 1 => some 1 | _ => none

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) <| [
  polyOp "poly" 2 fun {m} _ _ h x _ => some [poly (x[0] + x[1]), poly (x[0] - x[1]), poly (x[0] * x[1]),
    .int (PolyBasis.product x[0] x[1]), poly x[0].inverse, poly (x[0] / x[1]), poly (binarySqrt m x[0]),
    poly (Tr m x[0]), poly (Hf m x[0]), (solveQuadratic m x[0] h).elim .fail poly, .bits x[0].bits, .bits [x[0].constant]],
  normalOp "normal" 2 fun {m} _ _ x _ => some [normal (x[0] + x[1]), normal (x[0] - x[1]), normal (x[0] * x[1]),
    number (NormalBasis.square x[0]), normal x[0].inverse, normal (x[0] / x[1]), normal (binarySqrt m x[0]),
    normal (Tr m x[0]), .bits (NormalBasis.LeftShift x[0])],
  normalOp "normal-mul" 2 fun x _ => some [normal (x[0] * x[1]), number (NormalBasis.square x[0])],
  normalOp "sequence" 0 fun {_} _ {B} _ _ => some ((B.sequence.toList.drop 1).map (.int ·.val)),
  normalOp "formula" 2 fun {_} _ {B} x _ => some [.bits [B.formula B.sequence x[0] x[1]]],
  normalOp "to-normal" 1 fun {m} _ _ x => fun
    | [.int (.ofNat p)] => some [normal (polynomialToNormal (r := 0) x[0] (BitVec.ofNat m p))]
    | _ => none,
  polyOp "to-polynomial" 1 fun {m} _ _ _ x => fun
    | [.int (.ofNat n)] => some [poly (PolyBasis.ofBits (r := 0) (rowTimes (bitsMsb (.ofNat m n)) (Δ x[0])))]
    | _ => none,
  polyOp "poly-group" 6 fun _ x => group poly x,
  normalOp "normal-group" 6 fun x => group normal x,
  polyOp "poly-validate" 2 fun {_} _ {r} _ x => fun
    | .int (.ofNat n) :: Q => do
      let Q ← rawNat Q
      some (accepted (pointWith poly ∘ some) (partialBinary (PolyBasis.read r) ⟨x[0], x[1]⟩ Q) ++
        accepted (pointWith poly ∘ some) (fullBinary (PolyBasis.read r) ⟨x[0], x[1]⟩ n Q))
    | _ => none,
  normalOp "normal-read" 0 fun {_} _ {B} _ => fun | [.bits X] => some [(B.read X).elim .fail normal] | _ => none,
  polyOp "compressBinary" 0 fun {_} _ {r} _ _ P => do
    let P ← (← rawNat P).mapM fun (x, y) => do some (← PolyBasis.read r x, ← PolyBasis.read r y)
    some <| (compressBinary P).elim [.fail] fun (x, t) => [poly x, .int t.toNat],
  polyOp "decompressBinary" 2 fun h x P => do
    accepted (pointWith poly) (decompressBinary ⟨x[0], x[1]⟩ (← rawNat P) h),
  polyOp "koblitz" 2 fun {m} _ _ h x => fun
    | [.int a, .int (.ofNat C), .int (.ofNat k)] => do
      if hC : 5 < C then pointWith poly (Koblitz.mul m (← bit a) C k (some (x[0], x[1])) ⟨hC, h⟩) else none
    | _ => none,
  ("koblitz-reduce", fun
    | [.int (.ofNat m), .int a, .int (.ofNat C), .int (.ofNat k)] => do
      let (r₀, r₁) := Koblitz.reduce m (← bit a) C k
      some [.int r₀, .int r₁]
    | _ => none),
  ("koblitz-sequences", fun
    | [.int (.ofNat m), .int a] => do
      let a ← bit a
      some [.int (Koblitz.s a 0 m), .int (Koblitz.s a 1 m), .int (Koblitz.V a m)]
    | _ => none),
  ("Round", fun | [.int a, .int b] => some [.int (Koblitz.Round (a / b))] | _ => none),
  ("fieldPolynomial", fun | [.int (.ofNat m)] => some [(fieldPolynomial irreducible m).elim .fail (.int ·)] | _ => none),
  op "forms" 2 fun x =>
    let (a, b) := (x[0], x[1])
    have := square a; have := square b
    have e : Decidable (IsTwistedEdwards ⟨a, b⟩) := by unfold IsTwistedEdwards; infer_instance
    [@truth (IsWeierstrass ⟨a, b⟩) (by unfold IsWeierstrass; infer_instance),
     @truth (IsMontgomery ⟨a, b⟩) (by unfold IsMontgomery; infer_instance), @truth _ e,
     @truth (IsEdwards ⟨a, b⟩) (by unfold IsEdwards; infer_instance)],
  op "models" 2 fun x =>
    let (E, M, W) := (edwardsOf ⟨x[0], x[1]⟩, montgomeryOf ⟨x[0], x[1]⟩, weierstrassOf ⟨x[0], x[1]⟩)
    [E.a, E.d, M.A, M.B, W.a, W.b].map elem,
  primeOp "montgomery-maps" 2 fun {p} _ x P => do
    let P ← affine p P
    pair (montgomeryToEdwards P) ++ point (montgomeryToWeierstrass ⟨x[0], x[1]⟩ P),
  op "edwards-maps" 4 fun x =>
    point (edwardsToMontgomery (x[2], x[3])) ++ point (edwardsToWeierstrass ⟨x[0], x[1]⟩ (x[2], x[3])),
  map "Curve25519-Edwards25519" (some ∘ some ∘ Curve25519.toEdwards25519),
  map "Edwards25519-Curve25519" (·.map Edwards25519.toCurve25519),
  map "Curve448-E448" (some ∘ some ∘ Curve448.toE448), map "E448-Curve448" (·.map E448.toCurve448),
  map "Curve25519-W25519" (some ∘ Curve25519.toW25519), map "Curve448-W448" (some ∘ Curve448.toW448),
  map "Edwards448-Curve448" (·.map (some ∘ Edwards448.toCurve448)),
  map "Curve448-Edwards448" (·.map (some ∘ Curve448.toEdwards448)),
  map "Edwards448-E448" (·.map (some ∘ Edwards448.toE448)),
  primeOp "validate" 2 fun x => fun
    | .int (.ofNat n) :: Q => do
      let Q ← raw Q
      some ([partialWeierstrass ⟨x[0], x[1]⟩ Q, fullWeierstrass ⟨x[0], x[1]⟩ n Q, partialMontgomery ⟨x[0], x[1]⟩ Q,
        fullMontgomery ⟨x[0], x[1]⟩ n Q, Q.bind (partialEdwards ⟨x[0], x[1]⟩), Q.bind (fullEdwards ⟨x[0], x[1]⟩ n)].flatMap
        (accepted pair))
    | _ => none,
  primeOp "compressPrime" 0 fun {p} _ _ P => do
    some <| (compressPrime (← affine p P)).elim [.fail] fun (x, t) => [elem x, .int t],
  primeOp "decompressPrime" 2 fun x P => do accepted point (decompressPrime ⟨x[0], x[1]⟩ (← raw P)),
  op "tonelliShanks" 1 fun x => [(tonelliShanks x[0]).elim .fail elem],
  primeOp "nonResidue" 0 fun {p} _ _ _ => some [(nonResidue p).elim .fail elem],
  ("factorTwos", fun | [.int (.ofNat n)] => some [.int (factorTwos n).1, .int (factorTwos n).2] | _ => none),
  primeOp "sqrtRatio" 2 fun {p} _ x _ =>
    if h : p % 4 = 3 then some [(sqrtRatio3Mod4 x[0] x[1] h).elim .fail elem]
    else if h : p % 8 = 5 then some [(sqrtRatio5Mod8 x[0] x[1] h).elim .fail elem] else none,
  op "chooseRoot" 1 fun x => [(chooseRoot x[0] 0).elim .fail elem, (chooseRoot x[0] 1).elim .fail elem],
  op "inverse" 2 fun x => [elem (inverse x[0]), elem (blindedInverse x[0] x[1])],
  ("conversions", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat m), .int (.ofNat x)] => some [.int (primeToInteger (integerToPrime (p + 1) x)),
        poly (integerToBinary (m := m) 0 x), if h : _ then .bits (integerToBits m x h) else .fail,
        if h : _ then .int (len x h) else .fail]
    | _ => none),
  ("bitsToInteger", fun | [.bits X] => some [.int (bitsToInteger X)] | _ => none),
  ("criteria", fun args => do
    let [q, card, h, n, order] ← nats args | none
    some [.bits [criteria prime q card h n order]]),
  primeOp "verifyPrime" 1 fun {p} _ x => fun
    | [.int (.ofNat d), .bytes s] => do
      let H ← hash? d
      let s ← vector? _ s
      some [.int (primeInteger H p s), .bits [verifyPrime H p x[0] s]]
    | _ => none,
  -- a is -3, b either root, and a curve is suitable if the given number divides b.
  primeOp "generatePrime" 0 fun {p} _ _ => fun
    | .int (.ofNat d) :: .int (.ofNat k) :: xs => do
      let H ← hash? d
      let choose (c : GF p) : Option {W : Weierstrass (GF p) // c * W.b ^ 2 = W.a ^ 3} := do
        let b ← chooseRoot (← tonelliShanks (-27 / c)) 0
        if h : _ then some ⟨⟨-3, b⟩, h⟩ else none
      some <| (← generatePrime H p (seeds _ xs) choose (k ∣ ·.b.val)).elim [.fail] fun (s, W) => [.bytes s, elem W.a, elem W.b]
    | _ => none,
  normalOp "verifyBinary" 1 fun {_} _ {B} x => fun
    | [.int (.ofNat d), .bytes s] => do
      let H ← hash? d
      let s ← vector? _ s
      some [normal (binaryElement H B s), .bits [verifyBinary H B x[0] s]]
    | _ => none,
  -- a is b + 1, and a curve is suitable if the given number divides the number that b denotes.
  normalOp "generateBinary" 0 fun {_} _ {B} _ => fun
    | .int (.ofNat d) :: .int (.ofNat k) :: xs => do
      let H ← hash? d
      some <| (← generateBinary H B (seeds _ xs) (· + 1) (k ∣ natOfBitsMsb ·.b.toList)).elim [.fail]
        fun (s, E) => [.bytes s, normal E.a, normal E.b]
    | _ => none,
  reduction "reduce224" _ reduce224, reduction "reduce256" _ reduce256, reduction "reduce384" _ reduce384,
  reduction "reduce521" _ reduce521, reduction "reduce448" _ reduce448,
  ("value25519", fun args => do some [.int (value25519 (← vector? 10 ((← nats args).map (.ofNat 64))))])] ++
  binaryCurve "K-233" K233 Γ233 Δ233 ++ binaryCurve "K-283" K283 Γ283 Δ283 ++ binaryCurve "K-409" K409 Γ409 Δ409 ++
  binaryCurve "K-571" K571 Γ571 Δ571 ++ binaryCurve "B-233" B233 Γ233 Δ233 ++ binaryCurve "B-283" B283 Γ283 Δ283 ++
  binaryCurve "B-409" B409 Γ409 Δ409 ++ binaryCurve "B-571" B571 Γ571 Δ571 ++
  domain "W-25519" W25519 (fun W => [W.a, W.b]) (fullWeierstrass W25519.curve W25519.n ·) ++
  domain "W-448" W448 (fun W => [W.a, W.b]) (fullWeierstrass W448.curve W448.n ·) ++
  domain "Curve25519" Curve25519 (fun M => [M.A, M.B]) (fullMontgomery Curve25519.curve Curve25519.n ·) ++
  domain "Curve448" Curve448 (fun M => [M.A, M.B]) (fullMontgomery Curve448.curve Curve448.n ·) ++
  domain "Edwards25519" Edwards25519 (fun E => [E.a, E.d]) (fullEdwards Edwards25519.curve Edwards25519.n) ++
  domain "Edwards448" Edwards448 (fun E => [E.a, E.d]) (fullEdwards Edwards448.curve Edwards448.n) ++
  domain "E448" E448 (fun E => [E.a, E.d]) (fullEdwards E448.curve E448.n)

end Run.Sp800186Second
