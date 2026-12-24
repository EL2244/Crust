import Run.Domain
import Standards.Sp800186.Requirements

/-! An operation on a curve exists once for each recommended curve, with the curve's name after its own, and once
for a curve given by the first arguments. -/
namespace Run.Sp800186
open Standards Standards.Sp800186 Run.Domain

def curves : List (String × Σ K, Domain K) := [
  ("P-192", ⟨_, P192⟩), ("P-224", ⟨_, P224⟩), ("P-256", ⟨_, P256⟩), ("P-384", ⟨_, P384⟩), ("P-521", ⟨_, P521⟩),
  ("W-25519", ⟨_, W25519⟩), ("W-448", ⟨_, W448⟩), ("secp256k1", ⟨_, secp256k1⟩),
  ("K-163", ⟨_, K163⟩), ("K-233", ⟨_, K233⟩), ("K-283", ⟨_, K283⟩), ("K-409", ⟨_, K409⟩), ("K-571", ⟨_, K571⟩),
  ("B-163", ⟨_, B163⟩), ("B-233", ⟨_, B233⟩), ("B-283", ⟨_, B283⟩), ("B-409", ⟨_, B409⟩), ("B-571", ⟨_, B571⟩)]

def onDomain (name : String) (f : {K : Fq} → Domain K → Reader (List Value)) : List Op :=
  op name (do f (← domain).2) :: curves.map fun (c, D) => op s!"{name}-{c}" (f D.2)

/-- An operation on a prime field given by the first argument. -/
def prime (name : String) (f : (p : Nat) → [NeZero p] → Reader (List Value)) : Op :=
  op name do
    let (p + 1) ← nat | failure
    f (p + 1)

def binary (name : String) (f : {m : Nat} → (r : BitVec m) → m % 2 = 1 → Reader (List Value)) : Op :=
  op name do
    let Fq.binary _ r odd ← field | failure
    f r odd

section
variable {p : Nat} [NeZero p]
def gf (p : Nat) [NeZero p] : Reader (GF p) := elem (.prime p)
def pt (p : Nat) [NeZero p] : Reader (Option (GF p × GF p)) := point (.prime p)
def affine (p : Nat) [NeZero p] : Reader (GF p × GF p) := do pure (← gf p, ← gf p)
def num (x : GF p) : Value := .int x.val
def shown (P : Option (GF p × GF p)) : List Value := showPoint (K := .prime p) P
/-- The smaller of the two roots. -/
def root (x : Option (GF p)) : List Value := [x.elim .fail fun x => .int (min x.val (-x).val)]

def montgomery (name : String) (D : MontgomeryDomain p) : List Op := [
  op s!"curve-{name}" (pure ([.int p, .int D.h, .int D.n, .int (tr p D.h D.n), num D.A, num D.B] ++ shown (some D.G))),
  op s!"validate-{name}" do
    let Q ← pair; pure [truth (partialValidationMontgomery D.toMontgomery Q), truth (fullValidationMontgomery D Q)]]

def edwards (name : String) (D : EdwardsDomain p) : List Op := [
  op s!"curve-{name}" (pure ([.int p, .int D.h, .int D.n, .int (tr p D.h D.n), num D.a, num D.d] ++ shown (some D.G))),
  op s!"validate-{name}" do
    let Q := (← nat, ← nat); pure [truth (partialValidationEdwards D.toEdwards Q), truth (fullValidationEdwards D Q)]]

def reduction (name : String) (f : Fin (p ^ 2) → Fin p) : Op :=
  op s!"reduce-{name}" do let A ← nat; if h : A < p ^ 2 then pure [.int (f ⟨A, h⟩)] else failure
end

def bit : Reader (Fin 2) := do pure ((← nat) mod 2)
def string (n : Nat) : Reader (Vector Bool n) := do let x ← nat; if h : x < 2 ^ n then pure (integerToBitString n x) else failure
def number {n : Nat} (X : Vector Bool n) : Value := .int (bitStringToInteger X)
def gf2 {m : Nat} (r : BitVec m) : Reader (GF2 m r) := do GF2.ofNat? r (← nat)
def num2 {m r} (x : GF2 m r) : Value := .int x.val
def compressed {F : Type} (x : Reader F) : Reader (Compressed F) := do
  if (← get).head? == some .fail then let _ ← value; pure none else pure (some (← x, ← bit))
def showCompressed {F : Type} (f : F → Value) (P : Compressed F) : List Value := P.elim [.fail] fun (x, t) => [f x, .int t]
/-- INVALID is written `fail`, and a point follows the number 1. -/
def decoded {K : Fq} (P : Option (Point K)) : List Value := P.elim [.fail] fun P => .int 1 :: showPoint P

/-- The test of Miller and Rabin with the first twelve primes as bases. -/
def isPrime : Nat → Bool
  | 0 | 1 => false
  | n + 1 =>
    let (q, s) := factorTwos n
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].all fun a => a % (n + 1) = 0 ∨
      let x := GF.ofNat (n + 1) a ^ q
      x = 1 ∨ (List.range s).any fun i => x ^ 2 ^ i = -1

/-- SHA-1 for 160, and otherwise a small function for short seeds. -/
def hash (d : Nat) : HASH d := fun s =>
  if h : d = 160 then (SHA1 (s.cast h)).cast h.symm
  else bitsMsb (.ofNat d ((bitStringToInteger s + 3) ^ 3 / 5))

/-- An operation with the output length of the hash function as its first argument. -/
def seeded (name : String) (f : (d : Nat) → [NeZero d] → Reader (List Value)) : Op :=
  op name do
    let (d + 1) ← nat | failure
    f (d + 1)

def basis (name : String) (f : {m : Nat} → [NeZero m] → NormalBasis m → Reader (List Value)) : Op :=
  op name do
    let (m + 1) ← nat | failure
    let (T, u) := (← nat, ← nat)
    if h : _ ∧ _ then f (m := m + 1) ⟨T, u, h.1, h.2⟩ else pure [.fail]

def conversions {m : Nat} [NeZero m] {r : BitVec m} (B : NormalBasis m) (row : Vector Bool m) (top : GF2 m r) : List Op := [
  op s!"basis-{m}" (pure [.int r.toNat, .int B.T, number row, num2 top]),
  op s!"normal-mul-{m}" do pure [number (B.mul (← string m) (← string m))],
  op s!"to-normal-{m}" do
    let (x, y) := (← gf2 r, ← gf2 r)
    let Γ := Γ B row
    pure [number (polynomialToNormal Γ x), number (polynomialToNormal Γ y)],
  op s!"to-polynomial-{m}" do pure [num2 (normalToPolynomial r (Δ top) (← string m))]]

def normal {m : Nat} (name : String) (G : Vector Bool m × Vector Bool m) (b : List (Vector Bool m) := []) : Op :=
  op s!"normal-{name}" (pure ((b ++ [G.1, G.2]).map (number ·)))

instance {K} (E : Curve K) : Decidable (PermittedWeierstrass E) :=
  match K, E with | Fq.prime _, _ | Fq.binary .., _ => inferInstanceAs (Decidable (_ ≠ _))
section
variable {p : Nat} [NeZero p]
instance (M : Montgomery (GF p)) : Decidable (PermittedMontgomery M) := by unfold PermittedMontgomery; infer_instance
instance (E : Edwards (GF p)) : Decidable (PermittedEdwards E) := by unfold PermittedEdwards; infer_instance
instance (M : Montgomery (GF p)) (E) : Decidable (PermittedMapping M E) := by unfold PermittedMapping; infer_instance
instance {K} (t) (D : Domain K) : Decidable (PermittedBasePoint t D) := by unfold PermittedBasePoint; infer_instance
instance (t) (D : MontgomeryDomain p) : Decidable (D.PermittedBasePoint t) := by
  unfold MontgomeryDomain.PermittedBasePoint; infer_instance
instance (t) (D : EdwardsDomain p) : Decidable (D.PermittedBasePoint t) := by
  unfold EdwardsDomain.PermittedBasePoint; infer_instance
instance (D : Domain (.prime p)) (c) : Decidable (PseudorandomPrime D c) := by unfold PseudorandomPrime; infer_instance
instance (D : Domain (.prime p)) : Decidable (SpecialPrime D) := by unfold SpecialPrime; infer_instance
end
instance {m r odd} (D : Domain (.binary m r odd)) : Decidable (PseudorandomBinary D) := by
  unfold PseudorandomBinary; infer_instance
instance {m r odd} (D : Domain (.binary m r odd)) : Decidable (KoblitzBinary D) := by unfold KoblitzBinary; infer_instance
instance (K) : Decidable (RecommendedField K) := by unfold RecommendedField; split <;> infer_instance
instance (h n) : Decidable (PermittedCofactor h n) := by unfold PermittedCofactor; infer_instance
instance (s) : Decidable (PermittedBrainpool s) := by unfold PermittedBrainpool; infer_instance

/-- A curve is shown by the last 32 bits of the first coordinate of its base point. -/
def mark : Parameters → Value
  | .weierstrass D => .int (Fq.val D.G.1 % 2 ^ 32 : Nat)
  | .montgomery D | .edwards D => .int (D.G.1.val % 2 ^ 32 : Nat)

def ops : List Op :=
  onDomain "permitted" (fun D => pure [truth (PermittedWeierstrass D.toCurve), truth (PermittedBasePoint isPrime D)]) ++
  onDomain "kind" (fun {K} D => match K, D with
    | Fq.prime _, D => do pure [truth (PseudorandomPrime D (← nat)), truth (SpecialPrime D)]
    | Fq.binary .., D => pure [truth (PseudorandomBinary D), truth (KoblitzBinary D)]) ++
  onDomain "curve" (fun {K} D => pure
    ([.int K.q, .int D.h, .int D.n, .int (tr K.q D.h D.n), showElem D.a, showElem D.b] ++ showPoint (some D.G))) ++
  onDomain "public" (fun D => do pure (showPoint (D.mul (← nat) D.G))) ++
  onDomain "validate" (fun D => do
    let Q ← pair; pure [truth (partialValidation D.toCurve Q), truth (fullValidation D Q)]) ++
  onDomain "valid" (fun D => do pure [truth (fullValidation D (← pair))]) ++
  onDomain "compress" (fun {K} D => match K, D with
    | Fq.prime p, _ => do pure (showCompressed num (compressPrime (← pt p)))
    | Fq.binary m r odd, _ => do pure (showCompressed num2 (compressBinary (← point (.binary m r odd))))) ++
  onDomain "decompress" (fun {K} D => match K, D with
    | Fq.prime p, D => do pure (decoded (K := .prime p) (decompressPrime D.weierstrass (← compressed (gf p))))
    | Fq.binary m r odd, D => do
      pure (decoded (K := .binary m r odd) (decompressBinary D.binaryWeierstrass (← compressed (gf2 r))))) ++
  onDomain "koblitz" (fun {K} D => match K, D with
    | Fq.prime _, _ => failure
    | Fq.binary m r odd, D => do
      let (C, k, P) := (← nat, ← nat, ← point (.binary m r odd))
      if h : _ then pure (showPoint (K := .binary m r odd) (Koblitz.mul (D.a.val mod 2) C k P h)) else pure [.bits []]) ++
  montgomery "Curve25519" Curve25519 ++ montgomery "Curve448" Curve448 ++
  edwards "Edwards25519" Edwards25519 ++ edwards "Edwards448" Edwards448 ++ edwards "E448" E448 ++
  conversions F163.normalBasis F163.secondToLastRow F163.topRow ++
  conversions F233.normalBasis F233.secondToLastRow F233.topRow ++
  conversions F283.normalBasis F283.secondToLastRow F283.topRow ++
  conversions F409.normalBasis F409.secondToLastRow F409.topRow ++
  conversions F571.normalBasis F571.secondToLastRow F571.topRow ++ [
  op "seeds" (pure ([P192.Seed, P224.Seed, P256.Seed, P384.Seed, P521.Seed,
    B163.Seed, B233.Seed, B283.Seed, B409.Seed, B571.Seed].map (number ·))),
  op "c" (pure [.int P192.c, .int P224.c, .int P256.c, .int P384.c, .int P521.c]),
  normal "K-163" K163.normalG, normal "B-163" B163.normalG [B163.normalb],
  normal "K-233" K233.normalG, normal "K-283" K283.normalG, normal "K-409" K409.normalG, normal "K-571" K571.normalG,
  normal "B-233" B233.normalG [B233.normalb], normal "B-283" B283.normalG [B283.normalb],
  normal "B-409" B409.normalG [B409.normalb], normal "B-571" B571.normalG [B571.normalb],
  prime "validate-montgomery" fun p => do
    let D : MontgomeryDomain p := { A := ← gf p, B := ← gf p, n := ← nat, G := (0, 0), h := 0 }
    let Q ← pair; pure [truth (partialValidationMontgomery D.toMontgomery Q), truth (fullValidationMontgomery D Q)],
  prime "validate-edwards" fun p => do
    let D : EdwardsDomain p := { a := ← gf p, d := ← gf p, n := ← nat, G := (0, 0), h := 0 }
    let Q := (← nat, ← nat); pure [truth (partialValidationEdwards D.toEdwards Q), truth (fullValidationEdwards D Q)],
  prime "permitted-montgomery" fun p => do
    let D : MontgomeryDomain p := { A := ← gf p, B := ← gf p, G := ← affine p, n := ← nat, h := 0 }
    pure [truth (PermittedMontgomery D.toMontgomery), truth (D.PermittedBasePoint isPrime)],
  prime "permitted-edwards" fun p => do
    let D : EdwardsDomain p := { a := ← gf p, d := ← gf p, G := ← affine p, n := ← nat, h := 0 }
    pure [truth (PermittedEdwards D.toEdwards), truth (D.PermittedBasePoint isPrime)],
  prime "permitted-mapping" fun p => do pure [truth (PermittedMapping ⟨← gf p, ← gf p⟩ ⟨← gf p, ← gf p⟩)],
  -- A strength, and the last 32 bits of each order.
  op "Table1" (do let (s, n) ← Table1[← nat]?; pure (.int s :: n.map fun n => .int (n % 2 ^ 32 : Nat))),
  op "Table2" (do let (l, u) ← Table2[← nat]?; pure (.int u.ctorIdx :: l.map mark)),
  op "legacy-use" (pure (legacyUse.map mark)),
  op "permitted-cofactor" do pure [truth (PermittedCofactor (← nat) (← nat))],
  op "recommended-field" do pure [truth (RecommendedField (← field))],
  op "Disc" do
    let (q, .int t) := (← nat, ← value) | failure
    pure [.int (Disc q t)],
  prime "sqrt-example" fun p => do pure [.int (sqrt.example (← gf p) (← nat))],
  op "normal-tau" do
    let (m + 1) ← nat | failure
    let P ← (← pair).mapM fun (x, y) => pure (bitsMsb (.ofNat (m + 1) x), bitsMsb (.ofNat (m + 1) y))
    pure ((NormalBasis.τ P).elim [.fail] fun (x, y) => [number x, number y]),
  op "permitted-brainpool" do pure [truth (PermittedBrainpool (← nat))],
  op "other-curves" (pure (.int secp256k1.strength :: brainpool.map fun n : Nat => .int n)),
  op "permitted-recommended" (pure [
    truth (PermittedMontgomery Curve25519.toMontgomery ∧ Curve25519.PermittedBasePoint isPrime),
    truth (PermittedMontgomery Curve448.toMontgomery ∧ Curve448.PermittedBasePoint isPrime),
    truth (PermittedEdwards Edwards25519.toEdwards ∧ Edwards25519.PermittedBasePoint isPrime),
    truth (PermittedEdwards Edwards448.toEdwards ∧ Edwards448.PermittedBasePoint isPrime),
    truth (PermittedEdwards E448.toEdwards ∧ E448.PermittedBasePoint isPrime)]),
  prime "from-montgomery" fun p => do
    let M : Montgomery (GF p) := ⟨← gf p, ← gf p⟩
    let P ← pt p
    pure ([(edwardsOf M).a, (edwardsOf M).d, (weierstrassOf M).a, (weierstrassOf M).b].map num ++
      shown (some (montgomeryToEdwards P)) ++ shown (montgomeryToWeierstrass M P)),
  prime "from-edwards" fun p => do
    let E : Edwards (GF p) := ⟨← gf p, ← gf p⟩
    let P ← affine p
    pure ([(montgomeryOf E).A, (montgomeryOf E).B].map num ++
      shown (edwardsToMontgomery P) ++ shown (edwardsToWeierstrass E P)),
  -- With a constant in place of the formulas, which give the same values at the exceptional points as 1 / 0 = 0.
  prime "exceptional" fun p => do
    pure (shown (some (toEdwardsBy (fun _ => (2, 3)) (← pt p))) ++ shown (toMontgomeryBy (fun _ => (2, 3)) (← affine p))),
  op "alpha" (pure [num Curve25519.α, num Curve448.α]),
  op "Curve25519-Edwards25519" do pure (shown (some (Curve25519.toEdwards25519 (← pt _)))),
  op "Edwards25519-Curve25519" do pure (shown (Edwards25519.toCurve25519 (← affine _))),
  op "Curve448-E448" do pure (shown (some (Curve448.toE448 (← pt _)))),
  op "E448-Curve448" do pure (shown (E448.toCurve448 (← affine _))),
  op "Edwards448-E448" do pure (shown (some (Edwards448.toE448 (← affine _)))),
  binary "binary" fun r odd => do
    let w ← gf2 r; pure [num2 (binarySqrt w), num2 (Tr w), num2 (Hf w), (solveQuadratic w).elim .fail num2],
  op "factorTwos" do let (q, s) := factorTwos (← nat); pure [.int q, .int s],
  prime "legendre" fun p => do pure [num (legendre (← gf p)), (nonResidue p).elim .fail num],
  prime "sqrt" fun p => do pure (root (sqrt (← gf p))),
  prime "sqrt-3-mod-4" fun p => do if h : _ then pure (root (sqrtRatio3Mod4 (← gf p) (← gf p) h)) else failure,
  prime "sqrt-5-mod-8" fun p => do if h : _ then pure (root (sqrtRatio5Mod8 (← gf p) (← gf p) h)) else failure,
  prime "select" fun p => do pure [(selectRoot (← gf p) (← bit)).elim .fail num],
  op "inverse" do let K ← field; pure [showElem (inverse (← elem K))],
  op "element" do let K ← field; pure [.int (fieldElementToInteger (integerToFieldElement K (← nat)))],
  op "bits" do let X ← string (← nat); pure [.bits X, number X],
  op "criteria" do
    let (q, order, h) := (← nat, ← nat, ← nat)
    let (n + 1) ← nat | failure
    pure [truth (criteria isPrime q order h (n + 1))],
  seeded "verify-prime" fun d => do
    let (p + 1) ← nat | failure
    let (b, s) := (← gf (p + 1), ← string d)
    pure [.int (primeC (p + 1) (hash d) s), truth (verifyPrime (hash d) b s)],
  seeded "verify-binary" fun d => do
    let m ← nat
    let (b, s) := (← string m, ← string d)
    pure [number (binaryH m (hash d) s), truth (verifyBinary (hash d) b s)],
  -- The seeds are s, s + 1, … and the choice is the given a with the smallest b. A curve of prime order is suitable,
  -- or any curve if the last argument is 1.
  seeded "generate-prime" fun d => do
    let (p + 1) ← nat | failure
    let (s, a, any) := (← nat, ← gf (p + 1), ← flag)
    let (s, E) ← generatePrime (p := p + 1) (hash d) (fun i => bitsMsb (.ofNat d (s + i)))
      (fun c => (GF.elements _).findSome? fun b => if h : _ then some ⟨⟨a, b⟩, h⟩ else none) fun E => any || isPrime E.card
    pure [number s, num E.a, num E.b],
  seeded "generate-simplest" fun d => do
    let (p + 1) ← nat | failure
    let s ← nat
    let (s, E) ← generatePrime (p := p + 1) (hash d) (fun i => bitsMsb (.ofNat d (s + i))) simplestChoice fun E => isPrime E.card
    pure [number s, num E.a, num E.b],
  -- The i-th choice of a is the string of i, and a pair is suitable if a + b is divisible by the last argument.
  seeded "generate-binary" fun d => do
    let (m, s, k) := (← nat, ← nat, ← nat)
    let (s, a, b) ← generateBinary (m := m) (hash d) (fun i => bitsMsb (.ofNat d (s + i))) (fun i => bitsMsb (.ofNat m i))
      fun a b => (bitStringToInteger a + 2 * bitStringToInteger b) % k = 0
    pure [number s, number a, number b],
  reduction "P-224" P224.reduce, reduction "P-256" P256.reduce, reduction "P-384" P384.reduce,
  reduction "P-521" P521.reduce, reduction "Curve448" Curve448.reduce,
  op "koblitz-sequences" do
    let (a, m) := (← bit, ← nat); pure [.int (Koblitz.s a 0 m), .int (Koblitz.s a 1 m), .int (Koblitz.V a m)],
  op "koblitz-reduce" do
    let (r₀, r₁) := Koblitz.reduce (← bit) (← nat) (← nat) (← nat); pure [.int r₀, .int r₁],
  op "koblitz-defined" do
    let (m, C) := (← nat, ← nat)
    pure [truth (if h : _ then (Koblitz.mul (m := m) (r := 0) 0 C 0 none h).isNone else false)],
  binary "koblitz-curve" fun r _ => do
    let E := Koblitz.curve (r := r) (← bit); pure [num2 E.a, num2 E.b],
  basis "normal-F" fun B => pure (B.F.toList.tail.map fun i => .int i.val),
  basis "normal" fun {m} _ B => do
    let (a, b) := (← string m, ← string m)
    pure ([NormalBasis.add a b, NormalBasis.square a, B.mul a b].map (number ·)),
  basis "normal-matrix" fun {m} _ B => do
    let Γ := Γ B (← string m)
    pure (number (polynomialToNormal Γ (← gf2 0)) :: Γ.toList.map (number ·))]

end Run.Sp800186
