import Run.Curve
import Run.Rfc2104
import Run.Sp800186
import Run.Sp80090a
import Standards.Rfc6979.Requirements

/-! An operation `name-G-H` runs in the group `G` with the hash function `H`. The groups `DSA` and `prime` take their
parameters from the first arguments. -/
namespace Run.Rfc6979
open Standards Standards.Rfc6979 Run.Field Run.Curve Run.Rfc2104

structure Group where
  q : Nat
  [nonzero : NeZero q]
  R : Range q → GF q
  publicKey : Range q → List Value

def dsa (p q g : Nat) : Option Group := do
  let (p + 1, q + 1) := (p, q) | none
  let D : DSA (p + 1) (q + 1) := ⟨← GF.ofNat? _ g⟩
  some { q := q + 1, R := D.r, publicKey x := [elem (D.publicKey x)] }

def prime (p a b x y q : Nat) : Option Group := do
  let (p + 1, q + 1) := (p, q) | none
  let E := ECDSA.prime ⟨← GF.ofNat? (p + 1) a, ← GF.ofNat? _ b⟩ (q + 1) (← GF.ofNat? _ x, ← GF.ofNat? _ y)
  some { q := q + 1, R := E.r, publicKey x := point (E.publicKey x) }

def domain {K : Fq} (D : Domain K) : Group :=
  { q := D.n, R := (ECDSA.ofDomain D).r, publicKey x := Domain.showPoint ((ECDSA.ofDomain D).publicKey x) }

def groups : List (String × (List Value → Option (Group × List Value))) :=
  ("DSA", fun
    | .int (.ofNat p) :: .int (.ofNat q) :: .int (.ofNat g) :: rest => (·, rest) <$> dsa p q g
    | _ => none) ::
  ("prime", fun
    | .int (.ofNat p) :: .int (.ofNat a) :: .int (.ofNat b) :: .int (.ofNat x) :: .int (.ofNat y) ::
      .int (.ofNat q) :: rest => (·, rest) <$> prime p a b x y q
    | _ => none) :: Sp800186.curves.map fun (name, D) => (name, fun args => some (domain D.2, args))

def range? (q : Nat) : Value → Option (Range q)
  | .int (.ofNat x) => if h : _ then some ⟨x, h⟩ else none
  | _ => none

def found {q : Nat} (k : IfEnds (Range q)) : Option (List Value) := k.map fun k => [.int k.val]

def inGroup (name : String) (G : List Value → Option (Group × List Value)) : List Op :=
  ("public-" ++ name, fun args => do
    let (G, [x]) ← G args | none
    G.publicKey (← range? _ x)) ::
  -- The pair for a given k, and whether k is kept.
  ("given-" ++ name, fun args => do
    let (G, [x, .bytes h1, k]) ← G args | none
    let _ := G.nonzero
    let (x, h1, k) := (← range? G.q x, bitsOfBytesMsb h1, ← range? G.q k)
    some (pair (Rfc6979.pair G.R x h1 k) ++ [truth (suitable G.R x h1 k)])) ::
  family ("sign-" ++ name) (fun H args => do
    let (G, [x, .bytes m]) ← G args | none
    let _ := G.nonzero
    let x ← range? G.q x
    if h : _ then some ((← found (k H G.R x m h)) ++ pair (← signDeterministic H G.R x m h)) else some [.fail]) ++
  family ("hashed-" ++ name) (fun H args => do
    let (G, [x, .bytes h1]) ← G args | none
    let _ := G.nonzero
    if h : _ then pair (← signHash H G.R (← range? G.q x) (bitsOfBytesMsb h1) h) else some [.fail]) ++
  -- From the hash value, with every value in range taken as suitable.
  family ("pair-" ++ name) (fun H args => do
    let (G, [x, .bytes h1]) ← G args | none
    let _ := G.nonzero
    let (x, h1) := (← range? G.q x, bitsOfBytesMsb h1)
    if h : _ then pair (Rfc6979.pair G.R x h1 (← kOfHash H (fun _ => true) x h1 h)) else none) ++
  -- The last random value, which must be suitable, is repeated.
  family ("plain-" ++ name) fun H args => do
    let (G, x :: .bytes m :: ks) ← G args | none
    let _ := G.nonzero
    let ks ← ks.mapM (range? G.q)
    let last ← ks.getLast?
    if h : _ then pair (← sign H G.R (← range? G.q x) m (ks.getD · last) h) else some [.fail]

/-- An operation whose first arguments are `q`, the number `n` and `n` values of `k` that are not suitable. -/
def variant (name : String)
    (f : (H : Hash) → {q : Nat} → [NeZero q] → (Range q → Bool) → List Value → Option (List Value)) : List Op :=
  family name fun H => fun
    | .int (.ofNat (q + 1)) :: .int (.ofNat n) :: args =>
      f H (q := q + 1) (fun k => !(args.take n).contains (.int k.val)) (args.drop n)
    | _ => none

instance {p q} [NeZero p] (t) (D : DSA p q) : Decidable (D.PermittedParameters t) := by unfold DSA.PermittedParameters; infer_instance
instance {F q} [DecidableEq F] (t) (E : ECDSA F q) (n) : Decidable (E.PermittedParameters t n) := by unfold ECDSA.PermittedParameters; infer_instance
instance (q n) : Decidable (PermittedLevel q n) := by unfold PermittedLevel; infer_instance
instance (n) (h : Rat) : Decidable (RecommendedEntropy n h) := inferInstanceAs (Decidable (_ ≤ _))
instance (l) : Decidable (NonRepeating l) := by unfold NonRepeating; infer_instance
instance (n) (h : Rat) : Decidable (PermittedEntropy n h) := inferInstanceAs (Decidable (_ ≤ _))

def primality (x : Nat) : Nat → Bool := if x = 0 then Sp800186.isPrime else (· ≠ x)

def ops : List Op :=
  groups.flatMap (fun (name, G) => inGroup name G) ++
  variant "generate" (fun H _ _ s => fun
    | [.bytes X] => if h : _ then found (generate H s X h) else some [.fail]
    | _ => none) ++
  variant "search" (fun H _ _ s => fun
    | [.bytes K, .bytes V] => if h : _ then do found (search H s (← vector? _ K) (← vector? _ V) h) else some [.fail]
    | _ => none) ++
  variant "k" (fun H _ _ s => fun
    | [x, .bits h1] => if h : _ then do found (kOfHash H s (← range? _ x) h1 h) else some [.fail]
    | _ => none) ++
  variant "k-whole" (fun H _ _ s => fun
    | [x, .bytes h1] => if h : _ then do found (kWholeHash H s (← range? _ x) h1 h) else some [.fail]
    | _ => none) ++
  variant "k-additional" (fun H _ _ s => fun
    | [x, .bytes h1, .bytes k'] =>
      if h : _ then do found (kAdditional H s (← range? _ x) (bitsOfBytesMsb h1) k' h) else some [.fail]
    | _ => none) ++
  variant "k-secret" (fun H _ _ s => fun
    | [.bytes x', .bytes h1] => if h : _ then found (kSecret H s x' (bitsOfBytesMsb h1) h) else some [.fail]
    | _ => none) ++
  (Run.Sp80090a.hashes.map (β := Op) fun (name, H) => ("k-drbg-" ++ name, fun
    | .int (.ofNat interval) :: .int (.ofNat (q + 1)) :: x :: .bytes h1 :: bad => do
      let x ← range? (q + 1) x
      if h : _ then some ((found (kOfDRBG H interval (fun k => !bad.contains (.int k.val)) x (bitsOfBytesMsb h1) h)).getD
        [.fail]) else none
    | _ => none)) ++
  family "seed" (fun H => fun
    | [.bytes X] => if h : _ then some [.bytes (seed H X h).1, .bytes (seed H X h).2] else some [.fail]
    | _ => none) ++
  family "fill" (fun H => fun
    | [.int (.ofNat n), .bytes K, .bytes V] => do
      let (V, T) := fill H n (← vector? _ K) (← vector? _ V) []
      some [.bytes V, Fips180.output T]
    | _ => none) ++ [
  -- The test of primality for 0, and otherwise a test that refuses the first argument only.
  ("parameters-DSA", fun
    | [.int (.ofNat x), .int (.ofNat (p + 1)), .int (.ofNat q), .int (.ofNat g)] => do
      let D : DSA (p + 1) q := ⟨← GF.ofNat? _ g⟩
      some [truth (D.PermittedParameters (primality x))]
    | _ => none),
  ("parameters-ECDSA", fun
    | [.int (.ofNat z), .int (.ofNat (p + 1)), .int (.ofNat a), .int (.ofNat b), .int (.ofNat x), .int (.ofNat y),
        .int (.ofNat q), .int (.ofNat order)] => do
      let E := ECDSA.prime ⟨← GF.ofNat? (p + 1) a, ← GF.ofNat? _ b⟩ q (← GF.ofNat? _ x, ← GF.ofNat? _ y)
      some [truth (E.PermittedParameters (primality z) order)]
    | _ => none),
  ("encode", fun
    | [.int (.ofNat q), .int (.ofNat r), .int (.ofNat s)] => do
      some [(encode (← GF.ofNat? q r, ← GF.ofNat? q s)).elim .fail .bytes]
    | _ => none),
  ("level", fun | [.int (.ofNat q), .int (.ofNat n)] => some [truth (PermittedLevel q n)] | _ => none),
  -- The entropy is a fraction.
  ("entropy", fun
    | [.int (.ofNat n), .int a, .int b] =>
      some [truth (PermittedEntropy n (a / b : Rat)), truth (RecommendedEntropy n (a / b : Rat))]
    | _ => none),
  ("non-repeating", fun args => do
    some [truth (NonRepeating (← args.mapM fun | .bytes x => some x | _ => none))]),
  ("qlen", fun | [.int (.ofNat q)] => some [.int (qlen q), .int (rlen q)] | _ => none),
  ("bits2int", fun
    | [.int (.ofNat q), .bits b] => some [.int (bits2int q b)]
    | [.int (.ofNat q), .bytes b] => some [.int (bits2int q (bitsOfBytesMsb b))]
    | _ => none),
  ("int2octets", fun
    | [.int (.ofNat q), .int (.ofNat x)] => some [if h : _ then .bytes (int2octets q x h) else .fail]
    | _ => none),
  ("bits2octets", fun
    | [.int (.ofNat (q + 1)), .bits b] => some [.bytes (bits2octets (q + 1) b)]
    | [.int (.ofNat (q + 1)), .bytes b] => some [.bytes (bits2octets (q + 1) (bitsOfBytesMsb b))]
    | _ => none)]

end Run.Rfc6979
