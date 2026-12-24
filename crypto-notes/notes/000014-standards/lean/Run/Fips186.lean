import Run.Fips180
import Run.Rfc8017
import Run.Sp800186
import Standards.Fips186.Requirements

/-! The name of an operation ends in the hash function and then the curve. A list is written as its length and its
members, and a stream repeats its last member. `cut-n` is SHA-256 cut to `n` octets. -/
namespace Run.Fips186
open Standards Standards.Fips186 Run.Domain Run.Sp800186
open Rfc8017 (Positive)

def cut (L : Fin 32) : HashFunction :=
  ⟨64, L + 1, fun M _ => first _ (Fips180.SHA256 M).toList, by omega⟩

def hashes : List (String × HashFunction) := [
  ("SHA-1", SHA1), ("SHA-224", SHA224), ("SHA-256", SHA256),
  ("SHA-384", SHA384), ("SHA-512", SHA512), ("SHA-512/224", SHA512_224), ("SHA-512/256", SHA512_256),
  ("SHA3-224", SHA3_224), ("SHA3-256", SHA3_256), ("SHA3-384", SHA3_384), ("SHA3-512", SHA3_512),
  ("SHAKE128", SHAKE128), ("SHAKE256", SHAKE256), ("cut-1", cut 0), ("cut-2", cut 1), ("cut-5", cut 4)]

def family (name : String) (f : HashFunction → Reader (List Value)) : List Op :=
  hashes.map fun (s, H) => op s!"{name}-{s}" (f H)

def int : Reader Int := do
  let .int i ← value | failure
  pure i
def string : Reader Bits := do
  match ← value with
  | .bits x => pure x
  | .bytes x => pure (bitsOfBytesMsb x)
  | _ => failure
def such {α : Type} (x : Reader α) (p : α → Prop) [DecidablePred p] : Reader {a // p a} := do
  let a ← x; if h : p a then pure ⟨a, h⟩ else failure
def given (p : Prop) [Decidable p] : Reader (PLift p) := if h : p then pure ⟨h⟩ else failure
def positive : Reader Positive := such nat _
def interval (n : Nat) : Reader (Interval n) := such nat _
def list {α : Type} (x : Reader α) : Reader (List α) := do (List.range (← nat)).mapM fun _ => x
def endless {α : Type} (l : List α) : Reader (Nat → α) := do
  let last ← l.getLast?
  pure (l.getD · last)
def stream {α : Type} (x : Reader α) : Reader (Nat → α) := list x >>= endless
def fixed (n : Nat) : Reader (Vector Bool n) := do pure (bitsMsb (.ofNat n (← nat)))
def returned (l : Nat) : Reader (Returned l) := do
  if (← get).head? == some .fail then let _ ← value; pure none else some <$> fixed l
def octets (n : Nat) : Reader (Vector Byte n) := do vector? n (← bytes)
def rest : Reader (List Value) := fun l => some (l, [])
def residue : Reader Residue := do let c ← nat; pure (if h : _ then some ⟨c, h⟩ else none)
def oddOfLength (n : Nat) : Reader (OddOfLength n) := such positive _

def counting (w : Nat) : Bases w := fun j => bitsMsb (.ofNat _ (j + 2))

/-- A test for each use, which a list of indices names: `n` rounds with the bases 2, 3, …, with `fail` a test that
only the numbers in a list pass, and with -1 one that they pass in the use written after them. -/
def uses : Reader (List Nat → Test) := do
  match ← value with
  | .int (.ofNat n) => pure fun _ => Testing.test ⟨none, false, n, false⟩ counting
  | .int _ => let l ← list (list nat); pure fun use w => some (l.contains (w :: use))
  | _ => let l ← list nat; pure fun _ w => some (l.contains w)
def test : Reader Test := (· []) <$> uses

/-- The draws, each with the tests whose names begin with `use`. Among candidates, `fail k x` is `k` times `x`. -/
def starts (T : List Nat → Test) (nlen : Nat) : Reader (List Nat → Starts nlen) := do
  let X ← stream (such nat _); pure fun use j => ⟨X j, fun i => T (use ++ [j, i])⟩
def candidates (T : List Nat → Test) (use : List Nat) (nlen : Nat) : Reader (Candidates nlen) := do
  let X ← endless (← list do
    if (← get).head? == some .fail then let _ ← value; pure (.replicate (← nat) (← fixed _)) else pure [← fixed _]).flatten
  pure fun j => ⟨X j, T (use ++ [j])⟩
def search {n : Nat} (T : List Nat → Test) (use : List Nat) (X : OddOfLength n) : Search n := ⟨X, fun i => T (use ++ [i])⟩

def seeded (name : String)
    (f : (H : HashFunction) → {s : Nat} → [Takes H s] → BitVec s → Reader (List Value)) : List Op :=
  family name fun H => do
    let X ← string
    let ⟨h⟩ ← given (X.length < 2 ^ H.B)
    have : Takes H X.length := ⟨h⟩
    f H (s := X.length) (.ofNat _ (natOfBitsMsb X))

def nats (l : List Nat) : List Value := l.map fun n : Nat => .int n
def orFail {α : Type} (f : α → List Value) (x : Option α) : List Value := x.elim [.fail] f
def one (x : Option Nat) : List Value := orFail (nats [·]) x
def two (x : Option (Nat × Nat)) : List Value := orFail (fun (a, b) => nats [a, b]) x
def prime {s : Nat} (x : Option (Prime s)) : List Value := orFail (fun (p, s, c) => nats [p, s.toNat, c]) x
def four {s : Nat} (x : Option (Nat × Nat × Nat × BitVec s)) : List Value :=
  orFail (fun (p, p₁, p₂, s) => nats [p, p₁, p₂, s.toNat]) x
def inInterval {n : Nat} (x : Option (Interval n)) : List Value := orFail (nats [·]) x
def status : Status → List Value
  | .probablyPrime => nats [1] | .compositeWithFactor g => nats [0, g] | .compositeNotPrimePower => nats [0]

instance (T : Lengths) (a b) : Decidable (T.Probable a b) := by unfold Lengths.Probable; infer_instance
instance (T : Lengths) (a b) : Decidable (T.Provable a b) := by unfold Lengths.Provable; infer_instance
open Run.Rfc8017 in
instance (a b c) : Decidable (Auxiliary a b c) := by unfold Auxiliary; infer_instance
instance (n l) : Decidable (RecommendedCALength n l) := by unfold RecommendedCALength; infer_instance
open Run.Rfc8017 in
instance {K} (D : Domain K) : Decidable (ECDSA.PermittedBasePoint D) := by unfold ECDSA.PermittedBasePoint; infer_instance
instance (n) : Decidable (ECDSA.PermittedLength n) := by unfold ECDSA.PermittedLength; infer_instance
open Run.Rfc8017 in
instance (K) : Decidable (ECDSA.PermittedField K) := by unfold ECDSA.PermittedField; split <;> infer_instance
instance (N l) : Decidable (ECDSA.RecommendedCALength N l) := by unfold ECDSA.RecommendedCALength; infer_instance
instance {K} (D : Domain K) (Q) : Decidable (ECDSA.RecommendedKey D Q) := by unfold ECDSA.RecommendedKey; infer_instance
instance (E : EdDSA) (d Q) : Decidable (E.ValidPair d Q) := by unfold EdDSA.ValidPair; infer_instance
instance (E : EdDSA) (Q) : Decidable (E.ValidKey Q) := by unfold EdDSA.ValidKey; infer_instance
instance (a b) : Decidable (PermittedGenerator a b) := by unfold PermittedGenerator; infer_instance
instance (p l) : Decidable (PermittedOutputSize p l) := by unfold PermittedOutputSize; infer_instance
instance (p l) : Decidable (RecommendedOutputSize p l) := by unfold RecommendedOutputSize; infer_instance
instance (T : Testing) (l s a h) : Decidable (T.PermittedIterations l s a h) := by
  unfold Testing.PermittedIterations; infer_instance
instance (c) : Decidable (trialDivision.RecommendedInput c) := by unfold trialDivision.RecommendedInput; infer_instance
instance (b L) : Decidable (sieve.PermittedBase b L) := by unfold sieve.PermittedBase; infer_instance
instance (b h) : Decidable (sieveProgression.PermittedDifference b h) := by
  unfold sieveProgression.PermittedDifference; infer_instance
open Run.Rfc8017 probablePrimeFactor in
instance (a b n c) : Decidable (PermittedInputs a b n c) := by unfold PermittedInputs; infer_instance
section
open Provable_Prime_Construction
instance (L a b) : Decidable (PermittedLengths L a b) := by unfold PermittedLengths; infer_instance
instance (L a b) : Decidable (RecommendedLengths L a b) := by unfold RecommendedLengths; infer_instance
end
instance (a b c) : Decidable (PermittedStrengths a b c) := by unfold PermittedStrengths; infer_instance
instance (a b) : Decidable (RecommendedHash a b) := by unfold RecommendedHash; infer_instance
instance (K) : Decidable (PermittedPrivateKey K) := by unfold PermittedPrivateKey; split <;> infer_instance
instance (P) : Decidable (PermittedPublicKey P) := by unfold PermittedPublicKey; infer_instance
instance (X) : Decidable (RecommendedSeparator X) := by unfold RecommendedSeparator; infer_instance
instance (a b c) : Decidable (ECDSA.RecommendedHash a b c) := by unfold ECDSA.RecommendedHash; infer_instance
instance (a b) : Decidable (ECDSA.PermittedHash a b) := by unfold ECDSA.PermittedHash; infer_instance
instance {K} (D : Domain K) (d Q) : Decidable (ECDSA.ValidPair D d Q) := by unfold ECDSA.ValidPair; infer_instance
instance (n a b) : Decidable (Auxiliary.PermittedProvable n a b) := by unfold Auxiliary.PermittedProvable; infer_instance
instance (n a b c) : Decidable (Auxiliary.PermittedProbable n a b c) := by
  unfold Auxiliary.PermittedProbable; infer_instance
instance (a b) : Decidable (TableB1.Covers a b) := by unfold TableB1.Covers; infer_instance
instance (L) : Decidable (sieve.TypicalLimit L) := by unfold sieve.TypicalLimit; infer_instance
instance (T : Testing) (a b) : Decidable (T.RecommendedLucas a b) := by unfold Testing.RecommendedLucas; infer_instance
instance (a) : Decidable (RecommendedPrimeLength a) := by unfold RecommendedPrimeLength; infer_instance
instance (a b) : Decidable (TypicalError a b) := by unfold TypicalError; infer_instance

def numbers : List Op := [
  op "strengths" do
    let (k, h, r) := (← nat, ← nat, ← nat); pure [.int (greatestStrength k h), truth (PermittedStrengths k h r)],
  op "hash-strength" do
    let (k, h, a) := (← nat, ← nat, ← flag)
    pure [truth (RecommendedHash k h), truth (ECDSA.RecommendedHash k h a), truth (ECDSA.PermittedHash k h)],
  op "XOFs" do
    let M ← string; XOFs.mapM fun H => do let ⟨h⟩ ← given (M.length < 2 ^ H.B); pure (Fips180.output (H.Hash M h)),
  op "private-key" do pure [truth (PermittedPrivateKey (← Rfc8017.privateKey (← rest)))],
  op "public-key" do pure [truth (PermittedPublicKey (← Rfc8017.publicKey (← rest)))],
  op "separator" do pure [truth (RecommendedSeparator (← bytes))],
  op "auxiliary-lengths" do
    let (n, a, b, c) := (← nat, ← nat, ← nat, ← residue)
    pure [truth (Auxiliary.PermittedProvable n a b), truth (Auxiliary.PermittedProbable n a b c)],
  op "covers" do pure [truth (TableB1.Covers (← nat) (← nat))],
  op "sieve-limit" do pure [truth (sieve.TypicalLimit (← nat))],
  op "Lucas-recommended" do pure [truth (Testing.RecommendedLucas ⟨none, false, 0, ← flag⟩ (← flag) (← flag))],
  op "prime-length" do pure [truth (RecommendedPrimeLength (← nat))],
  op "error" do pure [truth (TypicalError (← nat) (← nat))],
  op "CA-length" do pure [truth (RecommendedCALength (← nat) (← list nat))],
  op "base-point" do let ⟨_, D⟩ ← domain; pure [truth (ECDSA.PermittedBasePoint D)],
  op "ECDSA-length" do pure [truth (ECDSA.PermittedLength (← nat))],
  op "ECDSA-field" do pure [truth (ECDSA.PermittedField (← field))],
  op "ECDSA-CA-length" do pure [truth (ECDSA.RecommendedCALength (← nat) (← list nat))],
  op "digits" do pure [truth (trialDivision.RecommendedInput (← nat))],
  op "factor-base" do
    let (b, x) := (← list positive, ← nat)
    pure [truth (sieve.PermittedBase b x), truth (sieveProgression.PermittedDifference b x)],
  op "generator" do pure [truth (PermittedGenerator (← nat) (← nat))],
  op "output-size" do
    let (p, l) := (← nat, ← nat); pure [truth (PermittedOutputSize p l), truth (RecommendedOutputSize p l)],
  op "iterations" do
    let (l, s, a, n) := (← nat, ← nat, ← flag, ← nat)
    pure [if h : _ then truth (Testing.PermittedIterations ⟨none, false, n, false⟩ l s a h) else .fail],
  op "factor-inputs" do pure [truth (probablePrimeFactor.PermittedInputs (← nat) (← nat) (← nat) (← residue))],
  op "provable-lengths" do
    let (L, a, b) := (← nat, ← nat, ← nat)
    pure [truth (Provable_Prime_Construction.PermittedLengths L a b),
      truth (Provable_Prime_Construction.RecommendedLengths L a b)],
  op "len" do let a ← nat; pure (nats [len a, ceilLog2 a, octetLength a]),
  op "interval" do let n ← nat; pure [truth ((interval n [← value]).isSome)],
  op "reverseOctets" do pure [.bits (HashFunction.reverseOctets (← bits))],
  op "inverse" do pure (one (inverse (← nat) (← nat))),
  op "bitStringToInteger" do pure (nats [Fips186.bitStringToInteger (← bits)]),
  op "integerToBitString" do
    let (n, C) := (← nat, ← nat); pure [if h : _ then .bits (Fips186.integerToBitString n C h) else .fail],
  op "integerToOctetString" do
    let (C, L) := (← nat, ← nat); pure [if h : _ then .bytes (integerToOctetString C L h) else .fail],
  op "bitStringToOctetString" do pure [.bytes (bitStringToOctetString (← bits) (← positive))],
  op "perfectSquare" do
    let (C, X) := (← nat, ← nat); pure [if h : _ then truth (perfectSquare C X h) else .fail],
  op "perfectSquare-until" do
    let X := perfectSquare.until (← nat) (← nat) (← nat); pure [.int X.num, .int X.den],
  op "Jacobi" do let (a, n) := (← int, ← nat); pure [if h : _ then .int (Jacobi a n h) else .fail],
  op "sieve" do pure [.bits (sieve (← list positive) (← nat) (← nat))],
  op "sieveProgression" do pure [.bits (sieveProgression (← list positive) (← nat) (← nat) (← nat))],
  op "primesUpTo" do pure (nats ((primesUpTo (← nat)).map (·.val))),
  op "trialDivision" do pure [truth (trialDivision (← nat))],
  op "base" do let w ← nat; pure (two (← base w (← stream (fixed _)) (← nat))),
  op "MillerRabin" do
    let (w, n) := (← nat, ← nat)
    let b ← stream (fixed _)
    if h : _ then pure (truth (← MillerRabin w n b h) :: status (← EnhancedMillerRabin w n b h)) else pure [.fail],
  -- One round of each test with the base b.
  op "round" do
    let (w, b) := (← nat, ← nat)
    let ⟨h⟩ ← given _
    let b : Bases w := fun _ => bitsMsb (.ofNat _ b)
    pure [truth (← MillerRabin w 1 b h), truth ((← EnhancedMillerRabin w 1 b h) = .probablyPrime)],
  op "Lucas" do let C ← nat; pure [if h : _ then truth (Lucas C h) else .fail],
  op "Lucas-find" do let (C, i) := (← nat, ← nat); pure (if h : _ then [(Lucas.find C i h).elim (.int 0) .int] else [.fail]),
  op "Lucas-half" do let (A, C) := (← int, ← positive); pure [.int (Lucas.half A C), .int (Lucas.half' A C)],
  op "test" do
    let L ← nat
    let T : Testing := ⟨if h : _ then some ⟨L, h⟩ else none, ← flag, ← nat, ← flag⟩
    pure [truth T.limit.isSome, truth (← T.test counting (← nat))],
  op "TableB1" (pure (TableB1.flatMap fun ((a, b), (c, d, e), (f, g, h)) => nats [a, b, c, d, e, f, g, h])),
  op "TableA1" do
    let T := TableA1 (← nat) (← residue)
    let (a, b) := (← nat, ← nat)
    pure (nats [T.min, T.probable, T.provable] ++ [truth (T.Probable a b), truth (T.Provable a b)]),
  op "TableA1-default" do pure (nats [(TableA1 (← nat)).probable]),
  op "Table1" do pure (one (Table1 (← nat))),
  op "TableA2" (pure (TableA2.flatMap fun (a, b, c) => nats [a, b, c])),
  op "range" do let (L, x) := (← nat, ← nat); pure [.int (floorRoot L), truth (InRange L x)],
  op "residue" do pure [truth (← residue).isSome],
  op "oddOfLength" do
    let n ← nat; pure [truth ((oddOfLength n [← value]).isSome)],
  op "scan" do
    let T ← uses
    match ← probablePrimeFactor.scan (T [·]) (← nat) (← nat) (← nat) (← nat) (← residue) (← nat) (← nat) with
    | .toStep3 => pure (nats [0]) | .failure => pure [.fail] | .success Y => pure (nats [Y]),
  op "probablePrimeFactor" do
    let (T, r₁, r₂, nlen) := (← uses, ← positive, ← positive, ← nat)
    pure (two (← probablePrimeFactor r₁ r₂ nlen (← nat) (← residue) ((← starts T nlen) []))),
  op "acceptable" do pure [truth (Provable_Prime_Construction.acceptable (← nat) (← nat) (← nat))],
  op "valid" do let x ← nat; pure [truth (validLength x), truth (validExponent x)],
  op "close" do pure [truth (close (← nat) (← nat) (← nat))],
  op "criteria" do pure [truth (criteria (← nat) (← nat) (← nat) (← nat) (← nat))],
  op "privateExponent" do pure (one (privateExponent (← nat) (← nat) (← nat) (← nat))),
  op "crt" do
    let (nlen, e, p, q) := (← nat, ← nat, ← nat, ← nat)
    let d ← privateExponent nlen e p q
    pure (truth (criteria nlen e p q d) :: nats [p * q, d % (p - 1), d % (q - 1), ← inverse (q % p) p]),
  op "Auxiliary" do pure [truth (Auxiliary (← nat) (← nat) (← nat))],
  op "getSeed" do
    let (nlen, s, X) := (← nat, ← nat, ← string)
    pure (if h : _ then one ((getSeed nlen s (.ofNat X.length (natOfBitsMsb X)) h).map BitVec.toNat) else [.fail, .fail]),
  op "adjust" do pure (nats [adjust (← residue) (← nat)]),
  op "probableP" do
    let (T, nlen) := (← uses, ← nat)
    pure (one (← probableP nlen (← nat) (← residue) (← candidates T [] nlen) (← nat) (← nat))),
  op "probableQ" do
    let (T, nlen) := (← uses, ← nat)
    pure (one (← probableQ nlen (← nat) (← residue) (← nat) (← candidates T [] nlen) (← nat) (← nat))),
  op "probablePrimes" do
    let (T, nlen, e, a, b) := (← uses, ← nat, ← nat, ← residue, ← residue)
    let (p, q) := (← candidates T [0] nlen, ← candidates T [1] nlen)
    if h : _ then pure (two (← probablePrimes nlen e a b p q h)) else pure [.fail, .fail],
  op "firstPrime" do let T ← uses; pure (nats [← firstPrime (T [·]) (← positive) 0]),
  op "search" do let (T, n) := (← uses, ← nat); pure (nats [← (search T [] (← oddOfLength n)).prime]),
  op "probableWithProbable" do
    let (A, T, nlen, e, a, b) := (← uses, ← uses, ← nat, ← nat, ← residue, ← residue)
    let (n₁, n₂, n₃, n₄) := (← nat, ← nat, ← nat, ← nat)
    let (X₁, X₂, X) := (← oddOfLength n₁, ← oddOfLength n₂, ← starts T nlen)
    let (Y₁, Y₂, Y) := (← stream (oddOfLength n₃), ← stream (oddOfLength n₄), ← stream (starts T nlen))
    if h : _ ∧ _ then pure (two (← probableWithProbable nlen e a b (search A [0] X₁) (search A [1] X₂) (X [0])
      (fun k => search A [2, k] (Y₁ k)) (fun k => search A [3, k] (Y₂ k)) (fun k => Y k [k + 1]) h.1 h.2))
    else pure [.fail, .fail],
  op "actualSaltLength" do pure (one (actualSaltLength (← bytes))),
  op "extract" do
    let (n, EM) := (← nat, ← bytes)
    pure ([extractRightmost n EM, extractAfterPadding n EM].map (·.elim .fail .bytes)),
  op "modularReduction" do
    let (X, n, a, b) := (← bits, ← nat, ← int, ← nat)
    pure (if h : _ then inInterval (modularReduction X n (a / b) h) else [.fail, .fail]),
  op "discard" do pure (inInterval (Fips186.discard (← bits) (← nat))),
  op "secretExtraBits" do let (n, t) := (← nat, ← nat); pure (inInterval (secretExtraBits n t (← returned _))),
  op "secretRejection" do let n ← nat; pure (inInterval (secretRejection n (← returned _))),
  op "e" do let (n, H) := (← nat, ← bits); pure (nats [ECDSA.sign.e n H, ECDSA.verify.e n H])]

def primes : List Op :=
  seeded "hashSum" (fun H _ _ s => do
    let n ← nat; pure (.bits (Hash H s) :: nats [iterations H n, hashSum H s (iterations H n)])) ++
  seeded "ST" (fun H _ _ s => do pure (prime (ST_Random_Prime H (← nat) s))) ++
  seeded "ST-short" (fun H _ _ s => do pure (prime (ST_Random_Prime.short H (← nat) s (← nat)))) ++
  seeded "ST-long" (fun H _ _ s => do
    pure (prime (ST_Random_Prime.long H (← nat) (← positive) (← nat) (← nat) s (← nat)))) ++
  seeded "provable-search" (fun H _ _ s => do
    pure (two ((Provable_Prime_Construction.search H (← nat) (← nat) (← positive) (← positive) (← positive) (← nat)
      (← nat) s (← nat)).map fun (p, s) => (p, s.toNat)))) ++
  seeded "provable-construct" (fun H _ _ s => do
    pure (four (Provable_Prime_Construction.construct H (← nat) (← nat) (← nat) s (← nat)))) ++
  seeded "provable" (fun H _ _ s => do pure (four (Provable_Prime_Construction H (← nat) (← nat) (← nat) s (← nat)))) ++
  seeded "provableQ" (fun H _ _ s => do pure (one (← provableQ H (← nat) (← nat) (← nat) (← nat) (← nat) s))) ++
  seeded "provablePrimes" (fun H _ _ s => do
    let (nlen, e, strength) := (← nat, ← nat, ← nat)
    if h : _ then pure (two (← provablePrimes H nlen e strength s h)) else pure [.fail, .fail]) ++
  seeded "provableWithProvable" (fun H _ _ s => do
    let (nlen, e, strength, n₁, n₂, n₃, n₄) := (← nat, ← nat, ← nat, ← nat, ← nat, ← nat, ← nat)
    if h : _ ∧ _ then pure (two (← provableWithProvable H nlen e strength s n₁ n₂ n₃ n₄ h.1 h.2))
    else pure [.fail, .fail]) ++
  seeded "probableWithProvable" (fun H _ _ s => do
    let (T, nlen, e, strength, a, b) := (← uses, ← nat, ← nat, ← nat, ← residue, ← residue)
    let (n₁, n₂, n₃, n₄, X, Y) := (← nat, ← nat, ← nat, ← nat, ← starts T nlen, ← stream (starts T nlen))
    if h : _ ∧ _ then
      pure (two (← probableWithProvable H nlen e strength s a b n₁ n₂ n₃ n₄ (X [0]) (fun k => Y k [k + 1]) h.1 h.2))
    else pure [.fail, .fail])

open Standards.Rfc8017 (MGF MGF1) in
/-- The mask generation function is 0 for MGF1 with the same hash function, or 128 or 256 for SHAKE. -/
def mgf (H : HashFunction) : Reader MGF := do
  match ← nat with
  | 0 => pure (MGF1 H.bytes) | 128 => pure MGF_SHAKE128 | 256 => pure MGF_SHAKE256 | _ => failure

def rsa : List Op :=
  family "masks" (fun H => do
    let (X, n) := (← bytes, ← nat); pure ((maskFunctions H).map fun MGF => Rfc8017.octets (MGF X n))) ++
  family "PSS-sign" (fun H => do
    let (MGF, sLen, M) := (← mgf H, ← nat, ← bytes)
    let salt ← Rfc8017.rbg sLen (← value)
    let K ← Rfc8017.privateKey (← rest)
    pure (if h : _ then [Rfc8017.octets (RSASSA_PSS_SIGN H MGF sLen K M salt h)] else [.fail, .fail])) ++
  family "PSS-verify" (fun H => do
    let (MGF, sLen, M, S) := (← mgf H, ← nat, ← bytes, ← bytes)
    let P ← Rfc8017.publicKey (← rest)
    pure [if h : _ then truth (RSASSA_PSS_VERIFY H MGF sLen P M S h) else .fail]) ++
  family "recoveredDB" (fun H => do
    let (MGF, S) := (← mgf H, ← bytes)
    pure [(recoveredDB H MGF (← Rfc8017.publicKey (← rest)) S).elim .fail .bytes]) ++
  family "recoveredHash" (fun H => do
    let (id, EM) := (← list nat, ← bytes)
    pure (one (expectedLength H id) ++
      [extractRightmost, extractAfterPadding].map fun way => (recoveredHash H way id EM).elim .fail .bytes)) ++
  -- Verification by decoding, and that of RFC 8017.
  family "PKCS1-verify" (fun H => do
    let (id, M, S) := (← list nat, ← bytes, ← bytes)
    let P ← Rfc8017.publicKey (← rest)
    let ⟨h⟩ ← given (M.length < H.bytes.max)
    let k := Standards.Rfc8017.k P.n
    let EM := Standards.Rfc8017.RSAVP1 P (natOfBytesBE S) >>= (Standards.Rfc8017.I2OSP · k)
    pure [truth (S.length = k ∧ EM >>= (recoveredHash H extractAfterPadding id ·) = some (H.bytes M h)),
      truth (Standards.Rfc8017.RSASSA_PKCS1_V1_5_VERIFY H.bytes id P M S = some true)])

def keyPair {K : Fq} {n : Nat} (x : Option (Interval n × Point K)) : List Value :=
  orFail (fun (d, Q) => .int d.val :: showPoint Q) x

/-- A function with the given value on every message, for vectors that give the hash value. -/
def constant : Reader HashFunction := do
  let X ← bytes
  let (v, ⟨h⟩) := (← vector? (8 * X.length) (bitsOfBytesMsb X), ← given _)
  pure ⟨128, X.length, fun _ _ => v, h⟩

def ecdsa : List Op :=
  family "hash" (fun H => do
    let M ← string
    let ⟨h⟩ ← given (M.length < 2 ^ H.B)
    pure [Fips180.output (H.Hash M h), .int H.B, .int H.hashlen]) ++
  family "hash-bytes" (fun H => do
    let M ← bytes
    let ⟨h⟩ ← given (M.length < H.bytes.max)
    pure [.bytes (H.bytes M h)]) ++
  family "fill" (fun H => do
    let (V, T) := secretDeterministic.fill H (← nat) (← octets _) (← octets _) []
    pure [.bytes V, Fips180.output T]) ++
  family "while" (fun H => do
    let (n, nlen, K, V) := (← nat, ← nat, ← octets _, ← octets _)
    let ⟨h⟩ ← given _
    pure (nats [← secretDeterministic.while H n nlen K V h])) ++
  family "secretDeterministic" (fun H => do
    let n ← positive
    let (d, X) := (← interval n, ← vector? _ (← string))
    let ⟨h⟩ ← given _
    pure (nats [← secretDeterministic H n d X h])) ++
  onDomain "keyPairExtraBits" (fun D => do
    let (t, l) := (← nat, ← nat)
    let X ← returned l
    pure (if h : _ then keyPair (keyPairExtraBits D t X h) else [.fail, .fail])) ++
  onDomain "keyPairRejection" (fun D => do pure (keyPair (keyPairRejection D (← returned _)))) ++
  onDomain "key" (fun {K} D => do pure [truth (ECDSA.RecommendedKey D (← point K))]) ++
  onDomain "valid-pair" (fun {K} D => do pure [truth (ECDSA.ValidPair D (← interval _) (← point K))]) ++
  onDomain "pair" (fun D => do pure (two (ECDSA.sign.pair D (← interval _) (← nat) (← interval _)))) ++
  onDomain "digest-sign" (fun D => do
    let (H, d, k) := (← constant, ← interval _, ← stream (interval _))
    pure (two (← ECDSA.sign D H [] d k (Nat.two_pow_pos _)))) ++
  onDomain "digest-verify" (fun {K} D => do
    pure [truth (ECDSA.verify D (← constant) [] (← int) (← int) (← point K) (Nat.two_pow_pos _))]) ++
  hashes.flatMap fun (s, H) =>
    onDomain s!"ECDSA-sign-{s}" (fun D => do
      let (M, d, k) := (← string, ← interval _, ← stream (interval _))
      let ⟨h⟩ ← given _
      pure (two (← ECDSA.sign D H M d k h))) ++
    onDomain s!"ECDSA-deterministic-{s}" (fun D => do
      let (M, d) := (← string, ← interval _)
      let ⟨h⟩ ← given _
      pure (two (← ECDSA.signDeterministic D H M d h))) ++
    onDomain s!"ECDSA-verify-{s}" (fun {K} D => do
      let (M, r, s, Q) := (← string, ← int, ← int, ← pair)
      let ⟨h⟩ ← given _
      let some Q := Q.mapM fun (x, y) => do pure (← K.ofNat? x, ← K.ofNat? y) | pure [truth false]
      pure [truth (ECDSA.verify D H M r s Q h)])

def eddsa (name : String) (E : EdDSA) : List Op :=
  let context : Reader Rfc8032.Context := such bytes _
  let equation : Reader Rfc8032.Equation := do pure (if ← flag then .multiplied else .plain)
  [op s!"{name}-parameters" (pure (nats [E.p, E.D.n, E.c, E.b])),
   op s!"{name}-strength" (pure (nats [E.requested_security_strength])),
   op s!"{name}-encode" do pure [.bytes (E.encode (← affine E.p))],
   op s!"{name}-decode" do pure (shown (E.decode (← octets _))),
   op s!"{name}-root" do pure (root (EdDSA.TonelliShanks.root E (← gf _) (← gf _))),
   op s!"{name}-expand" do
     let h := E.H (← octets _); pure [.bits h, .int (E.s h), .bytes (E.hdigest2 h)],
   op s!"{name}-s" do pure [.int (E.s (← vector? _ (bitsOfBytesLsb (← bytes))))],
   op s!"{name}-keyPair" do
     pure (orFail (fun (d, Q) => [.bytes d, .bytes Q]) (E.keyPair (← Rfc8017.rbg _ (← value)))),
   op s!"{name}-valid" do
     let (d, Q) := (← octets _, ← octets _); pure [truth (E.ValidPair d Q), truth (E.ValidKey Q)],
   op s!"{name}-holds" do pure [truth (E.holds (← equation) (← nat) (← nat) (← affine E.p) (← affine E.p))],
   op s!"{name}-short" do let (n, M) := (← nat, ← bytes); pure [truth (E.Short n M)],
   op s!"{name}-sign" do
     let (M, d, Q, C) := (← bytes, ← octets _, ← octets _, ← context)
     let ⟨h⟩ ← given _
     pure [.bytes (if C.1 = [] then E.sign M d Q (hM := h) else E.sign M d Q C h)],
   op s!"{name}ph-sign" do
     let (M, d, Q, C) := (← bytes, ← octets _, ← octets _, ← context)
     let ⟨h⟩ ← given _
     pure [.bytes (if C.1 = [] then E.signPrehash M d Q (hM := h) else E.signPrehash M d Q C h)],
   op s!"{name}-verify" do
     let (e, M, S, Q, C) := (← equation, ← bytes, ← octets _, ← octets _, ← context)
     let ⟨h⟩ ← given _
     pure [truth (if C.1 = [] then E.verify e M S Q (hM := h) else E.verify e M S Q C h)],
   op s!"{name}ph-verify" do
     let (e, M, S, Q, C) := (← equation, ← bytes, ← octets _, ← octets _, ← context)
     let ⟨h⟩ ← given _
     pure [truth (if C.1 = [] then E.verifyPrehash e M S Q (hM := h) else E.verifyPrehash e M S Q C h)]]

def ops : List Op := numbers ++ primes ++ rsa ++ ecdsa ++ eddsa "Ed25519" .Ed25519 ++ eddsa "Ed448" .Ed448

end Run.Fips186
