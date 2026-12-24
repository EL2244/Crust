import Run.Rfc8017
import Standards.Rfc9497

/-! The name of an operation begins with the ciphersuite, and a mode is a number. Elements are written as their
encodings, and the identity is read as 0. Scalars are read as encodings or numbers. Lists come last, one after the
other. -/
namespace Run.Rfc9497
open Standards Standards.Rfc9497 Run.Rfc8017

variable (G : Ciphersuite) {m : Nat}

def element : Value → Option G.Element
  | .bytes x => do G.DeserializeElement (← vector? _ x)
  | .int 0 => some G.Identity
  | _ => none

def scalar : Value → Option G.Scalar
  | .bytes x => do G.DeserializeScalar (← vector? _ x)
  | .int (.ofNat x) => GF.ofNat? _ x
  | _ => none

def random (x : Value) : Option G.RandomScalar := do
  let x ← scalar G x
  if h : x = 0 then none else some ⟨x, h⟩

def proof : Value → Option (Proof G)
  | .bytes x => do DeserializeProof G (← vector? _ x)
  | _ => none

def input : Value → Option PrivateInput
  | .bytes x => if h : _ then some ⟨x, h⟩ else none
  | _ => none

def context : Value → Option Bytes
  | .int (.ofNat mode) => some (CreateContextString (.ofNat 8 mode) G.identifier)
  | .bytes x => some x
  | _ => none

/-- List `i` of `k` lists of the same positive length. -/
def part {α : Type} (f : Value → Option α) (k i : Nat) (x : List Value) : Option (Vector α ((x.length - 1) / k + 1)) := do
  vector? _ (← ((x.drop (x.length / k * i)).take (x.length / k)).mapM f)

def outElement (A : G.Element) : Value := octets (G.SerializeElement A)
def outScalar (s : G.Scalar) : Value := .bytes (G.SerializeScalar s)
def outProof (p : Proof G) : Value := .bytes (SerializeProof G p)
def truth (b : Option Bool) : Value := b.elim .fail fun b => bool b
def orFail {α : Type} (x : Option α) (f : α → List Value) : Option (List Value) := some (x.elim [.fail] f)

instance (k A B) (C D : Vector G.Element m) : Decidable (Statement G k A B C D) := by
  unfold Statement; infer_instance
instance (mode x) : Decidable (PermittedConfiguration mode x) := by unfold PermittedConfiguration; infer_instance
instance (c mode) : Decidable (PermittedContext G c mode) := by unfold PermittedContext; infer_instance
instance (sk pk) : Decidable (PermittedKeys G sk pk) := by unfold PermittedKeys; infer_instance
instance (x) : Decidable (PrefixFree x) := by unfold PrefixFree; infer_instance
instance (x) : Decidable (RecommendedInputs x) := by unfold RecommendedInputs; infer_instance

def suite (name : String) : List Op :=
  let (E, S, P) := (outElement G, outScalar G, outProof G)
  let (O, V, W) := ((SetupOPRFClient G).contextString, (SetupVOPRFClient G G.Identity).contextString,
    (SetupPOPRFClient G G.Identity).contextString)
  List.map (fun ((s, f) : Op) => (name ++ "-" ++ s, f)) [
  ("sizes", fun
    | [] => some [.bytes G.identifier, .int G.Order, .int G.Ne, .int G.Ns, .int G.Nh, .int (L G)]
    | _ => none),
  ("group", fun
    | [A, B, k] => do
      let (A, B, k) := (← element G A, ← element G B, ← scalar G k)
      some [E (A + B), E (-A), E (k * A), E (G.ScalarMultGen k), bool (A == B), bool (A + B + -B == A)]
    | _ => none),
  ("element", fun | [.bytes x] => do orFail (G.DeserializeElement (← vector? _ x)) ([E ·]) | _ => none),
  ("scalar", fun | [.bytes x] => do orFail (G.DeserializeScalar (← vector? _ x)) fun s => [.int s.val, S s] | _ => none),
  ("inverse", fun | [s] => do let s ← random G s; some [S (G.ScalarInverse s s.2)] | _ => none),
  ("HashToGroup", fun | [c, .bytes x] => do orFail (G.HashToGroup (← context G c) x) ([E ·]) | _ => none),
  ("HashToScalar", fun
    | [c, .bytes x] => do orFail (G.HashToScalar (← context G c) x) ([S ·])
    | [c, .bytes x, .bytes DST] => do orFail (G.HashToScalar (← context G c) x DST) ([S ·])
    | _ => none),
  ("Hash", fun | [.bytes x] => some [octets (G.Hash x)] | _ => none),
  ("composites", fun
    | c :: k :: B :: x => do
      let (c, B, C, D) := (← context G c, ← element G B, ← part (element G) 2 0 x, ← part (element G) 2 1 x)
      some ([ComputeCompositesFast G c (← scalar G k) B C D, ComputeComposites G c B C D].flatMap
        (·.elim [.fail] fun (M, Z) => [E M, E Z]))
    | _ => none),
  ("Statement", fun
    | k :: A :: B :: x => do
      some [bool (Statement G (← scalar G k) (← element G A) (← element G B) (← part (element G) 2 0 x)
        (← part (element G) 2 1 x))]
    | _ => none),
  ("GenerateProof", fun
    | c :: k :: A :: B :: r :: x => do
      orFail (GenerateProof G (← context G c) (← scalar G k) (← element G A) (← element G B) (← part (element G) 2 0 x)
        (← part (element G) 2 1 x) (← random G r)) ([P ·])
    | _ => none),
  ("VerifyProof", fun
    | c :: A :: B :: π :: x => do
      some [truth (VerifyProof G (← context G c) (← element G A) (← element G B) (← part (element G) 2 0 x)
        (← part (element G) 2 1 x) (← proof G π))]
    | _ => none),
  ("proof", fun
    | [.bytes x] => do orFail (DeserializeProof G (← vector? _ x)) fun π => [.int π.1.val, .int π.2.val, P π]
    | _ => none),
  ("setup", fun
    | [sk, pk] => do
      let (sk, pk) := (← scalar G sk, ← element G pk)
      some (.bytes O :: [SetupOPRFServer G sk, SetupVOPRFServer G sk, SetupPOPRFServer G sk].flatMap
        (fun c => [.bytes c.contextString, S c.key]) ++
        [SetupVOPRFClient G pk, SetupPOPRFClient G pk].flatMap fun c => [.bytes c.contextString, E c.key])
    | _ => none),
  ("GenerateKeyPair", fun | [sk] => do let (sk, pk) := GenerateKeyPair G (← random G sk); some [S sk, E pk] | _ => none),
  ("DeriveKeyPair", fun
    | [c, .bytes seed, info] => do
      orFail (DeriveKeyPair G (← context G c) (← vector? _ seed) (← input info)) fun (sk, pk) => [S sk, E pk]
    | _ => none),
  ("DeriveKeyPair-private", fun
    | [c, .bytes seed, info] => do orFail (DeriveKeyPair G (← context G c) (← vector? _ seed) (← input info)) ([S ·.1])
    | _ => none),
  ("PermittedContext", fun
    | [.bytes c, .int (.ofNat mode)] => some [bool (PermittedContext G c (.ofNat 8 mode))]
    | _ => none),
  ("PermittedKeys", fun | [sk, pk] => do some [bool (PermittedKeys G (← scalar G sk) (← element G pk))] | _ => none),
  ("Blind", fun
    | [c, x, r] => do orFail (OPRF.Blind G (← context G c) (← input x) (← random G r)) fun (r, A) => [S r, E A]
    | _ => none),
  ("Evaluate", fun | [c, sk, x] => do some [octets (OPRF.Evaluate G (← context G c) (← scalar G sk) (← input x))] | _ => none),
  ("OPRF-BlindEvaluate", fun | [sk, A] => do some [E (OPRF.BlindEvaluate G (← scalar G sk) (← element G A))] | _ => none),
  ("OPRF-Finalize", fun
    | [x, r, A] => do some [octets (OPRF.Finalize G (← input x) (← random G r) (← element G A))]
    | _ => none),
  ("VOPRF-BlindEvaluate", fun
    | [sk, pk, A, r] => do
      orFail (VOPRF.BlindEvaluate G V (← scalar G sk) (← element G pk) (← element G A) (← random G r))
        fun (B, π) => [E B, P π]
    | _ => none),
  ("VOPRF-Finalize", fun
    | [x, r, B, A, pk, π] => do
      some [octets (VOPRF.Finalize G V (← input x) (← random G r) (← element G B) (← element G A) (← element G pk)
        (← proof G π))]
    | _ => none),
  ("VOPRF-Batch-BlindEvaluate", fun
    | sk :: pk :: r :: x => do
      orFail (VOPRF.Batch.BlindEvaluate G V (← scalar G sk) (← element G pk) (← part (element G) 1 0 x) (← random G r))
        fun (B, π) => B.toList.map E ++ [P π]
    | _ => none),
  ("VOPRF-Batch-Finalize", fun
    | pk :: π :: x => do
      orFail (VOPRF.Batch.Finalize G V (← part input 4 0 x) (← part (random G) 4 1 x) (← part (element G) 4 2 x)
        (← part (element G) 4 3 x) (← element G pk) (← proof G π)) (·.toList.map (.bytes ·.toList))
    | _ => none),
  ("POPRF-Blind", fun
    | [x, info, pk, r] => do
      orFail (POPRF.Blind G W (← input x) (← input info) (← element G pk) (← random G r)) fun (r, A, T) => [S r, E A, E T]
    | _ => none),
  ("POPRF-BlindEvaluate", fun
    | [sk, A, info, r] => do
      orFail (POPRF.BlindEvaluate G W (← scalar G sk) (← element G A) (← input info) (← random G r))
        fun (B, π) => [E B, P π]
    | _ => none),
  ("POPRF-Finalize", fun
    | [x, r, B, A, π, info, T] => do
      some [octets (POPRF.Finalize G W (← input x) (← random G r) (← element G B) (← element G A) (← proof G π)
        (← input info) (← element G T))]
    | _ => none),
  -- Both steps of the client, for vectors that do not list tweakedKey.
  ("POPRF-client", fun
    | [x, info, pk, r, B, π] => do
      let (x, info) := (← input x, ← input info)
      let (r, A, T) ← POPRF.Blind G W x info (← element G pk) (← random G r)
      some [E A, octets (POPRF.Finalize G W x r (← element G B) A (← proof G π) info T)]
    | _ => none),
  ("POPRF-Batch-client", fun
    | info :: pk :: π :: x => do
      let (X, R, info) := (← part input 3 0 x, ← part (random G) 3 1 x, ← input info)
      let A ← (X.zip R).mapM fun (x, r) => do POPRF.Blind G W x info (← element G pk) r
      orFail (POPRF.Batch.Finalize G W X R (← part (element G) 3 2 x) (A.map (·.2.1)) (← proof G π) info A[0].2.2)
        (·.toList.map (.bytes ·.toList))
    | _ => none),
  ("POPRF-Evaluate", fun
    | [sk, x, info] => do some [octets (POPRF.Evaluate G W (← scalar G sk) (← input x) (← input info))]
    | _ => none),
  ("POPRF-Batch-BlindEvaluate", fun
    | sk :: info :: r :: x => do
      orFail (POPRF.Batch.BlindEvaluate G W (← scalar G sk) (← part (element G) 1 0 x) (← input info) (← random G r))
        fun (B, π) => B.toList.map E ++ [P π]
    | _ => none),
  ("POPRF-Batch-Finalize", fun
    | π :: info :: T :: x => do
      orFail (POPRF.Batch.Finalize G W (← part input 4 0 x) (← part (random G) 4 1 x) (← part (element G) 4 2 x)
        (← part (element G) 4 3 x) (← proof G π) (← input info) (← element G T)) (·.toList.map (.bytes ·.toList))
    | _ => none),
  ("rejection", fun x => do
    let x ← x.mapM (rbg G.Ns)
    some [(← rejectionSampling G (x[·]?.join)).elim .fail (S ·)]),
  ("without-rejection", fun
    | [.int (.ofNat b), .int (.ofNat x)] => some [if h : _ then S (withoutRejection G b (.ofNat b x) h) else .fail]
    | _ => none),
  ("extra", fun
    | [x] => do
      let x ← rbg _ x
      if h : _ then some [(extraRandomBits G x).elim .fail S, (extraRandomBitsNonzero G x h).elim .fail (S ·)] else none
    | _ => none)]

/-- ristretto255 with hashes that reach the rare cases. An input that begins with 0xff maps to the identity. A
string whose last byte is less than the sum of the first two maps to zero under a tag that begins with `D`. -/
def rare : Ciphersuite := { ristretto255.suite with
  hashToGroup x DST := if x.head? = some 0xff then some ristretto255.suite.Identity else ristretto255.suite.hashToGroup x DST
  hashToScalar x DST :=
    if DST.head? = some 0x44 ∧ x.getLast!.toNat < x[0]!.toNat + x[1]!.toNat then some 0
    else ristretto255.suite.hashToScalar x DST }

def ops : List Op :=
  suite ristretto255.suite "ristretto255" ++ suite decaf448.suite "decaf448" ++ suite P256.suite "P256" ++
  suite P384.suite "P384" ++ suite P521.suite "P521" ++ suite rare "rare" ++ [
  ("context", fun | [.int (.ofNat mode), .bytes x] => some [.bytes (CreateContextString (.ofNat 8 mode) x)] | _ => none),
  -- A string of this many bytes is a PrivateInput, is a PublicInput and is within the limit.
  ("length", fun
    | [.int (.ofNat n)] =>
      let x := List.replicate n 0
      let a : Option PrivateInput := if h : _ then some ⟨x, h⟩ else none
      let b : Option PublicInput := if h : _ then some ⟨x, h⟩ else none
      some [bool a.isSome, bool b.isSome, bool (WithinLimit x)]
    | _ => none),
  ("close", fun | [.int (.ofNat p), .int (.ofNat b)] => some [bool (CloseToPower p b)] | _ => none),
  ("PermittedConfiguration", fun
    | [.int (.ofNat mode), .bytes x] => some [bool (PermittedConfiguration (.ofNat 8 mode) x)]
    | _ => none),
  ("PrefixFree", fun x => do some [bool (PrefixFree (← x.mapM fun | .bytes x => some x | _ => none))]),
  ("higherLevel", fun | [] => some (higherLevel.map (.bytes ·.identifier)) | _ => none),
  -- Each byte of a string is one input of an application.
  ("RecommendedInputs", fun x => do
    some [bool (RecommendedInputs (← x.mapM fun | .bytes x => some (x.map ([·])) | _ => none))])]

end Run.Rfc9497
