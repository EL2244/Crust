import Run.Value
import Standards.Rfc9497Second

/-! Elements, scalars and proofs are given serialized. An error is `fail` with its place in the list of errors. The name
of an operation ends in the suite. -/
namespace Run.Rfc9497Second
open Standards Standards.Rfc9497Second Standards.Rfc9497Second.Context

def upto (n : Nat) : Value → Option (Upto n)
  | .bytes x => if h : _ then some ⟨x, h⟩ else none
  | _ => none

def mode : Value → Option Mode
  | .int i => [Mode.oprf, .voprf, .poprf].find? fun m => (m.value.toNat : Int) = i
  | _ => none

def failure (e : Error) : List Value :=
  [.fail, .int ([Error.verify, .deserialize, .inputValidation, .invalidInput, .inverse, .deriveKeyPair].idxOf e)]

def result (x : Except Error (List Value)) : Option (List Value) := some (match x with | .ok v => v | .error e => failure e)

def batch {α β : Type} (l : List α) (f : (m : Nat) → [Batch m] → Vector α m → β) : Option β :=
  if h : 0 < l.length ∧ l.length ≤ 2 ^ 16 then some (@f _ ⟨h.1, h.2⟩ (Sec1.whole l)) else none

def range : Value → Option Range
  | .int 0 => some .fromZero
  | .int 1 => some .fromOne
  | _ => none

def rbg (n : Nat) : Value → Option (RBG n)
  | .bytes x => some <$> vector? n x
  | .fail => some none
  | _ => none

section
variable {p : Nat} [NeZero p] {G : Type} [Zero G] [Add G] [SMul (GF p) G] [DecidableEq G] (X : Suite (GF p) G)

instance {m : Nat} (x : Statement G m) (k : GF p) : Decidable (x.Holds k) := by unfold Statement.Holds; infer_instance

def scalar : Value → Option (GF p)
  | .bytes x => (X.deserializeScalar x).toOption
  | _ => none

def nonZero (v : Value) : Option (NonZero (GF p)) := do
  let s ← scalar X v
  if h : s ≠ 0 then some ⟨s, h⟩ else none

def element : Value → Option G
  | .bytes x => (X.deserializeElement x).toOption
  | _ => none

def shown (A : G) : Value := .bytes (X.serializeElement A)
def keys (k : KeyPair (GF p) G) : List Value := [.bytes (X.serializeScalar k.skS), shown X k.pkS]

def pending : List Value → Option (List (Blinded (GF p) G × G))
  | [] => some []
  | input :: blind :: blinded :: evaluated :: rest => do
    some ((⟨← upto _ input, ← nonZero X blind, ← element X blinded⟩, ← element X evaluated) :: (← pending rest))
  | _ => none

def pairs : List Value → Option (List (G × G))
  | [] => some []
  | C :: D :: rest => do some ((← element X C, ← element X D) :: (← pairs rest))
  | _ => none

def response {m : Nat} (Γ : Context (GF p) G) (r : Vector G m × Proof (GF p)) : List Value :=
  r.1.toList.map (shown X) ++ [.bytes (Γ.serializeProof r.2)]

def outputs {m n : Nat} (v : Vector (Vector Byte n) m) : List Value := v.toList.map (.bytes ·.toList)

def suite (name : String) : List Op :=
  let client := (X.setupClient .oprf ()).toContext
  List.map (fun ((s, f) : Op) => (s ++ "-" ++ name, f)) [
  ("context", fun | [m] => do some [.bytes (Context.string ⟨X, ← mode m⟩)] | _ => none),
  ("sizes", fun
    | [] => some [.int p, .int X.Ne, .int X.Ns, .int X.Nh, .int (extraLength p), .int (extraLength' p)]
    | _ => none),
  ("element", fun | [.bytes x] => result ((fun A => [shown X A]) <$> X.deserializeElement x) | _ => none),
  ("scalar", fun
    | [.bytes x] => result ((fun s => [.int s.val, .bytes (X.serializeScalar s)]) <$> X.deserializeScalar x)
    | _ => none),
  ("proof", fun | [.bytes x] => result ((fun π => [.int π.c.val, .int π.s.val]) <$> client.deserializeProof x) | _ => none),
  ("generate", fun | [sk] => do some (keys X (X.generateKeyPair (← nonZero X sk))) | _ => none),
  ("derive", fun
    | [m, .bytes seed, info] => do result (keys X <$> deriveKeyPair ⟨X, ← mode m⟩ (← vector? 32 seed) (← upto _ info))
    | _ => none),
  ("secret", fun
    | [.bytes seed, info] => do result ((keys X · |>.take 1) <$> deriveKeyPair client (← vector? 32 seed) (← upto _ info))
    | _ => none),
  ("deriveFrom", fun
    | [m, seed, info] => do result (keys X <$> deriveFrom ⟨X, ← mode m⟩ (← upto _ seed) (← upto _ info))
    | _ => none),
  ("composites", fun
    | m :: k :: A :: B :: rest => do
      let (Γ, k, A, B) : Context (GF p) G × _ := (⟨X, ← mode m⟩, ← scalar X k, ← element X A, ← element X B)
      batch (← pairs X rest) fun _ _ l =>
        let x : Statement G _ := ⟨A, B, l.map (·.1), l.map (·.2)⟩
        let (M, Z) := Γ.composites x
        let (M', Z') := Γ.compositesFast k x
        [M, Z, M', Z'].map (shown X) ++ [.bits [decide (x.Holds k)]]
    | _ => none),
  ("blind", fun
    | [m, input, r] => do
      result ((fun x => [shown X x.element]) <$> blind ⟨X, ← mode m⟩ (← upto _ input) (← nonZero X r))
    | _ => none),
  ("evaluate", fun
    | [m, sk, input] => do
      let server := X.setupServer (← mode m) (← scalar X sk)
      result ((fun y => [.bytes y]) <$> OPRF.evaluate server.toContext server.skS (← upto _ input))
    | _ => none),
  ("OPRF.blindEvaluate", fun
    | [sk, blinded] => do some [shown X (OPRF.blindEvaluate (← scalar X sk) (← element X blinded))]
    | _ => none),
  ("OPRF.finalize", fun args => do
    let [(x, evaluated)] ← pending X args | none
    some [.bytes (OPRF.finalize client x evaluated)]),
  ("VOPRF.blindEvaluate", fun
    | sk :: pk :: r :: rest => do
      let (server, pk, r) := (X.setupServer .voprf (← scalar X sk), ← element X pk, ← nonZero X r)
      batch (← rest.mapM (element X)) fun _ _ l =>
        response X client (VOPRF.blindEvaluate server.toContext ⟨server.skS, pk⟩ l r)
    | _ => none),
  ("VOPRF.finalize", fun
    | pk :: .bytes π :: rest => do
      let pk ← element X pk
      let Γ := (X.setupClient .voprf pk).toContext
      (batch (← pending X rest) fun _ _ l => result do
        return outputs (← VOPRF.finalize Γ (l.map (·.1)) (l.map (·.2)) pk (← Γ.deserializeProof π))).join
    | _ => none),
  ("POPRF.blind", fun
    | [input, info, pk, r] => do
      result ((fun (x, key) => [shown X x.element, shown X key]) <$>
        POPRF.blind ⟨X, .poprf⟩ (← upto _ input) (← upto _ info) (← element X pk) (← nonZero X r))
    | _ => none),
  ("POPRF.blindEvaluate", fun
    | sk :: info :: r :: rest => do
      let (sk, info, r) := (← scalar X sk, ← upto _ info, ← nonZero X r)
      (batch (← rest.mapM (element X)) fun _ _ l =>
        result (response X client <$> POPRF.blindEvaluate ⟨X, .poprf⟩ sk l info r)).join
    | _ => none),
  ("POPRF.finalize", fun
    | key :: info :: .bytes π :: rest => do
      let (key, info) := (← element X key, ← upto _ info)
      (batch (← pending X rest) fun _ _ l => result do
        return outputs (← POPRF.finalize ⟨X, .poprf⟩ (l.map (·.1)) (l.map (·.2)) (← client.deserializeProof π) info key)).join
    | _ => none),
  ("POPRF.client", fun
    | pk :: info :: .bytes π :: rest => do
      let (pk, info) := (← element X pk, ← upto _ info)
      (batch (← pending X rest) fun _ _ l => result do
        let key ← POPRF.tweakedKey ⟨X, .poprf⟩ pk info
        return outputs (← POPRF.finalize ⟨X, .poprf⟩ (l.map (·.1)) (l.map (·.2)) (← client.deserializeProof π) info key)).join
    | _ => none),
  ("POPRF.evaluate", fun
    | [sk, input, info] => do
      result ((fun y => [.bytes y]) <$> POPRF.evaluate ⟨X, .poprf⟩ (← scalar X sk) (← upto _ input) (← upto _ info))
    | _ => none),
  ("rejection", fun
    | R :: draws => do
      let draws ← draws.mapM (rbg X.Ns)
      let s ← X.rejectionSampling (← range R) fun i => draws[i]?.join
      some [s.elim .fail (.int ·.val)]
    | _ => none),
  ("extra", fun
    | [R, random] => do
      let (R, random) := (← range R, ← rbg _ random)
      some ([natOfBytesBE, natOfBytesLE].map fun f => (withExtraBits p R f random).elim .fail (.int ·.val))
    | _ => none),
  ("near", fun
    | [.int (.ofNat b), .int (.ofNat x)] =>
      if h : x < 2 ^ b then some [if h' : _ then .int (withoutRejection p ⟨x, h⟩ h').val else .fail] else none
    | _ => none)]

end

instance : SMul (GF 11) (GF 11) := ⟨(· * ·)⟩

/-- A group of order 11, in which the errors occur. A message whose last byte is not above its first hashes to 0. -/
def toy : Suite (GF 11) (GF 11) :=
  let H (tag : Tag) (x : Message) := natOfBytesBE (xmd Fips180.SHA256.bytes 4 tag x)
  { identifier := (literal "toy").within
    generator := 2
    hashToGroup tag x := .ofNat _ (H tag x)
    hashToScalar tag x := if x.val.headD 0 < x.val.getLastD 0 then .ofNat _ (H tag x) else 0
    Ne := 1
    Ns := 2
    Nh := 32
    serializeElement A := (exactly (A.bytesLE 1)).within
    element? buf := GF.ofNat? _ (natOfBytesLE buf)
    serializeScalar s := s.bytesLE 2
    scalar? buf := GF.ofNat? _ (natOfBytesLE buf)
    hash x := fixed Fips180.SHA256.bytes x }

def ops : List Op :=
  suite ristretto255.suite "ristretto255-SHA512" ++ suite decaf448.suite "decaf448-SHAKE256" ++
  suite P256.suite "P256-SHA256" ++ suite P384.suite "P384-SHA384" ++ suite P521.suite "P521-SHA512" ++
  suite toy "toy" ++ [
  ("framed", fun
    | [.int (.ofNat n)] => do
      let x : Input ← upto _ (.bytes (.replicate n 7))
      some [.bytes ((framed x).val.take 3), .int (framed x).val.length, .bits [decide (WithinLimit x)]]
    | _ => none),
  ("lengths", fun | [.int (.ofNat p)] => some [.int (extraLength p), .int (extraLength' p)] | _ => none)]

end Run.Rfc9497Second
