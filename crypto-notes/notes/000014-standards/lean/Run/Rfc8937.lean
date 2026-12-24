import Run.Rfc2104
import Standards.Rfc8032
import Standards.Rfc8937

/-!
The name of an operation ends with the hash function of HKDF, and its first argument chooses `Sig` and `H`. With 0,
the signature is `sk` followed by `tag1`, and `H` is the hash function of HKDF. With 1, `Sig` is Ed25519 and `H` is
SHA-512. With a string, the signature is as with 0, and `H` gives that string, on fewer than 100 bytes more than twice its length.
The failure of the CSPRNG is `fail`, and a precondition that does not hold is -1.
-/
namespace Run.Rfc8937
open Standards Standards.Rfc8937 Rfc2104

def ed25519 (sk m : Bytes) : Bytes :=
  match vector? 32 sk with
  | some sk => if h : _ then Rfc8032.Ed25519.sign .Ed25519 sk m h else []
  | none => []

def choose (Hash : Hash) : Value → Option ((Bytes → Bytes → Bytes) × Standards.Hash)
  | .int 0 => some ((· ++ ·), Hash)
  | .int 1 => some (ed25519, Fips180.SHA512.bytes)
  | .bytes x => do
    let d ← vector? x.length x
    if h : _ then some ((· ++ ·), ⟨x.length, x.length, 100 + 2 * x.length, fun _ _ => d, h⟩) else none
  | _ => none

def random (L : Nat) : Value → Option (RBG L)
  | .bytes G => some <$> vector? L G
  | .fail => some none
  | _ => none

def output (r : Option (Option Bytes)) : List Value := [r.elim (.int (-1)) (·.elim .fail .bytes)]

instance {Sig : Bytes → Bytes → Bytes} {H Hash h x n} : Decidable ((Wrapper.HKDF Sig H Hash h).Takes x n) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The invocations, and `some none` if a precondition does not hold. -/
def invocations (W : Wrapper Bytes Bytes) [∀ x n, Decidable (W.Takes x n)] :
    List Value → Option (Option (List (Invocation W)))
  | [] => some (some [])
  | G :: .bytes tag2 :: .int (.ofNat n) :: rest => do
    let (G, rest) := (← random W.L G, ← invocations W rest)
    some (if h : _ ∧ _ then (⟨G, tag2, n, h.1, h.2⟩ :: ·) <$> rest else none)
  | _ => none

def uses : List Value → Option (List (Use Bytes Bytes 1))
  | [] => some []
  | .bytes G :: .bytes tag1 :: .bytes sk :: .bytes tag2 :: rest => do some (⟨← vector? 1 G, tag1, sk, tag2⟩ :: (← uses rest))
  | _ => none

def ops : List Op :=
  family "wrapper" (fun Hash => fun
    | [c, .bytes sk, .bytes tag1, G, .bytes tag2, .int (.ofNat n)] => do
      let (Sig, H) ← choose Hash c
      let G ← random Hash.L G
      some (output (if h : _ then
        if h' : _ ∧ _ then some (((Wrapper.HKDF Sig H Hash h).G' sk tag1 G tag2 n h'.1 h'.2).map Vector.toList) else none
      else none))
    | _ => none) ++
  family "TLS" (fun Hash => fun
    | [c, .bytes sk, .bytes tag1, G, .bytes tag2, .int (.ofNat n)] => do
      let (Sig, H) ← choose Hash c
      let G ← random Hash.L G
      some (output (if h : _ ∧ _ then some ((TLS.G' Sig H Hash sk tag1 G tag2 n h.1 h.2).map Vector.toList) else none))
    | _ => none) ++
  family "concatenated" (fun Hash => fun
    | c :: .bytes sk :: .bytes tag1 :: calls => do
      let (Sig, H) ← choose Hash c
      if h : _ then
        let W := Wrapper.HKDF Sig H Hash h
        some (output ((← invocations W calls).bind fun calls =>
          if h : _ ∧ _ then some (W.concatenated sk tag1 calls h.1 h.2) else none))
      else none
    | _ => none) ++ [
  ("bounded", fun
    | [.int (.ofNat L), .bytes tag2, .int (.ofNat n)] => some [.bits [Bounded L tag2 n]]
    | _ => none),
  -- Other uses of the key allow the messages that begin with the second argument.
  ("tag1", fun
    | .bytes tag1 :: .bytes form :: args => do
      some [.bits [RecommendedTag1 tag1 (← args.mapM fun | .bytes x => some x | _ => none) (form <+: ·)]]
    | _ => none),
  ("nonces", fun args => do some [.bits [Nonces (← uses args)]]),
  ("timer", fun args => do some [.bits [RecommendedTimer (← uses args)]]),
  ("key", fun
    | .bytes sk :: args => do
      some [.bits [Rfc8937.RecommendedKey sk (← args.mapM fun | .bytes x => some x | _ => none)]]
    | _ => none),
  -- The first `k` uses are those of one contender.
  ("apart", fun
    | .int (.ofNat k) :: args => do let u ← uses args; some [.bits [Apart (u.take k) (u.drop k)]]
    | _ => none)]

end Run.Rfc8937
