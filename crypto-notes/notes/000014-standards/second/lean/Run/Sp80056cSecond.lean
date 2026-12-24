import Run.Sp800108Second
import Standards.Sp80056cSecond

/-! Values are given as in Run/Sp800108Second.lean. A salt that is left out is `-1`, and so is the choice
`H_outputBits = L`. Errors of the expansion are numbered from 11. -/
namespace Run.Sp80056cSecond
open Standards Standards.Sp80056cSecond Run.Sp800108Second
open Standards.Sp800108Second (Variant Mode)

def hashes : List (String × SHA) := [
  ("SHA-1", .SHA1), ("SHA2-224", .SHA224), ("SHA2-256", .SHA256), ("SHA2-512/224", .SHA512_224),
  ("SHA2-512/256", .SHA512_256), ("SHA2-384", .SHA384), ("SHA2-512", .SHA512), ("SHA3-224", .SHA3_224),
  ("SHA3-256", .SHA3_256), ("SHA3-384", .SHA3_384), ("SHA3-512", .SHA3_512)]

def salt? : Value → Option (Option Bytes)
  | .int (-1) => some none
  | .bytes s => some (some s)
  | _ => none

def nonNull (default_salt : Salt) (v : Value) : Option Salt := do
  match ← salt? v with
  | none => some default_salt
  | some s => if h : _ then some ⟨s, h⟩ else none

def choice : Int → Option Choice
  | .ofNat n => if h : _ then some (.fixed n h) else none
  | _ => some .L

/-- An option from the choice of `H_outputBits` and an agreed `default_salt`, with what it takes of a salt. -/
abbrev Option' := (a : Auxiliary) × (Option Bytes → a.Given)

def options : List (String × (Int → Value → Option Option')) :=
  hashes.map (fun (name, f) => (name, fun _ _ => some ⟨.hash f, fun _ => ()⟩)) ++
  hashes.map (fun (name, f) => ("HMAC-" ++ name, fun _ d => do some ⟨.hmac f (← nonNull f.defaultSalt d), id⟩)) ++
  [("KMAC-128", Variant.KMAC128), ("KMAC-256", .KMAC256)].map fun (name, v) =>
    (name, fun c d => do some ⟨.kmac v (← choice c) (← nonNull (kmacSalt v) d), id⟩)

def extractors : List (String × Extractor) :=
  hashes.map (fun (name, f) => ("HMAC-" ++ name, .hmac f)) ++
  [("CMAC-AES128", .cmac .AES128), ("CMAC-AES192", .cmac .AES192), ("CMAC-AES256", .cmac .AES256)]

def refusal (e : Error) : List Value := [.fail, .int (match e with
  | .empty => 1 | .repetitions => 2 | .input => 3 | .domain => 4 | .expansion e => 10 + number e)]

def requests (m : Mode) (iv : Bits → m.IV) : List Value → Option (List (Request m))
  | [] => some []
  | .int (.ofNat L) :: IV :: Label :: Context :: rest => do
    if h : _ then some (⟨L, h, iv (← Modes.bits IV), ← Modes.bits Label, ← Modes.bits Context⟩ :: (← requests m iv rest))
    else none
  | _ => none

/-- The outputs, or with `-differs` whether they differ from the values at the end of the arguments. -/
def both (name : String) (f : List Value → Option (List Value)) : List Op :=
  [(name, f), (name ++ "-differs", fun
    | .int (.ofNat n) :: args => do some [.bits [(← f (args.take n)) != args.drop n]]
    | _ => none)]

def supported (p : Nat → Prop) [DecidablePred p] : List Value := ((List.range 600).filter p).map fun s : Nat => .int s

instance (a : Auxiliary) : DecidablePred a.Supports := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance (e : Extractor) : DecidablePred e.Supports := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def ends (x : List Value) : List Value := x.take 1 ++ x.drop (x.length - 1) ++ [.int x.length]

def oneStep (name : String) (option : Int → Value → Option Option') : List Op :=
  both ("one-step-" ++ name) (fun
    | [.int c, d, .int (.ofNat max), .bytes Z, .bytes T, salt, .int (.ofNat L), FixedInfo] => do
      let ⟨a, given⟩ ← option c d
      if h : _ then
        match OneStep.KDM ⟨a, max, h⟩ (hybrid Z T) (given (← salt? salt)) L (← Modes.bits FixedInfo) with
        | .ok X => some [Fips180.output X]
        | .error e => some (refusal e)
      else some [.fail]
    | _ => none) ++
  both ("H-" ++ name) (fun
    | [salt, .int (.ofNat L), x] => do
      let ⟨a, given⟩ ← option (-1) (.int (-1))
      some [Fips180.output ((← a.H L (given (← salt? salt)) (← Modes.bits x)).toList.take L)]
    | _ => none) ++
  [("option-" ++ name, fun
    | [.int c, .int (.ofNat L)] => do
      let ⟨a, _⟩ ← option c (.int (-1))
      some (.int (a.H_outputBits L) :: a.most.elim .fail (.int ·) :: ends (supported a.Supports))
    | _ => none)]

def twoStep (name : String) (mac : Extractor) : List Op :=
  both ("two-step-" ++ name) (fun
    | .int m :: r :: .bytes order :: e :: .bytes Z :: .bytes T :: salt :: rest => do
      let ⟨m, iv⟩ ← mode m r
      let p : TwoStep := ⟨mac, m, ← format order e⟩
      let salt ← nonNull mac.defaultSalt salt
      match ← requests m iv rest with
      | [q] => match p.KDM (hybrid Z T) q salt with
        | .ok X => some [Fips180.output X]
        | .error e => some (refusal e)
      | q =>
        if h : _ then
          match p.multiple (hybrid Z T) q.get salt h with
          | .ok X => some ((List.finRange _).map fun i => Fips180.output (X i))
          | .error e => some (refusal e)
        else some [.fail]
    | _ => none) ++
  [("extractor-" ++ name, fun
    | [] => some (.int mac.length :: .bytes mac.defaultSalt :: ends (supported mac.Supports))
    | _ => none)]

def table (name : String) (f : SHA) : Op :=
  ("table-" ++ name, fun
    | [] => some [.int f.block, .int f.output, f.most.elim .fail (.int ·), f.mostHMAC.elim .fail (.int ·)]
    | _ => none)

def ops : List Op :=
  options.flatMap oneStep.uncurry ++ extractors.flatMap twoStep.uncurry ++ hashes.map table.uncurry ++ [
  ("bits", fun | [.bytes X] => some [.bits (bits X)] | _ => none),
  ("constants", fun | [] => some [.bits S, .bytes (kmacSalt .KMAC128), .bytes (kmacSalt .KMAC256)] | _ => none)]

end Run.Sp80056cSecond
