import Run.Value
import Standards.Rfc9861.Fast
import Standards.Rfc9861.Requirements

/-! A string may be given as a number `n`, which stands for `ptn(n)`. An argument outside the range that the text
allows gives `fail`. -/
namespace Run.Rfc9861
open Standards Standards.Rfc9861

def string : Value → Option Bytes
  | .bytes x => some x
  | .int (.ofNat n) => some (ptn n)
  | _ => none

/-- `name M D L`, and `name M D L k` for the last `k` bytes. -/
def turbo (name : String) (f : Instance) : Op :=
  let run (M : Value) (D : Byte) (L k : Nat) : Option (List Value) := do
    let M ← string M
    some [if h : _ then .bytes ((f M D L h).toList.drop (L - k)) else .fail]
  (name, fun
    | [M, .bytes [D], .int (.ofNat L)] => run M D L L
    | [M, .bytes [D], .int (.ofNat L), .int (.ofNat k)] => run M D L k
    | _ => none)

/-- `name M C L`, and `name M C L k` for the last `k` bytes. -/
def kt (name : String) (f : (M C : Bytes) → (L : Nat) → Short M ∧ Short C → Vector Byte L) : Op :=
  let run (M C : Value) (L k : Nat) : Option (List Value) := do
    let (M, C) := (← string M, ← string C)
    some [if h : _ then .bytes ((f M C L h).toList.drop (L - k)) else .fail]
  (name, fun
    | [M, C, .int (.ofNat L)] => run M C L L
    | [M, C, .int (.ofNat L), .int (.ofNat k)] => run M C L k
    | _ => none)

def mac (name : String) (f : (K M C : Bytes) → (L : Nat) → Short K ∧ Short M ∧ Short C → Vector Byte L) : Op :=
  (name, fun
    | [K, M, C, .int (.ofNat L)] => do
      let (K, M, C) := (← string K, ← string M, ← string C)
      some [if h : _ then .bytes (f K M C L h) else .fail]
    | _ => none)

/-- `name M L`, with the optional argument left out. -/
def short (name : String) (f : (M : Bytes) → (L : Nat) → Short M → Bytes) : Op :=
  (name, fun
    | [M, .int (.ofNat L)] => do let M ← string M; some [if h : _ then .bytes (f M L h) else .fail]
    | _ => none)

def onState (f : Vector Byte 200 → Vector Byte 200) : List Value → Option (List Value)
  | [.bytes x] => do some [.bytes (f (← vector? 200 x))]
  | _ => none

/-- A function on lanes, applied to the lanes of a state. -/
def onLanes (f : A.Lanes → A.Lanes) (x : Vector Byte 200) : Vector Byte 200 :=
  let lanes := f (.ofFn fun i => .ofFn fun j => .ofFn fun b => x[8 * (i.val + 5 * j.val) + b.val])
  .ofFn fun b => lanes[b.val / 8 % 5][b.val / 40][b.val % 8]

def encode (name : String) (f : (x : Nat) → x < 256 ^ 255 → Bytes) : Op :=
  (name, fun | [.int (.ofNat x)] => some [if h : _ then .bytes (f x h) else .fail] | _ => none)

instance (s L A) : Decidable (RecommendedLength s L A) := by
  cases A <;> unfold RecommendedLength <;> infer_instance
instance (L) : Decidable (PermittedLength L) := by unfold PermittedLength; infer_instance
instance (D) : Decidable (RecommendedSeparator D) := by unfold RecommendedSeparator; infer_instance

def ops : List Op := [
  ("PermittedLength", fun | [.int (.ofNat L)] => some [.bits [PermittedLength L]] | _ => none),
  -- Against preimages, preimages with T targets and collisions.
  ("RecommendedLength", fun
    | [.int (.ofNat s), .int (.ofNat L), .int (.ofNat T)] =>
      some [.bits ([.preimage, .multiTarget T, .collision].map (RecommendedLength s L ·))]
    | _ => none),
  ("strength", fun
    | [] => some ([TurboSHAKE128.strength, KT128.strength, TurboSHAKE256.strength, KT256.strength].map
      fun s : Nat => .int s)
    | _ => none),
  ("postQuantumLevel", fun
    | [.int (.ofNat s), .int (.ofNat L)] => some [(postQuantumLevel s L).elim .fail fun n : Nat => .int n]
    | _ => none),
  ("RecommendedSeparator", fun | [.bytes D] => some [.bits (D.map (RecommendedSeparator ·))] | _ => none),
  ("zeroBytes", fun | [.int (.ofNat b)] => some [.bytes (zeroBytes b)] | _ => none),
  ("slice", fun
    | [.bytes s, .int (.ofNat n), .int (.ofNat m)] => some [if h : _ then .bytes (slice s n m h) else .fail]
    | [.bytes s, .int (.ofNat n)] => some [if h : _ then .bytes (sliceFrom s n h) else .fail]
    | _ => none),
  ("and", fun
    | [.bytes x, .bytes y] => do some [.bytes ((← vector? x.length x) &&& (← vector? x.length y)).toList]
    | _ => none),
  ("KP", onState KP), ("A.KP", onState A.KP),
  ("pad", fun | [.int (.ofNat (r + 1)), .bytes M, .bytes [D]] => some [.bytes (pad (r + 1) M D)] | _ => none),
  ("TurboSHAKE", fun
    | [.int (.ofNat r), .bytes M, .bytes [D], .int (.ofNat L)] =>
      some [if h : _ then .bytes (TurboSHAKE r M D L h) else .fail]
    | _ => none),
  ("A.TurboSHAKE", fun
    | [.int (.ofNat r), .bytes M, .bytes [D], .int (.ofNat L)] =>
      some [if h : _ then .bytes (A.TurboSHAKE r (200 - r) (r - 1) M D L h) else .fail]
    | _ => none),
  turbo "TurboSHAKE128" @TurboSHAKE128, turbo "A.TurboSHAKE128" @A.TurboSHAKE128,
  turbo "TurboSHAKE256" @TurboSHAKE256, turbo "A.TurboSHAKE256" @A.TurboSHAKE256,
  short "TurboSHAKE128-default" fun M L _ => TurboSHAKE128 M (L := L),
  short "TurboSHAKE256-default" fun M L _ => TurboSHAKE256 M (L := L),
  ("smallest", fun | [.int (.ofNat x), .int (.ofNat n)] => some [.int (smallest x n)] | _ => none),
  ("digits", fun | [.int (.ofNat x), .bytes S] => some [.bytes (Pseudocode.digits x S)] | _ => none),
  encode "length_encode" @length_encode, encode "Pseudocode.length_encode" @Pseudocode.length_encode,
  ("merge", fun
    | [M, C] => do
      let (M, C) := (← string M, ← string C)
      some [if h : _ then .bytes (merge M C h) else .fail]
    | _ => none),
  ("chunks", fun
    | [S] => do let S ← string S; some ((List.finRange _).map fun i => .bytes (chunk S i))
    | _ => none),
  kt "KT128" @KT128, kt "A.KT128" @A.KT128, kt "KT256" @KT256, kt "A.KT256" @A.KT256,
  short "KT128-default" fun M L _ => KT128 M (L := L),
  short "KT256-default" fun M L _ => KT256 M (L := L),
  mac "HopMAC128" @HopMAC128, mac "HopMAC256" @HopMAC256,
  kt "HopMAC128-default" fun K M L _ => HopMAC128 K M (L := L),
  kt "HopMAC256-default" fun K M L _ => HopMAC256 K M (L := L),
  kt "MAC" fun K M L h => MAC K M L h.symm,
  ("ptn", fun | [.int (.ofNat n)] => some [.bytes (ptn n)] | _ => none),
  short "k12-256" fun M _ h => k12_256 M h, short "k12-512" fun M _ h => k12_512 M h,
  ("registry", fun
    | .int id :: args => match registry id with
      | some (.inl f) => (turbo "" @f).2 args
      | some (.inr f) => (kt "" f).2 args
      | none => some [.fail]
    | _ => none),
  ("not", fun | [.bytes x] => open A in do some [.bytes (~~~(← vector? x.length x)).toList] | _ => none),
  ("ROL64", fun | [.bytes x, .int (.ofNat y)] => do some [.bytes (A.ROL64 (← vector? 8 x) y)] | _ => none),
  ("A.theta", onState (onLanes A.theta)), ("A.rhoPi", onState (onLanes A.rhoPi)), ("A.chi", onState (onLanes A.chi)),
  -- The last k rounds.
  ("A.Rounds", fun
    | [.int (.ofNat k), x] => onState (onLanes (((List.finRange 12).drop (12 - k)).foldl A.Round)) [x]
    | _ => none)]

end Run.Rfc9861
