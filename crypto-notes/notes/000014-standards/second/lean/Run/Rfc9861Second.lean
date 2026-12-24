import Run.Value
import Standards.Rfc9861Second.Fast

/-! A string is given as bytes, or as a number `n` that stands for `ptn(n)`. A last argument `k` after the
output length asks for the last `k` bytes of the output. Each name begins with `second.`. -/
namespace Run.Rfc9861Second
open Standards Standards.Rfc9861Second

def string : Value → Option Bytes
  | .bytes x => some x
  | .int (.ofNat n) => some (ptn n)
  | _ => none

def output (x : Bytes) : List Value → Option (List Value)
  | [] => some [.bytes x]
  | [.int (.ofNat k)] => some [.bytes (x.drop (x.length - k))]
  | _ => none

/-- `f` gives `none` outside its domain. -/
def turbo (name : String) (f : Bytes → Byte → Nat → Option Bytes) : Op :=
  (name, fun
    | M :: .bytes [D] :: .int (.ofNat L) :: k => do
      match f (← string M) D L with | some x => output x k | none => some [.fail]
    | _ => none)

def kt (name : String) (f : (M C : Bytes) → (L : Nat) → Fits M C → Vector Byte L) : Op :=
  (name, fun
    | M :: C :: .int (.ofNat L) :: k => do
      let M ← string M; let C ← string C
      if h : _ then output (f M C L h) k else some [.fail]
    | _ => none)

def encode (name : String) (f : (x : Nat) → x < 256 ^ 255 → Bytes) : Op :=
  (name, fun
    | [.int (.ofNat x)] => if h : _ then some [.bytes (f x h)] else some [.fail]
    | _ => none)

def onState (name : String) (f : Vector Byte 200 → Vector Byte 200) : Op :=
  (name, fun | [.bytes x] => do some [.bytes (f (← vector? 200 x))] | _ => none)

def onLanes (f : A.Lanes → A.Lanes) (s : Vector Byte 200) : Vector Byte 200 :=
  let lanes := f (.ofFn fun x => .ofFn fun y => .ofFn fun z => s[8 * (x.val + 5 * y.val) + z.val])
  .ofFn fun k => lanes[k.val / 8 % 5][k.val / 40][k.val % 8]

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) [
  turbo "TurboSHAKE128" fun M D L => if h : _ then some (TurboSHAKE128 M D L h) else none,
  turbo "TurboSHAKE256" fun M D L => if h : _ then some (TurboSHAKE256 M D L h) else none,
  turbo "A.TurboSHAKE128" fun M D L => some (A.TurboSHAKE128 M D L),
  turbo "A.TurboSHAKE256" fun M D L => some (A.TurboSHAKE256 M D L),
  kt "KT128" @KT128, kt "KT256" @KT256, kt "A.KT128" @A.KT128, kt "A.KT256" @A.KT256,
  ("defaults", fun
    | [.bytes M, .int (.ofNat L)] => if h : Fits M [] then some [
        .bytes (TurboSHAKE128 M (L := L)), .bytes (TurboSHAKE256 M (L := L)),
        .bytes (KT128 M (L := L)), .bytes (KT256 M (L := L)), .bytes (k12_256 M), .bytes (k12_512 M)] else none
    | _ => none),
  ("HopMAC128", fun
    | [Key, M, .bytes C, .int (.ofNat L)] => do
      let Key ← string Key; let M ← string M
      if h : _ then some [.bytes (HopMAC128 Key M C L h)] else none
    | _ => none),
  ("HopMAC256", fun
    | [Key, M, .bytes C, .int (.ofNat L)] => do
      let Key ← string Key; let M ← string M
      if h : _ then some [.bytes (HopMAC256 Key M C L h)] else none
    | _ => none),
  encode "length_encode" @length_encode, encode "Pseudocode.length_encode" @Pseudocode.length_encode,
  onState "KP" KP, onState "A.KP" A.KP,
  onState "A.theta" (onLanes A.theta), onState "A.rhoPi" (onLanes A.rhoPi), onState "A.chi" (onLanes A.chi),
  ("A.iota", fun
    | [.bytes x, .int (.ofNat r)] => do
      if h : r < 12 then some [.bytes (onLanes (A.iota · ⟨r, h⟩) (← vector? 200 x))] else none
    | _ => none),
  ("A.ROL64", fun
    | [.bytes x, .int (.ofNat y)] => do some [.bytes (A.ROL64 (← vector? 8 x) y)]
    | _ => none),
  ("pad", fun
    | [.int (.ofNat (r + 1)), .bytes x] => if h : _ then some [.bytes (pad (r + 1) x h)] else some [.fail]
    | _ => none),
  ("slice", fun
    | [.bytes s, .int (.ofNat n), .int (.ofNat m)] => if h : _ then some [.bytes (slice s n m h)] else some [.fail]
    | [.bytes s, .int (.ofNat n)] => if h : _ then some [.bytes (sliceFrom s n h)] else some [.fail]
    | _ => none),
  ("zeroBytes", fun | [.int (.ofNat b)] => some [.bytes (zeroBytes b)] | _ => none),
  ("andNot", fun
    | [.bytes x, .bytes y] => do
      let x' ← vector? x.length x
      some [.bytes (x' &&& (← vector? x.length y)).toList, .bytes (~~~x').toList]
    | _ => none),
  ("ptn", fun | [n] => do some [.bytes (← string n)] | _ => none)]

end Run.Rfc9861Second
