import Run.Value
import Standards.Fips202.Fast

/-! Accumulated vectors give one SHAKE128 digest of the results of many calls. The results are too long to hold as a
list, so they are absorbed block by block. -/
namespace Run.Accumulated
open Standards Standards.Fips202.Fast

/-- The state after the whole blocks of 168 bytes at the start of `x`, and what is left of `x`. -/
def absorb (s : Lanes) (x : ByteArray) : Lanes × ByteArray :=
  let lane (p : Nat) : UInt64 := (List.range 8).foldr (fun j v => v <<< 8 ||| (x.get! (p + j)).toUInt64) 0
  let n := x.size / 168
  (n.fold (init := s) fun b _ s => permute 24 (.of fun i j =>
    if 5 * j + i < 21 then s.lane i j ^^^ lane (168 * b + 8 * (5 * j + i)) else s.lane i j),
   x.extract (168 * n) x.size)

/-- 32 bytes of SHAKE128 of the concatenation of `part 0`, …, `part (n - 1)`, computed `size` parts to a task. -/
def digest (n size : Nat) (part : Nat → Option ByteArray) : Option (List Value) := do
  let chunk (c : Nat) : Option ByteArray :=
    (List.range' (size * c) (min size (n - size * c))).foldlM (fun x i => (x ++ ·) <$> part i) .empty
  let mut (s, rest) := (zero, ByteArray.empty)
  for wave in List.range (n / (8 * size) + 1) do
    for task in (List.range' (8 * wave) 8).map fun c => Task.spawn (prio := .dedicated) fun _ => chunk c do
      (s, rest) := absorb s (rest ++ (← task.get))
  let padded := rest.push 0x1f ++ ByteArray.mk (.replicate (167 - rest.size) 0)
  let last := padded.set! 167 (padded.get! 167 ||| 0x80)
  some [.bytes (bytesOfBitsLsb (n := 32) (← vector? _ ((absorb s last).1.out 256))).toList]

def bytes (x : Bytes) : ByteArray := .mk (x.map fun b => ⟨b⟩).toArray

/-- Integers in decimal, one to a line. -/
def decimals (x : List Int) : ByteArray := (String.join (x.map (s!"{·}\n"))).toUTF8

/-- `f` on `n` seeds of 32 bytes read from SHAKE128 of the empty string. -/
def seeded (n : Nat) (f : Vector Byte 32 → Option Bytes) : Option (List Value) :=
  let s := (bytesOfBitsLsb (n := 32 * n) (Fips202.SHAKE128 [] _)).toArray
  digest n (n / 160 + 1) fun i => do bytes <$> f (← vector? 32 (s.extract (32 * i) (32 * i + 32)).toList)

end Run.Accumulated
