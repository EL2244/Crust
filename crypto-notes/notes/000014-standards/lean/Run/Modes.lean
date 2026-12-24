import Run.Value
import Standards.Fips197.Fast
import Standards.Modes

/-! What the runners for the modes share. A string may be given as bits or as bytes. -/
namespace Run.Modes
open Standards Standards.Fips197

def bits : Value → Option Bits
  | .bits x => some x
  | .bytes x => some (bitsOfBytesMsb x)
  | _ => none

def like : Value → Bits → Option Value
  | .bytes _, x => do some (.bytes (bytesOfBitsMsb (← vector? (8 * (x.length / 8)) x)))
  | _, x => some (.bits x)

/-- AES and its inverse under a key of 16, 24 or 32 bytes. -/
def aes (key : Bytes) : Option (Vector Bool 128 → Vector Bool 128) := onBits (n := 16) <$> (
  (fun k x => AES_128 x k) <$> vector? 16 key <|> (fun k x => AES_192 x k) <$> vector? 24 key
    <|> (fun k x => AES_256 x k) <$> vector? 32 key)

def aesInverse (key : Bytes) : Option (Vector Bool 128 → Vector Bool 128) := onBits (n := 16) <$> (
  (fun k x => INVAES_128 x k) <$> vector? 16 key <|> (fun k x => INVAES_192 x k) <$> vector? 24 key
    <|> (fun k x => INVAES_256 x k) <$> vector? 32 key)

def ops : List Op := [
  ("LSB", fun | [.int (.ofNat s), .bits X] => if h : _ then some [.bits (LSB s X h)] else none | _ => none),
  ("MSB", fun | [.int (.ofNat s), .bits X] => if h : _ then some [.bits (MSB s X h)] else none | _ => none),
  ("binary", fun
    | [.int (.ofNat x), .int (.ofNat s)] => if h : _ then some [.bits (binary x s h)] else none
    | _ => none),
  ("AES", fun | [.bytes k, .bits X] => do some [.bits ((← aes k) (← vector? 128 X))] | _ => none),
  ("int", fun | [.bits X] => some [.int (int X)] | _ => none)]

end Run.Modes
