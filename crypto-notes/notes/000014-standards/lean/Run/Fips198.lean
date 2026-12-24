import Run.Value
import Run.Fips180
import Standards.Fips202.Fast
import Standards.Fips198.Requirements

/-! The key and the text are given as bytes, each with its length in bits, in the bit order of the hash function. -/
namespace Run.Fips198
open Standards Standards.Fips180 Standards.Fips202 Standards.Fips198

def family {B L : Nat} (name : String) (bits : BitOrder) (H : HashFunction B L) : List Op :=
  let string (x : Bytes) (n : Nat) : Bits := (x.flatMap fun b => bits b).take n
  let output (S : Bits) : Value := match Fips180.output S with
    | .bytes x => .bytes (x.map fun b => .ofNat 8 (natOfBitsMsb (bits b)))
    | v => v
  let mac (K text : Bits) (t : Nat) : Option Bits :=
    if h : (_ ∧ _) ∧ _ then some (truncate t (HMAC bits (@H) K text h.1.1 h.1.2) h.2) else none
  [("K0-" ++ name, fun
    | [.bytes K, .int (.ofNat k)] => if h : _ then some [output (K0 (@H) (string K k) h)] else some [.fail]
    | _ => none),
  ("MAC-" ++ name, fun
    | [.bytes K, .int (.ofNat k), .bytes text, .int (.ofNat n), .int (.ofNat t)] =>
      some [(mac (string K k) (string text n) t).elim .fail output]
    -- A tag of `t` bits is accepted or refused.
    | [.bytes K, .bytes text, .int (.ofNat t), .bytes tag] => do
      let S ← mac (string K (8 * K.length)) (string text (8 * text.length)) t
      some [if S = string tag (8 * tag.length) then .int 1 else .fail]
    | _ => none),
  ("verify-" ++ name, fun
    | [.int (.ofNat t), .bytes K, .int (.ofNat k), .bytes text, .int (.ofNat n), .bytes tag, .int (.ofNat m)] =>
      if h : (_ ∧ _) ∧ _ then
        some [.bits [verify bits (@H) t (string K k) (string text n) (string tag m) h.1.1 h.1.2 h.2]]
      else some [.fail]
    | _ => none)]

/-- A function small enough for the limits on lengths to be reached: the message as a number, reduced. -/
def small (B L : Nat) : HashFunction B L := fun M _ => bitsMsb (.ofNat _ (natOfBitsMsb (1 :: M) % (2 ^ (8 * L) - 5)))

def ops : List Op :=
  family (B := 64) (L := 20) "SHA-1" bitsMsb @SHA1 ++ family (B := 64) (L := 28) "SHA-224" bitsMsb @SHA224 ++
  family (B := 64) (L := 32) "SHA-256" bitsMsb @SHA256 ++ family (B := 128) (L := 48) "SHA-384" bitsMsb @SHA384 ++
  family (B := 128) (L := 64) "SHA-512" bitsMsb @SHA512 ++
  family (B := 128) (L := 28) "SHA-512/224" bitsMsb @SHA512_224 ++
  family (B := 128) (L := 32) "SHA-512/256" bitsMsb @SHA512_256 ++
  family (B := SHA3_224.B) (L := 28) "SHA3-224" bitsLsb (fun M _ => SHA3_224 M) ++
  family (B := SHA3_256.B) (L := 32) "SHA3-256" bitsLsb (fun M _ => SHA3_256 M) ++
  family (B := SHA3_384.B) (L := 48) "SHA3-384" bitsLsb (fun M _ => SHA3_384 M) ++
  family (B := SHA3_512.B) (L := 64) "SHA3-512" bitsLsb (fun M _ => SHA3_512 M) ++
  family "small-8-3" bitsMsb (@small 8 3) ++ family "small-8-8" bitsMsb (@small 8 8) ++
  family "small-8-9" bitsMsb (@small 8 9) ++ family "small-6-1" bitsMsb (@small 6 1) ++
  family "small-6-2" bitsMsb (@small 6 2)

end Run.Fips198
