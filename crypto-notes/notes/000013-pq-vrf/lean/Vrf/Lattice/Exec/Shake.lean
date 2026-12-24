import Common.Basic
import Standards.Fips202
/-! # SHAKE on bytes -/
namespace Vrf.Lattice.Exec.Shake
open Standards Fips202

/-- The first n bytes of F on M, with the low bit of a byte first. -/
def onBytes (F : Bits → (d : ℕ) → Vector Bool d) (M : Common.Bytes) (n : ℕ) : ByteArray :=
  ⟨(bytesOfBitsLsb (F (bitsOfBytesLsb (M.map .ofFin)) (8 * n))).toArray.map .ofBitVec⟩
def shake128 : Common.Bytes → ℕ → ByteArray := onBytes SHAKE128
def shake256 : Common.Bytes → ℕ → ByteArray := onBytes SHAKE256
end Vrf.Lattice.Exec.Shake
