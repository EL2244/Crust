import Vrf.Hash.Statement.Model
import Standards.Fips180
/-! # SHA-256

FIPS 180-4 as note 000014 has it, on the bytes of the models. -/
namespace VrfRefine.Sha256
open Standards (bitsOfBytesMsb)
open Standards.Fips180
/-- The standard takes messages below 2^61 bytes. For longer ones the crate writes the length in bits modulo 2^64, that is, it
pads what follows the whole multiples of 2^64 bits. -/
def sha256 (m : Common.Bytes) : Common.Bytes :=
  let M := m.map (BitVec.ofFin (w := 8))
  if h : M.length < 2 ^ 61 then (SHA256.bytes M h).toList.map (·.toFin) else
    let X := bitsOfBytesMsb M; let k := X.length / 2 ^ 64 * 2 ^ 64
    let P := X.take k ++ pad512 (X.drop k) (by rw [List.length_drop]; omega)
    (SHA256.hashComputation SHA256.H0 (parse512 P)).toList.flatMap fun x => Vrf.Hash.be 4 x.toNat
end VrfRefine.Sha256
