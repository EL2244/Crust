import Validator.Prim
/-! A product in F and the steps of Keccak, run by the interpreter on the definitions as they are written. The output is the
vector of RFC 9861 for the 289 bytes i mod 251. -/
namespace ByteValidator
def ptn : Str := (List.range 289).map fun i => Fin.ofNat 256 (i % 251)
def out : Nat := 0x66b810db8e90780424c0847372fdc95710882fde31c6df75beb9d4cd9305cfcae35e7b83e8b7e6eb4b78605880116316fe2c078a09b94ad7b8213c0a738b65c0
def start : St := absorb (.replicate 25 1) ptn
#guard F.mul ⟨0xfedcba9876543210, 0x123456789abcdef⟩ ⟨0x78695a4b3c2d1e0f, 0xf0e1d2c3b4a59687⟩ = ⟨0x5c05aad4bda04b48, 0xdf16084db63b62f⟩
#guard RO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
#guard val (H ptn).reverse = out
#guard val ((sponge ptn).2.toList.take 8 |>.flatMap fun x => le 8 x.toNat).reverse = out
#guard (sponge ptn).1.length = 3 ∧ (sponge (ptn.take 135)).1.length = 1 ∧ (sponge (ptn.take 136)).1.length = 2
#guard st start 12 = perm start ∧ st start 13 = mid start 12
#guard RC.foldl (fun a c => let b := chi (lin a); b.set 0 (b[0] ^^^ c)) start = perm start
#guard (mid start 11).set 0 ((mid start 11)[0] ^^^ RC[11]!) = perm start
end ByteValidator
