import Validator.ValidatorParts.Const
import Standards.Fips197.Fast
/-! AES-256 of FIPS 197 and its field of bytes, the link, a key's word. In the statement lk enters by press alone. -/
namespace ByteValidator
section
open Standards.Fips197
/-- The product by x, the product, a^254 (the inverse, and 0 for 0), the box. -/
def xt (a : Byte) : Byte := (XTIMES (.ofFin a)).toFin
def gm (a b : Byte) : Byte := (mul (.ofFin a) (.ofFin b)).toFin
def inv8 (a : Byte) : Byte := (pow (.ofFin a) 254).toFin
def sbox (a : Byte) : Byte := (SBOX (.ofFin a)).toFin
/-- Key and block are the first 32 and 16 bytes, with zeros after a shorter string. -/
def aes (k x : Str) : Str := let y := AES_256 (.ofFn fun i => .ofFin x[i.1]!) (.ofFn fun i => .ofFin k[i.1]!); .ofFn fun i : Fin 16 => y[i].toFin
@[simp] theorem aes_len (k x) : (aes k x).length = 16 := by simp [aes]
end
def b16 (f : Nat → Byte) : Str := (List.range 16).map f
/-- Block j holds bit c of j in byte 4c. Word j < 7 of the port is AES_k(block j) + Σ hm_(i+j) Y_i, in the tower representation (phi). -/
def blk (j : Nat) : Str := b16 fun i => if i % 4 = 0 ∧ j.testBit (i / 4) then 1 else 0
def lk (hm k Y : Str) : Str := (List.range 7).flatMap fun j =>
  (F.word (aes k (blk j)) 0 + phiInv (sum 3 fun i => phi (F.word hm (i + j)) * phi (F.word Y i))).bytes
/-- The public word of the key z: three blocks, the last byte set to 0. -/
def vk (z : Str) : Str := ((List.range 3).flatMap fun j => aes z (blk j)).take 47 ++ [0]
end ByteValidator
