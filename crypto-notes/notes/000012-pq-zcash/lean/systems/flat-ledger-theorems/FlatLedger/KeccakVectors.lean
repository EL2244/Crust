import FlatLedger.RealWidthFormats
/-! The layouts of the model's sponge and stream, run on digests of pycryptodome (TurboSHAKE256, domain 1F). -/
namespace FlatLedger.Gate.Vec
open OneCallLayout
def unA (a : Array F) : KS := load fun n => a.getD n 0
/-- The state as a table, so that a call is computed once. -/
def permA (s : KS) : Array F :=
  (Standards.Fips202.KECCAK_p 1600 12 (.ofFn fun i => Words.Field.bit (store s i))).toArray.map fun b => if b then 1 else 0
theorem permA_eq (s) : unA (permA s) = perm 3 s := by
  have (S : Vector Bool 1600) (n) : (S.toArray.map fun b => if b then (1 : F) else 0).getD n 0 = if S.toList.getD n false then 1 else 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Vector.getElem?_toArray, List.getD_eq_getElem?_getD, Vector.getElem?_toList]
    cases S[n]? <;> rfl
  unfold perm
  exact funext fun _ => funext fun _ => this ..
def spongeA (blk : ℕ → KS) : ℕ → Array F
  | 0 => permA (blk 0)
  | j+1 => let a := spongeA blk j; permA (blk (j + 1) + unA a)
theorem spongeA_eq (blk) : ∀ j, unA (spongeA blk j) = sponge (perm 3) blk j
  | 0 => permA_eq _
  | j+1 => by rw [spongeA, permA_eq, spongeA_eq blk j]; rfl
def kecA (s : List F) : Array F := spongeA (fun j => load (lane ((s.drop (1088 * j)).take 1088))) (s.length / 1088 - 1)
theorem kecA_eq (s) : kec s = res 512 (store (unA (kecA s))) := by rw [kecA, spongeA_eq, kec]
def hexLE (l : Lane) (n : ℕ) : String :=
  String.join ((List.range n).map fun j => let v := val 8 fun i => l (8 * j + i)
    String.mk [Nat.digitChar (v / 16), Nat.digitChar (v % 16)])
def bytesLE (b : List ℕ) : List F := b.flatMap fun v => (List.range 8).map (bits v)
def ptn (n : ℕ) : List ℕ := (List.range n).map (· % 251)
#guard (let a := kecA (bytesLE (0x1F :: List.replicate 134 0 ++ [0x80])); hexLE (store (unA a)) 64) ==
  "367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db11edc0e12e91ea60eb6b32df06dd7f002fbafabb6e13ec1cc20d995547600db0"
#guard (let a := kecA (bytesLE (ptn 135 ++ [0x9F])); hexLE (store (unA a)) 64) ==
  "5668caf6d93dccbdd324711e3696c5b16b0be1184e3a1c9e0cfe6d0229d7b2428ccc694d4407f1dafb514f50c26f6a6fe8d1a2c09449413f7eeb3579be011e71"
#guard (let a := kecA (bytesLE (ptn 271 ++ [0x9F])); hexLE (store (unA a)) 64) ==
  "26293d733f792b9dd65f9eed9f96ba93fa4e7c3aecb54ae9071b43295ef139b3bf488a0d709e76dffaf6ed004b6d3b75b05569b2aa1c4fb93d6a8228724fab19"
#guard (let k : Bv 256 := fun i => lane (bytesLE (ptn 32)) i; hexLE (stream k) 16 ++ " " ++ hexLE (fun i => stream k (1088 + i)) 16) ==
  "6c32f542c523b898000dc6fc7f66fe05 54de678a0ee61b233c7190a7f23f9840"
end FlatLedger.Gate.Vec
