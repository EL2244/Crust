import VrfRust.AsconVrfHash.Funs
import VrfRefine.AsconVrf.Statement
import Refine.Mldsa.Abs
import Faest.Spec.AES
/-! # The oracles of the crate ascon-vrf are SHAKE256, SHAKE128 and AES

The calls of oracle.rs, with the portable backend, return with no panic what FIPS 202 and FIPS 197 say. Separates says that the
uses of SHAKE256 reach it as distinct strings. Joins puts these calls in place of the outside calls of VrfRefine.AsconVrf. -/
noncomputable section
namespace VrfRefine.AsconVrfHash
open Aeneas Aeneas.Std Result Rust Fips204.Keccak ascon_vrf_hash Vrf.Vole Vrf.Symmetric.Coded
open Common (Bytes)
open Vrf.Math (bit)
open Faest (aes)
open Refine.Mldsa (read)
open AsconVrf (text Tables Computes)

/-! ## SHAKE -/
/-- The first byte of each use: the letters K, M, N, F, O, S and C, and the numbers 1 to 4. -/
def tag : Use → Fin 256
  | .point => 75 | .first => 77 | .second => 78 | .input => 70 | .output => 79 | .salt => 83 | .coins => 67
  | .one => 1 | .two => 2 | .three => 3 | .delta => 4
/-- The string that reaches SHAKE256. -/
def string (z : Use × Bytes) : Bytes := tag z.1 :: z.2
/-- r is the start of the stream of the use u on x. -/
def Reads {N : Usize} (u : Use) (x : Bytes) (r : Array U8 N) : Prop := bytes r.val = read (shake256 (string (u, x))) 0 N.val
structure Digests : Prop where
  point : ∀ a, oracle.key_point a ⦃ Reads .point (text a) ⦄
  first : ∀ a, oracle.first_matrix a ⦃ Reads .first (text a) ⦄
  second : ∀ a, oracle.second_matrix a ⦃ Reads .second (text a) ⦄
  input : ∀ k x, oracle.input_point k x ⦃ Reads .input (bytes k.val ++ text x) ⦄
  output : ∀ k x y, oracle.output k x y ⦃ Reads .output (bytes k.val ++ text x ++ bytes y.val) ⦄
  salt : ∀ a k x y, oracle.salt a k x y ⦃ Reads .salt (text a ++ bytes k.val ++ text x ++ bytes y.val) ⦄
  coins : ∀ a δ, oracle.coins a δ ⦃ Reads .coins (bytes a.val ++ bytes δ.val) ⦄
  one : ∀ a d m, oracle.first_message a d m ⦃ Reads .one (bytes a.val ++ bytes d.val ++ text m) ⦄
  two : ∀ h m, oracle.second_message h m ⦃ Reads .two (bytes h.val ++ text m) ⦄
  three : ∀ h m, oracle.third_message h m ⦃ Reads .three (bytes h.val ++ text m) ⦄
  delta : ∀ h i, oracle.challenge h i ⦃ Reads .delta (bytes h.val ++ bytes i.val) ⦄
  /-- Word q of the SHAKE128 stream of lane i is word 8q + i of the digest. The lanes hold whole stripes of 64 bytes only. -/
  digest : ∀ x, oracle.digest x ⦃ r => ∀ q < 4, ∀ i : Fin 8, ∀ j < 8,
    (bytes r.val).getD (64 * q + 8 * i + j) 0 = shake128 (Vrf.Symmetric.Coded.lane (text x) i) (8 * q + j) ⦄
/-- Distinct pairs of a use and a string reach SHAKE256 as distinct strings. Vrf.Symmetric.Coded.OnBytes separates the points of the
scheme within a use. -/
def Separates : Prop := Function.Injective string

/-! ## AES -/
/-- Under the keys that the module expands, each call is the cipher of FIPS 197. Byte i of a block is its bits 8i to 8i + 7. -/
structure Ciphers : Prop where
  with128 : ∀ k, oracle.aes128 k ⦃ c => (∀ x, oracle.encrypt128 c x ⦃ y => y.bv = aes 128 k.bv x.bv ⦄) ∧
    ∀ x, oracle.encrypt128_all c x ⦃ y => y.val.map (·.bv) = x.val.map fun b => aes 128 k.bv b.bv ⦄ ⦄
  with256 : ∀ k, oracle.aes256 k ⦃ c => let E := aes 256 (.ofNat 256 (Rust.number (bytes k.val)))
    (∀ x, oracle.encrypt256 c x ⦃ y => y.bv = E x.bv ⦄) ∧
    (∀ a, oracle.encrypt256_counters c a ⦃ y => y.val.map (·.bv) = (List.range 8).map fun i => E (a.bv ^^^ .ofNat 128 i) ⦄) ∧
    ∀ a n, n.val ≤ 2 ^ 20 → oracle.keystream c a n ⦃ y => y.val.map (·.bv) = (List.range n.val).map fun i => E (a.bv ^^^ .ofNat 128 i) ⦄ ⦄

/-! ## The module as the outside calls -/
@[reducible] def crate : ascon_vrf.Ext where
  oracle_key_point := oracle.key_point
  oracle_first_matrix := oracle.first_matrix
  oracle_second_matrix := oracle.second_matrix
  oracle_input_point := oracle.input_point
  oracle_output := oracle.output
  oracle_salt := oracle.salt
  oracle_coins := oracle.coins
  oracle_first_message := oracle.first_message
  oracle_second_message := oracle.second_message
  oracle_third_message := oracle.third_message
  oracle_challenge := oracle.challenge
  oracle_digest := oracle.digest
  oracle_aes128 := oracle.aes128
  oracle_encrypt128 := oracle.encrypt128
  oracle_encrypt128_all := oracle.encrypt128_all
  oracle_aes256 := oracle.aes256
  oracle_encrypt256 := oracle.encrypt256
  oracle_encrypt256_counters := oracle.encrypt256_counters
  oracle_keystream := oracle.keystream
/-- The first n bits of a stream. -/
def start (n : ℕ) (f : ℕ → Fin 256) : Bits (Fin n) := fun i => bit (f (i / 8)).val (i % 8)
def vec {n : ℕ} (x : Bits (Fin n)) : BitVec n := .ofNat n (Nat.ofBits fun i => x i = 1)
/-- AES on bits, in both directions. The scheme asks for the forward direction only. -/
def cipher (n : ℕ) (k : Bits (Fin n)) (forward : Bool) : Cipher.Blk → Cipher.Blk :=
  let E := fun x i => bit (aes n (vec k) (vec x)).toNat i.val
  if forward then E else Function.invFun E
/-- The tables of FIPS 202 and FIPS 197. -/
def fips (s : Size) : Tables s
  | .inl (.inl z) => start _ (shake256 (string z))
  | .inl (.inr x) => start 256 (shake128 x)
  | .inr (.inl (k, d, x)) => cipher 128 k d x
  | .inr (.inr (k, d, x)) => cipher 256 k d x
/-- The module computes these tables, at each parameter set. -/
def Joins : Prop := ∀ s, Nonempty (@Computes crate s (fips s))
end VrfRefine.AsconVrfHash
