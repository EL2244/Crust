import Theorems.Rfc8032.Tables

/-! RFC 8032: signatures evaluated by the kernel. The hash functions run through their proved twins. -/
namespace Standards.Rfc8032

open Fips180.Fast in
private def sha (M : Bytes) : Vector Byte 64 :=
  digest (k := 8) 64 ((preprocess1024 M).foldl SHA512.processBlock Fips180.SHA512.H0)

private theorem sha_eq (M h) : bytesOfBitsMsb (n := 64) (Fips180.SHA512 (bitsOfBytesMsb M) h) = sha M :=
  congrFun (congrFun (eq_of_heq (Hash.mk.inj Fips180.Fast.SHA512.bytes_eq).2.2.2) M) (show _ < 2 ^ 125 by simp at h; omega)

open Fips202 Fips202.Fast in
private def shake (M : Bytes) (y : ℕ) : Vector Byte y :=
  have : NeZero (1600 - 512) := ⟨by omega⟩
  let N := bitsOfBytesLsb M ++ [1, 1, 1, 1]
  bytesLE (.ofNat _ (natOfBitsLsb
    (sponge (permute 24) Lanes.add Lanes.out (1600 - 512) zero (N ++ pad10s1 (1600 - 512) N.length) (8 * y))))

private theorem shake_eq (M y) : SHAKE256 M y = shake M y := natOfBytesLE_inj (by
  have := Fips202.Fast.sponge_lanes 512 (bitsOfBytesLsb M ++ [1, 1, 1, 1]) (8 * y) (by omega)
  have lt := natOfBytesLE_lt (SHAKE256 M y)
  rw [← natOfBitsLsb_bitsOfBytesLsb, SHAKE256, bitsOfBytesLsb_bytesOfBitsLsb, Fips202.SHAKE256] at lt ⊢
  rw [shake, natOfBytesLE_bytesLE, BitVec.toNat_ofNat, this, Nat.mod_eq_of_lt (by simpa using lt)])

private theorem H_eq (v : Ed25519.Scheme) (x h) : v.H x h = sha (v.dom2 ++ x) := sha_eq ..

namespace Ed25519

theorem vector_Ed25519 :
    sign .Ed25519 (bytesBE 0x9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60) [] = bytesBE
    0xe5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b := by
  simp only [sign, publicKey, secretScalar, H_eq, sha_eq]; decide +kernel

theorem vector_Ed25519ctx :
    sign (.Ed25519ctx ⟨ascii "foo", by decide⟩)
      (bytesBE 0x0305334e381af78f141cb666f6199f57bc3495335a256a95bd2a55bf546663f6)
      (bytesBE (n := 16) 0xf726936d19c800494e3fdaff20b276a8) = bytesBE
    0x55a4cc2f70a54e04288c5f4cd1e45a7bb520b36292911876cada7323198dd87a8b36950b95130022907a7fb7c4e9b2d5f6cca685a587b4b21f4b888e4e7edb0d := by
  simp only [sign, publicKey, secretScalar, H_eq, sha_eq]; decide +kernel

theorem vector_Ed25519ph :
    sign (.Ed25519ph ⟨[], by decide⟩) (bytesBE 0x833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42)
      [0x61, 0x62, 0x63] = bytesBE
    0x98a70222f0b8121aa9d30f813d683f809e462b469c7ff87639499bb94e6dae4131f85042463c2a355a2003d062adf5aaa10b8c61e636062aaad11c2a26083406 := by
  simp only [sign, publicKey, secretScalar, H_eq, Scheme.PH, sha_eq]; decide +kernel

end Ed25519

namespace Ed448

theorem vector_Ed448 : sign (.Ed448 ⟨ascii "foo", by decide⟩) (bytesBE
    0xc4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e)
      [0x03] = bytesBE
    0xd4f8f6131770dd46f40867d6fd5d5055de43541f8c5e35abbcd001b32a89f7d2151f7647f11d8ca2ae279fb842d607217fce6e042f6815ea000c85741de5c8da1144a6a1aba7f96de42505d7a7298524fda538fccbbb754f578c1cad10d54d0d5428407e85dcbc98a49155c13764e66c3c00 := by
  simp only [sign, publicKey, secretScalar, Scheme.H, shake_eq]; decide +kernel

theorem vector_Ed448ph : sign (.Ed448ph ⟨[], by decide⟩) (bytesBE
    0x833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42ef7822e0d5104127dc05d6dbefde69e3ab2cec7c867c6e2c49)
      [0x61, 0x62, 0x63] = bytesBE
    0x822f6901f7480f3d5f562c592994d9693602875614483256505600bbc281ae381f54d6bce2ea911574932f52a4e6cadd78769375ec3ffd1b801a0d9b3f4030cd433964b6457ea39476511214f97469b57dd32dbc560a9a94d00bff07620464a3ad203df7dc7ce360c3cd3696d9d9fab90f00 := by
  simp only [sign, publicKey, secretScalar, Scheme.H, Scheme.PH, shake_eq]; decide +kernel

end Ed448

/-! ## Keys on which sections 3 and 5 differ -/

theorem Ed25519.publicKey_ne_generic : ∃ k, ∀ v ∈ [Scheme.Ed25519ctx ⟨ascii "foo", by decide⟩, .Ed25519ph ⟨[], by decide⟩],
    bitString (publicKey k) ≠ v.parameters.publicKey (bitString k) := by
  refine ⟨bytesLE 0, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, ne_eq,
    publicKey_eq_generic_iff, secretScalar, H_eq, sha_eq]
  decide +kernel

theorem Ed448.publicKey_ne_generic (max hm) : ∃ k, ∀ v ∈ [Scheme.Ed448 ⟨[], by decide⟩, .Ed448ph ⟨[], by decide⟩],
    bitString (publicKey k) ≠ (v.parameters max hm).publicKey (bitString k) := by
  have (v : Scheme) : (v.parameters max hm).s = (v.parameters 457 (by decide)).s := rfl
  refine ⟨bytesLE 0, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, ne_eq,
    publicKey_eq_generic_iff, this, secretScalar, Scheme.H, shake_eq]
  decide +kernel

/-! ## Signatures on which the forms of verification differ

The key is the point of order 8 in erratum 7031 and `S = 0`. `R` is the neutral point, or the string with
`y = p - 1` and the sign bit set. -/

private def key : Vector Byte 32 := bytesBE 0xc7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa
private def neutral : Vector Byte 64 := bytesLE 1
private def signed : Vector Byte 64 := bytesLE (2 ^ 256 - 20)

/-- The verdicts of the multiplied equation, the plain equation and section 6. -/
def verdicts (A : Vector Byte 32) (M : Bytes) (σ : Vector Byte 64) (h : Ed25519.Short M := by bound) :
    Bool × Bool × Bool :=
  (Ed25519.verify .multiplied .Ed25519 A M σ h, Ed25519.verify .plain .Ed25519 A M σ h, Illustration.verify A M σ)

private theorem verdicts_eq :
    verdicts key [0] neutral = (true, false, true) ∧ verdicts key [1] neutral = (true, false, false) ∧
    verdicts key [3] neutral = (true, true, false) ∧ verdicts key [11] signed = (false, false, true) := by
  simp only [verdicts, Ed25519.verify, Illustration.verify, H_eq, sha_eq]
  decide +kernel

/-- The multiplied equation accepts more than the plain one. -/
theorem Ed25519.multiplied_not_plain : ∃ A M σ h,
    verify .multiplied .Ed25519 A M σ h = true ∧ verify .plain .Ed25519 A M σ h = false :=
  ⟨key, [0], neutral, by bound, (Prod.mk.inj verdicts_eq.1).1, (Prod.mk.inj (Prod.mk.inj verdicts_eq.1).2).1⟩

set_option exponentiation.threshold 448 in
open Rfc7748 in
/-- Here the key is the point (1, 0), of order 4. -/
theorem Ed448.multiplied_not_plain : ∃ v A M σ,
    verify .multiplied v A M σ = true ∧ verify .plain v A M σ = false := by
  obtain ⟨T, hT⟩ : ∃ T : edwards448.Point, T.1 = (1, 0) := 
    ⟨⟨(1, 0), by simp [Edwards.OnCurve, edwards448]⟩, rfl⟩
  have four : 4 • T = 0 := (Edwards.Point.four_nsmul_eq_zero T).2 (by rw [hT, mul_zero])
  have k : challenge (.Ed448 ⟨[], by decide⟩) (encode (0 : edwards448.Point).1) (encode T.1) [1] % 4 = 3 := by
    rw [hT, show (0 : edwards448.Point).1 = (0, 1) from rfl]
    simp only [challenge, Scheme.H, shake_eq]; decide +kernel
  refine ⟨.Ed448 ⟨[], by decide⟩, encode T.1, [1], encode (0 : edwards448.Point).1 ++ (0 : GF L).bytesLE 57,
    verify_iff.2 ⟨T, 0, 0, rfl, rfl, ?_⟩, Bool.eq_false_iff.2 fun h => ?_⟩
  · rw [Equation.Holds, val_eq_zero.2 rfl, smul_comm 4 _ T, four]; simp
  · obtain ⟨A', R', S, h1, h2, h3⟩ := verify_iff.1 h
    obtain ⟨h2, h4⟩ := Vector.append_inj h2
    obtain rfl := encode_inj h1
    obtain rfl := encode_inj h2
    have : S.val = 0 := by simpa only [nat_bytesLE, val_eq_zero.2 rfl] using (congrArg (natOfBytesLE ·.toList) h4).symm
    rw [Equation.Holds, this, zero_nsmul, zero_add, nsmul_eq_mod_nsmul _ four, k, eq_comm,
      Edwards.Point.nsmul_eq_iff, hT] at h3
    exact absurd h3 (by decide +kernel)

/-- Section 6 accepts a signature that only the multiplied equation accepts, and one that 5.1.7 refuses under both.
It refuses one that only the multiplied equation accepts, and one that both accept. -/
theorem Illustration.verify_differs :
    (∃ A M σ h, verdicts A M σ h = (true, false, true)) ∧ (∃ A M σ h, verdicts A M σ h = (false, false, true)) ∧
    (∃ A M σ h, verdicts A M σ h = (true, false, false)) ∧ ∃ A M σ h, verdicts A M σ h = (true, true, false) :=
  ⟨⟨_, _, _, _, verdicts_eq.1⟩, ⟨_, _, _, _, verdicts_eq.2.2.2⟩, ⟨_, _, _, _, verdicts_eq.2.1⟩,
    _, _, _, _, verdicts_eq.2.2.1⟩

end Standards.Rfc8032
