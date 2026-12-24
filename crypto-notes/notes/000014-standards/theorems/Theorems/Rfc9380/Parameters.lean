import Theorems.Rfc9380.Primes
import Theorems.Rfc9380.Roots
import Theorems.Rfc9380.Scripts
import Theorems.Rfc9380.Weierstrass
import Theorems.Sp800186.Curves

/-! Section 8: the parameters of the suites, and the straight-line forms of their Simplified SWU mappings. -/
namespace Standards.Rfc9380
open Fips180 Rfc7748
open Rfc8032 (ascii SHAKE256)
set_option exponentiation.threshold 521

instance : Fact (3 < Sp800186.P256.p) := ⟨by decide +kernel⟩
instance : Fact (3 < Sp800186.P384.p) := ⟨by decide +kernel⟩
instance : Fact (3 < Sp800186.P521.p) := ⟨by decide +kernel⟩
instance : Fact (3 < Sp800186.secp256k1.p) := ⟨by decide +kernel⟩

/-- 8.2 to 8.7: the curves are those of SP 800-186 and RFC 7748. -/
theorem curves_eq : P256.E = Sp800186.P256.weierstrass ∧ P384.E = Sp800186.P384.weierstrass ∧
    P521.E = Sp800186.P521.weierstrass ∧ secp256k1.E = Sp800186.secp256k1.weierstrass ∧
    curve25519.E = curve25519 ∧ edwards25519.E = edwards25519 ∧ curve448.E = curve448 ∧ edwards448.E = edwards448 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, congrArg (Edwards.mk _) (by decide +kernel), rfl, rfl⟩ <;>
    exact congrArg₂ Weierstrass.mk (by decide +kernel) (by decide +kernel)

/-- 8.2 to 8.7: so are the primes. -/
theorem primes_eq : Sp800186.P256.p = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 ∧
    Sp800186.P384.p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 ∧ Sp800186.P521.p = 2 ^ 521 - 1 ∧ p25519 = 2 ^ 255 - 19 ∧
    p448 = 2 ^ 448 - 2 ^ 224 - 1 ∧
    Sp800186.secp256k1.p = 2 ^ 256 - 2 ^ 32 - 2 ^ 9 - 2 ^ 8 - 2 ^ 7 - 2 ^ 6 - 2 ^ 4 - 1 := by decide +kernel

/-- 5, 5.3.1: `L` follows the formula, and the suite expands with `H`, which has at least `2 k` bits. -/
def Suite.Xmd {F Point : Type} {p m : ℕ} [Basis F p m] (S : Suite F Point) (H : Hash) : Prop :=
  S.L = Rfc9380.L p S.k ∧ S.expand_message = expand_message_xmd H ∧ PermittedHash H S.k

/-- 5, 5.3.2: `L` follows the formula, and the suite expands with `H`. -/
def Suite.Xof {F Point : Type} {p m : ℕ} [Basis F p m] (S : Suite F Point) (H : XOF) : Prop :=
  S.L = Rfc9380.L p S.k ∧ S.expand_message = expand_message_xof H

theorem lengths :
    (∀ S ∈ [P256_XMD_SHA256_SSWU_RO, P256_XMD_SHA256_SSWU_NU], S.Xmd SHA256.bytes) ∧
    (∀ S ∈ [P384_XMD_SHA384_SSWU_RO, P384_XMD_SHA384_SSWU_NU], S.Xmd SHA384.bytes) ∧
    (∀ S ∈ [P521_XMD_SHA512_SSWU_RO, P521_XMD_SHA512_SSWU_NU], S.Xmd SHA512.bytes) ∧
    (∀ S ∈ [curve25519_XMD_SHA512_ELL2_RO, curve25519_XMD_SHA512_ELL2_NU], S.Xmd SHA512.bytes) ∧
    (∀ S ∈ [edwards25519_XMD_SHA512_ELL2_RO, edwards25519_XMD_SHA512_ELL2_NU], S.Xmd SHA512.bytes) ∧
    (∀ S ∈ [curve448_XOF_SHAKE256_ELL2_RO, curve448_XOF_SHAKE256_ELL2_NU], S.Xof SHAKE256) ∧
    (∀ S ∈ [edwards448_XOF_SHAKE256_ELL2_RO, edwards448_XOF_SHAKE256_ELL2_NU], S.Xof SHAKE256) ∧
    (∀ S ∈ [secp256k1_XMD_SHA256_SSWU_RO, secp256k1_XMD_SHA256_SSWU_NU], S.Xmd SHA256.bytes) ∧
    (∀ S ∈ [BLS12381G1_XMD_SHA256_SSWU_RO, BLS12381G1_XMD_SHA256_SSWU_NU], S.Xmd SHA256.bytes) ∧
    (∀ S ∈ [BLS12381G2_XMD_SHA256_SSWU_RO, BLS12381G2_XMD_SHA256_SSWU_NU], S.Xmd SHA256.bytes) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact ⟨by decide +kernel, rfl, by unfold PermittedHash; decide +kernel⟩ | exact ⟨by decide +kernel, rfl⟩

/-- 8.10: the ID has valid fields and names the encoding. -/
def Suite.Named {F Point : Type} (S : Suite F Point) (CURVE_ID : String) (V : Variant) (HASH_NAME : String)
    (f : Method) (ENC_VAR : String) : Prop :=
  let HASH_ID := hashID V.EXP_TAG (ascii HASH_NAME)
  S.ID = suiteID (ascii CURVE_ID) HASH_ID f.MAP_ID (ascii ENC_VAR) ∧ S.encoding.IsENC_VAR (ascii ENC_VAR) ∧
    ∀ x ∈ [ascii CURVE_ID, HASH_ID, f.MAP_ID, ascii ENC_VAR], IsField x

theorem named :
    P256_XMD_SHA256_SSWU_RO.Named "P256" .expand_message_xmd "SHA-256" .simple_swu "RO" ∧
    P256_XMD_SHA256_SSWU_NU.Named "P256" .expand_message_xmd "SHA-256" .simple_swu "NU" ∧
    P384_XMD_SHA384_SSWU_RO.Named "P384" .expand_message_xmd "SHA-384" .simple_swu "RO" ∧
    P384_XMD_SHA384_SSWU_NU.Named "P384" .expand_message_xmd "SHA-384" .simple_swu "NU" ∧
    P521_XMD_SHA512_SSWU_RO.Named "P521" .expand_message_xmd "SHA-512" .simple_swu "RO" ∧
    P521_XMD_SHA512_SSWU_NU.Named "P521" .expand_message_xmd "SHA-512" .simple_swu "NU" ∧
    curve25519_XMD_SHA512_ELL2_RO.Named "curve25519" .expand_message_xmd "SHA-512" .elligator2 "RO" ∧
    curve25519_XMD_SHA512_ELL2_NU.Named "curve25519" .expand_message_xmd "SHA-512" .elligator2 "NU" ∧
    edwards25519_XMD_SHA512_ELL2_RO.Named "edwards25519" .expand_message_xmd "SHA-512" .elligator2 "RO" ∧
    edwards25519_XMD_SHA512_ELL2_NU.Named "edwards25519" .expand_message_xmd "SHA-512" .elligator2 "NU" ∧
    curve448_XOF_SHAKE256_ELL2_RO.Named "curve448" .expand_message_xof "SHAKE256" .elligator2 "RO" ∧
    curve448_XOF_SHAKE256_ELL2_NU.Named "curve448" .expand_message_xof "SHAKE256" .elligator2 "NU" ∧
    edwards448_XOF_SHAKE256_ELL2_RO.Named "edwards448" .expand_message_xof "SHAKE256" .elligator2 "RO" ∧
    edwards448_XOF_SHAKE256_ELL2_NU.Named "edwards448" .expand_message_xof "SHAKE256" .elligator2 "NU" ∧
    secp256k1_XMD_SHA256_SSWU_RO.Named "secp256k1" .expand_message_xmd "SHA-256" .simple_swu "RO" ∧
    secp256k1_XMD_SHA256_SSWU_NU.Named "secp256k1" .expand_message_xmd "SHA-256" .simple_swu "NU" ∧
    BLS12381G1_XMD_SHA256_SSWU_RO.Named "BLS12381G1" .expand_message_xmd "SHA-256" .simple_swu "RO" ∧
    BLS12381G1_XMD_SHA256_SSWU_NU.Named "BLS12381G1" .expand_message_xmd "SHA-256" .simple_swu "NU" ∧
    BLS12381G2_XMD_SHA256_SSWU_RO.Named "BLS12381G2" .expand_message_xmd "SHA-256" .simple_swu "RO" ∧
    BLS12381G2_XMD_SHA256_SSWU_NU.Named "BLS12381G2" .expand_message_xmd "SHA-256" .simple_swu "NU" := by
  unfold Suite.Named IsField
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide +kernel, List.prefix_refl _, by decide +kernel⟩

section
variable {p m : ℕ} [NeZero p] [GF.OddPrime p] {F : Type} [Field F] [DecidableEq F] [Basis F p m] [Basis.Lawful F]
  {sqrt : F → F} {A B ctr Z : F}

/-! A test by which the kernel decides in large fields that a cubic polynomial has no root. -/

private def evaluate {α : Type} : List (GF p) → (List (GF p) → α) → α
  | [], k => k []
  | a :: l, k => seq a.val fun n => evaluate l fun l => k (.ofNat p n :: l)

/-- Evaluates `x` before `k` is entered. -/
private def force {α : Type} (x : F) (k : F → α) : α :=
  evaluate (toVector x).toList fun l => k (ofVector (.ofFn fun i => l.getD i 0))

omit [GF.OddPrime p] [DecidableEq F] in
private theorem force_eq {α : Type} (x : F) (k : F → α) : force x k = k x := by
  have (l : List (GF p)) (k : List (GF p) → α) : evaluate l k = k l := by
    induction l generalizing k <;> simp [evaluate, seq_eq, GF.ofNat_val, *]
  rw [force, this]
  exact congrArg k ((congrArg _ (Vector.ext fun i hi => by simp)).trans (Basis.Lawful.left_inv x))

/-- The product of `a + b X + c X^2` and `X` modulo `X^3 + A X + B`. -/
private def shift (A B : F) : F × F × F → F × F × F
  | (a, b, c) => (-B * c, a - A * c, b)

/-- `t^(2^i) X^(k mod 2^i)`. -/
private def power (A B : F) (k : ℕ) : ℕ → F × F × F → F × F × F
  | 0, t => t
  | i + 1, (a, b, c) =>
    force (a * a - 2 * B * b * c) fun a' => force (2 * a * b - 2 * A * b * c - B * c * c) fun b' =>
      force (2 * a * c + b * b - A * c * c) fun c' =>
        power A B k i (if k / 2 ^ i % 2 = 1 then shift A B (a', b', c') else (a', b', c'))

/-- The resultant of `X^q - X` and `X^3 + A X + B` is not zero. -/
private def coprime (A B : F) : Bool :=
  let (a, b, c) := power A B (q F) ((q F).log2 + 1) (1, 0, 0)
  let (r, s, t) := ((a, b - 1, c), shift A B (a, b - 1, c), shift A B (shift A B (a, b - 1, c)))
  r.1 * (s.2.1 * t.2.2 - s.2.2 * t.2.1) - s.1 * (r.2.1 * t.2.2 - r.2.2 * t.2.1) + t.1 * (r.2.1 * s.2.2 - r.2.2 * s.2.1) ≠ 0

omit [GF.OddPrime p] in
private theorem no_root_of_coprime (h : coprime A B) (x : F) : g A B x ≠ 0 := fun e => by
  let value (t : F × F × F) := t.1 + t.2.1 * x + t.2.2 * x ^ 2
  have loop (k i t) : value (power A B k i t) = value t ^ 2 ^ i * x ^ (k % 2 ^ i) := by
    induction i generalizing t with
    | zero => simp [power, Nat.mod_one]
    | succ i ih =>
      obtain ⟨a, b, c⟩ := t
      simp only [power, force_eq]
      rw [ih, Nat.mod_pow_succ, pow_add x, pow_succ' 2, pow_mul, mul_comm (2 ^ i), pow_mul, mul_comm (x ^ _), ← mul_assoc,
        ← mul_pow]
      congr 2
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with h | h <;> simp only [h, value, shift, g] at e ⊢ <;> grind
  have := loop (q F) ((q F).log2 + 1) (1, 0, 0)
  rw [Nat.mod_eq_of_lt Nat.lt_log2_self, pow_q x] at this
  simp only [coprime, shift, g, value, zero_mul, add_zero, one_pow, one_mul] at h e this
  generalize power A B _ _ _ = t at h this
  grind

/-- `Z` meets the criteria and is the first candidate that does (H.2), and the curve has no point of order two. -/
structure Recommended (A B ctr Z : F) : Prop where
  criteria : SSWU A B Z
  first : IsFirst (SSWU A B) ctr Z
  no_root : ∀ x, g A B x ≠ 0

private abbrev Rejected (roots : List F) (A B Z : F) : Prop :=
  is_square Z ∨ Z = -1 ∨ (∃ x ∈ roots, g A B x - Z = 0) ∨ ¬is_square (g A B (B / (Z * A)))

omit [GF.OddPrime p] in
private theorem Recommended.of_check (n : ℕ) {roots : List F}
    (c : ((A ≠ 0 ∧ B ≠ 0) ∧ ¬is_square Z ∧ Z ≠ -1 ∧ coprime A (B - Z) ∧ is_square (g A B (B / (Z * A)))) ∧ coprime A B ∧
      (∀ i < n, Rejected roots A B (ctr + i) ∧ Rejected roots A B (-(ctr + i))) ∧
      (Z = ctr + n ∨ Rejected roots A B (ctr + n) ∧ Z = -(ctr + n))) : Recommended A B ctr Z := by
  obtain ⟨⟨h₀, h₁, h₂, h₃, h₄⟩, h, before, last⟩ := c
  have c : SSWU A B Z := ⟨h₀, h₁, h₂, is_irreducible_iff.2 fun x => by
    simpa [g, add_sub_assoc] using no_root_of_coprime h₃ x, h₄⟩
  have r {Z} (h : Rejected roots A B Z) (c : SSWU A B Z) : False := by
    obtain h | h | ⟨x, -, h⟩ | h := h
    exacts [c.2 h, c.3 h, is_irreducible_iff.1 c.4 x h, h c.5]
  exact ⟨c, ⟨n, fun i hi => ⟨r (before i hi).1, r (before i hi).2⟩, c, last.imp_right (.imp_left r)⟩,
    no_root_of_coprime h⟩

/-- F.2 with F.2.1.1 gives the mapping of 6.6.2 if the curve has no point of order two. -/
theorem F2.sswu_eq_any (c : SSWU A B Z) (s : IsSqrt sqrt) (h : ∀ x, g A B x ≠ 0) :
    F2.map_to_curve_simple_swu (sqrt_ratio Z) A B Z = Rfc9380.map_to_curve_simple_swu sqrt A B Z :=
  F2.sswu_eq c s fun x _ hv => isSqrtRatio (mt is_square_iff.2 c.2) (mul_ne_zero (h x) hv) hv

theorem F2.sswu_eq_3mod4 (c : SSWU A B Z) (s : IsSqrt sqrt) (h : q F % 4 = 3) :
    F2.map_to_curve_simple_swu (sqrt_ratio_3mod4 sqrt Z · · h) A B Z = Rfc9380.map_to_curve_simple_swu sqrt A B Z :=
  F2.sswu_eq c s fun _ _ hv => isSqrtRatio_3mod4 s h (mt is_square_iff.2 c.2) _ hv

theorem F2.sswu_eq_5mod8 (c : SSWU A B Z) (s : IsSqrt sqrt) (h : q F % 8 = 5) :
    F2.map_to_curve_simple_swu (sqrt_ratio_5mod8 sqrt Z · · h) A B Z = Rfc9380.map_to_curve_simple_swu sqrt A B Z :=
  F2.sswu_eq c s fun _ _ hv => isSqrtRatio_5mod8 s h (mt is_square_iff.2 c.2) _ hv

end

/-- On `y^2 = x^3 + x + 2` over `GF(11)`, which has a point of order two, F.2 with F.2.1.1 leaves the curve. -/
theorem F2.sswu_ne : let (A, B, Z) : GF 11 × GF 11 × GF 11 := (1, 2, 7)
    SSWU A B Z ∧ ¬Weierstrass.OnCurve ⟨A, B⟩ (some (F2.map_to_curve_simple_swu (sqrt_ratio Z) A B Z 0)) :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    show ¬_ = _ by decide +kernel⟩

/-- 8.2. -/
theorem P256.recommended : Recommended A B 1 Z :=
  .of_check 9 (by decide +kernel) (roots := [
    0x27ce16bd9177f5fcb6454e0a7a69b5d17045511a5071ad31245dddc858a600be,
    0x48dfcc08865b85551a06f7103bd1e7cba546c6d343aab821411414a65f2cec68,
    0xb7c510404222d940ec52b81032e9a5530e4746463fd7f999ec093897e15e94a2])

/-- 8.3. -/
theorem P384.recommended : Recommended A B 1 Z :=
  .of_check 11 (by decide +kernel) (roots := [
    0x7b44f62219109d236df4c931b126d1707bf9e09ad323225746f09464adc895aa799393a5aea007ee013a569c4da9d6ec,
    0xc00480a496b8b84db0a774551433440479e00b5e1774b15faade7f2640154229f4469c20b999a4630b3413e75ebfb9e9,
    0x76c2f35bde3de09989860ef105d996ef8271729777d5ff4c880adfa462f04d6763d7b98ebed92311f5f27a90458bf888,
    0x7509726cf5aae8ce6768e3ee95c68cca7493a8666fc791519748b9a7476bc408935af5e7f4781eb37f68138fd580e71f,
    0x969eee21f98ab39cd0a3e25b5b6422f07d385f42a0827b4dd6b7d706c22d01ce7b86a9998f7dfcce7978b0c5918992e0,
    0xbbe71fbc4de708a6462d3f162a3e1fc7cb3365d4c3b7cb22284222d59f489eb1494fb424a06603ae33f6f7fb336aa9f8,
    0x3497fa7a0e93b676f6fe7c3396c14fa0ff3c709cdcf053b0203deeaa71c88caaceb664bfa58887a2ea8248dfd7973e7a])

/-- 8.4. -/
theorem P521.recommended : Recommended A B 1 Z :=
  .of_check 3 (by decide +kernel) (roots := [
    0x304bbbe411b25da4e79ada81524f3e6cd0095507d72352aa6500cacc765d6c817d3bf8bc478ae2537fa572f6330823231baf5be02eb91293355a0223040df8ee23,
    0x127c5b790ad6aae65ed9cc32ffee018f0c91983945ea3ad7ed7aba990b0443a71f32e4c055777d4276af16c491e1d9a8963e8b698a7f7fbe699a1b11a801a4299b9])

/-- 8.7. -/
theorem secp256k1.recommended : Recommended A' B' 1 Z :=
  .of_check 10 (by decide +kernel) (roots := [
    0x39b19f124df8c72d167db2e896cfada2ad80117ccfac44895c7d709be2067e50,
    0x675727b8a8195fbb56870d1449ca4c34700dac9c57b5eb23755365cb6bf97da7,
    0x89291c84de3e11f1041da6957255eed5fc964a4df050df221d6ad4ce6ab9c5a5,
    0x8b4e674b2a6c1ca5766a8cd6f035de0295615458453141e3d750a6d4badf41e5])

/-- 8.8.1. -/
theorem BLS12381G1.recommended : Recommended A' B' 1 Z :=
  .of_check 10 (by decide +kernel) (roots := [
    0xaec7a8e91014e2c57ac978dbaadfe8ab30b600b8faa33a0117d2878f4a057ff242b586cdbe8bf9f03c5ce1cc225282c,
    0x1541a79a03dad407500d3bdda199414f0323ecc9326bfb781fef8bca072e09a28117a61429e700c48c9e45cdcf8bc18a,
    0x6002cbb3a3671f40a41bc2c6d65502632c10a2c2f0068d5602a06e58bd1f78fa29358337bed199c48d3495a661c8846,
    0x13dce07ba3b1cebbf716c1dfa991b561cdea8f93d400961faa7dbb788afda8614799d36e078f8dc495a3e646d2982499,
    0x177b9c25a5a51b5e6d9409e207b1ef9d2d0a1c7d2d4c6016f0170222b0673a2f7c4fe115749c20c7a4c24c2dcf642c4c])

/-- 8.8.2. -/
theorem BLS12381G2.recommended : Recommended A' B' I Z :=
  .of_check 2 (by decide +kernel) (roots := [
    ⟨0xb9d43a1c9bdb43aa4ba3c9c54ee8b7a5e0bfaf246e9c520155882b4e7d55a43fd6d0b7dcf69f08c278303b72ca10365,
     0xe63ce486fc2325fa6616b19ee5d215d066b5092ac9b4d9f51d84fec0edb9be0213ef480e1ea0f73927bfc48d35ea746⟩,
    ⟨0xeeede90ea829cd10ca01e3950764d0510d1053cffec2b446af5f2d7a60a15033fe07dc60702bbd1fb8de24968b03c6e,
     0x4e1ad4ba42085f544b364f6137dbc49ecfa1348a06b7a0155d55419ea84166851d4fcaf25f185027de80e65c1696142⟩,
    ⟨0x29958cacf13baf4d99c41ea0320d4b043747f3d53b5349e56dc99787d3e40926461b5a0282c39d0bae67ba63af27c1d,
     0x114886b62429fe14786140ca06c30207083e75305a59a092548dc11ebd6bcab1fa3c34a9f91946a713919bdc5c8dc755⟩])

/-- 8.5, 8.6. -/
theorem elligator2_recommended : IsFirst (¬is_square ·) 1 curve25519.Z ∧ IsFirst (¬is_square ·) 1 curve448.Z :=
  ⟨⟨1, by decide +kernel⟩, ⟨0, by decide +kernel⟩⟩

end Standards.Rfc9380
