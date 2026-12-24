import Proof.Constants
import Proof.Derive.Bytes
import Proof.FourthRoot.Distance
import Proof.Standard

/-! # P-384 and P-521 -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

/-- The constants as numbers. -/
structure Nums where
  eta : ℕ
  x0 : ℕ
  B : ℕ
  Binv : ℕ
  K : ℕ
  sqrt2 : ℕ

/-- The equations that the constants satisfy modulo p; r is a square root of eta. -/
def Nums.Check (N : Nums) (p b r : ℕ) : Prop :=
  (3 * N.eta ^ 2 + b ^ 2) % p = 4 % p ∧ N.eta % p = r * r % p ∧ (2 * N.x0 + N.eta) % p = b % p ∧
    p % 16 = 15 ∧ 12 * N.B % p = b % p ∧ N.B * N.Binv % p = 1 % p ∧
    (N.K + 3 * N.Binv ^ 2) % p = 0 % p ∧ N.sqrt2 ^ 2 % p = 2 % p

instance (N : Nums) (p b r : ℕ) : Decidable (N.Check p b r) := by unfold Nums.Check; infer_instance

theorem cast_eq_of_mod {a b : ℕ} (h : a % C.p = b % C.p) : (a : C.F) = b :=
  (ZMod.natCast_eq_natCast_iff' a b C.p).2 h

def Nums.toConstsFourth (N : Nums) (C : Curve) (r : ℕ) (h : N.Check C.p C.b r) : ConstsFourth C where
  eta := N.eta
  x0 := N.x0
  B := N.B
  Binv := N.Binv
  K := N.K
  sqrt2 := N.sqrt2
  eta_sq := by have := cast_eq_of_mod h.1; push_cast at this; linear_combination this
  eta_isSquare := ⟨r, by have := cast_eq_of_mod h.2.1; push_cast at this; exact this⟩
  x0_eq := by have := cast_eq_of_mod h.2.2.1; push_cast at this; exact this
  p_mod := h.2.2.2.1
  B_eq := by have := cast_eq_of_mod h.2.2.2.2.1; push_cast at this; exact this
  Binv_eq := by have := cast_eq_of_mod h.2.2.2.2.2.1; push_cast at this; exact this
  K_eq := by have := cast_eq_of_mod h.2.2.2.2.2.2.1; push_cast at this; linear_combination this
  sqrt2_sq := by have := cast_eq_of_mod h.2.2.2.2.2.2.2; push_cast at this; exact this

/-- The constants for P-384. -/
def n384 : Nums where
  eta := 0x845ccca4518b017c7bf29387008baacdaef1f011e2738edcc8580f0bc2be6538bc1a8af8d6e628f73a6e669528b03980
  x0 := 0x976a3181c859f3340e4db8f271b64125b495d62e8e06d91a9d5dfcc1c6aa9110851dd749d9a45452f80bb12cd59df8b7
  B := 0xf9996ea352da93530cb68073a854ae6cc20277b3ea8ac56c2aec560bf156f5f150872f758b83e6cd18e07b6a11a90393
  Binv := 0x6f7f55cc600614b0ffd5078096ee9f79c89429ca74e53f88b907935559fb2ef46505c9e57c75c94549bab302c076fdaf
  K := 0x9d1e655f868f02fff48dcdee14151ddb80643c1406d0ca10dfe6fc52009540ab95e80435a5f744f6e1846675c7224837
  sqrt2 := 0x83da5b0a808954ec4da354c3d9a24626426da013408406c410ecf78879b99d711354f9802677568aa327717821c98efb

def k384 : ConstsFourth P384 := n384.toConstsFourth P384
  0xceb02dee858fb83385c4c165f2ef5bc3e2e963a24babe99ea3be1d2eaa4e6d66510415c7495d256a86497bd83d6e13b5
  (by decide +kernel)

/-- The constants for P-521. -/
def n521 : Nums where
  eta := 0x11c11923d7e4f8f94da2055207af2e371806c693e6d80714db2fe92493b2db008ce4b75e9515601c292f22b39e23fff77c36576a1a6b8029c739b8021d0996f8a14
  x0 := 0x19ac1d63df19f4682a2b9228092e1d0e7b71b3899f70ca0e4205d11202b30a080898551a8004b3e68741213c36d7dd923a1e7fe9ef0c294cc3f29e27f01e8f05a75
  B := 0xb1771a8f72cbd7b782a18cd822b9e07013e2e78987a22441d44f6460cc213ec0d2c72cc4c6d3b536f4ec86e5651a4ecfeb447452a0afc3af142945c2a708f15a95
  Binv := 0x63ffb50fc2ae89f85be61e5543ac253df157bcfec40387806f5a18ca088e3804698f12655ba0e70ff46e855a2da6d0eadff96a4958ce072184ab47c3d98263fab6
  K := 0x148bfa5f420a34949539d2bdfc264eeeeb077688e44fbf0ad8f6d0edb37bd6b533281000518e19f1b9ffbe0fe9ed8a3c2200b8f875e523868c70c1e5bf55bad6375
  sqrt2 := 0x200000000000000000000000000000000000000000000000000000000000000000

def k521 : ConstsFourth P521 := n521.toConstsFourth P521
  0x1ef69eb4a04f0c3c756a4af5c715b3faaf656f92191a255749a82c67c9cbdac1fdfcb3040737ab4fa3c7a51cec51db5f8c3c98a865c49f2cbc76467c370fc0072dc
  (by decide +kernel)

theorem le_of_nat (C : Curve) (a d e : ℕ) (hd : 0 < d)
    (h : (a * 2 ^ C.bits + 2 * (2 ^ C.bits - C.p) * (d * C.p)) * 2 ^ e ≤ d * C.p * 2 ^ C.bits) :
    (a : ℝ) / (d * C.p) + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) ≤ 1 / 2 ^ e := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : ((a : ℝ) * 2 ^ C.bits + 2 * (2 ^ C.bits - C.p) * (d * C.p)) * 2 ^ e ≤ d * C.p * 2 ^ C.bits := by
    have := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_sub C.p_upper.le] at this
    exact this
  have e1 : (a : ℝ) / (d * C.p) + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits)
      = ((a : ℝ) * 2 ^ C.bits + 2 * (2 ^ C.bits - C.p) * (d * C.p)) / (d * C.p * 2 ^ C.bits) := by
    field_simp
  rw [e1, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h'

theorem success_near_half (k : Consts C) (e : ℕ) (h : (2 * |trace C| + 1) * 2 ^ e ≤ 2 * C.p) {P : C.Point}
    (h0 : P ≠ 0) (hB : ¬k.IsP0 P) :
    |(#{c | (k.sampleMixed P c).isSome} : ℝ) / (2 * C.p) - 1 / 2| ≤ 1 / 2 ^ e := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  refine (k.success_le h0 hB).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem boundMixed (k : Consts C) (e : ℕ)
    (h : (((trace C).natAbs * C.p + 2 * (trace C).natAbs ^ 2 + 8 * C.p) * 2 ^ C.bits
        + 2 * (2 ^ C.bits - C.p) * (2 * C.p * C.p)) * 2 ^ e ≤ 2 * C.p * C.p * 2 ^ C.bits) :
    tv k.mapMixed + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) ≤ 1 / 2 ^ e := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  refine le_trans ?_ (le_of_nat C _ (2 * C.p) e (Nat.mul_pos two_pos C.p_prime.pos) h)
  have := k.tv_mapCore_le
  rw [Consts.tv_mapMixed]
  have e1 : |(trace C : ℝ)| / (2 * C.p) + (trace C / C.p) ^ 2 + 4 / C.p
      = (((trace C).natAbs * C.p + 2 * (trace C).natAbs ^ 2 + 8 * C.p : ℕ) : ℝ) / ((2 * C.p : ℕ) * C.p) := by
    push_cast [Nat.cast_natAbs]; rw [sq_abs]; field_simp; ring
  linarith

theorem pointwise (k : Consts C) (e : ℕ)
    (h : ((|trace C - 1| + 1) * C.n + (trace C - 1) ^ 2) * 2 ^ e ≤ C.p ^ 2) {P : C.Point} (h0 : P ≠ 0)
    (hB : ¬k.IsP0 P) : |(fibre k.mapMixed P : ℝ) * C.n / C.p ^ 2 - 1| ≤ 1 / 2 ^ e := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have b := k.abs_fibre_sub_le h0 hB
  rw [Consts.fibre_mapMixed]
  have e1 : (fibre k.mapCore P : ℝ) * C.n / C.p ^ 2 - 1
      = ((fibre k.mapCore P : ℝ) - C.p ^ 2 / C.n) * (C.n / C.p ^ 2) := by field_simp
  rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < C.n / C.p ^ 2)]
  refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
  have e2 : (|(trace C : ℝ) - 1| + 1 + (trace C - 1) ^ 2 / C.n) * (C.n / C.p ^ 2)
      = ((|(trace C : ℝ) - 1| + 1) * C.n + (trace C - 1) ^ 2) / C.p ^ 2 := by field_simp
  rw [e2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- P-384: on uniform bytes the output is within 2^-195 of uniform. -/
theorem tv_bytesMixed_384 : tv (fromBytes k384.toConsts.mapMixed) ≤ 1 / 2 ^ 195 :=
  (tv_fromBytes_le _).trans (boundMixed k384.toConsts 195 (by decide +kernel))

/-- P-384: every finite point but P0 has probability (1 ± 2^-194) / n on uniform field elements. -/
theorem pointwise_384 {P : P384.Point} (h0 : P ≠ 0) (hx : ¬k384.toConsts.IsP0 P) :
    |(fibre k384.toConsts.mapMixed P : ℝ) * P384.n / P384.p ^ 2 - 1| ≤ 1 / 2 ^ 194 :=
  pointwise k384.toConsts 194 (by decide +kernel) h0 hx

/-- P-521: on uniform bytes the output is within 2^-263 of uniform. -/
theorem tv_bytesMixed_521 : tv (fromBytes k521.toConsts.mapMixed) ≤ 1 / 2 ^ 263 :=
  (tv_fromBytes_le _).trans (boundMixed k521.toConsts 263 (by decide +kernel))

/-- P-521: every finite point but P0 has probability (1 ± 2^-262) / n on uniform field elements. -/
theorem pointwise_521 {P : P521.Point} (h0 : P ≠ 0) (hx : ¬k521.toConsts.IsP0 P) :
    |(fibre k521.toConsts.mapMixed P : ℝ) * P521.n / P521.p ^ 2 - 1| ≤ 1 / 2 ^ 262 :=
  pointwise k521.toConsts 262 (by decide +kernel) h0 hx

/-- P-384: except at O and P0, one try of the sampler succeeds with probability 1/2 ± 2^-194. -/
theorem success_384 {P : P384.Point} (h0 : P ≠ 0) (hB : ¬k384.toConsts.IsP0 P) :
    |(#{c | (k384.toConsts.sampleMixed P c).isSome} : ℝ) / (2 * P384.p) - 1 / 2| ≤ 1 / 2 ^ 194 :=
  success_near_half _ 194 (by decide +kernel) h0 hB

/-- P-521: except at O and P0, one try of the sampler succeeds with probability 1/2 ± 2^-262. -/
theorem success_521 {P : P521.Point} (h0 : P ≠ 0) (hB : ¬k521.toConsts.IsP0 P) :
    |(#{c | (k521.toConsts.sampleMixed P c).isSome} : ℝ) / (2 * P521.p) - 1 / 2| ≤ 1 / 2 ^ 262 :=
  success_near_half _ 262 (by decide +kernel) h0 hB

end HashToGroup.Proof
