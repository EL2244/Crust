import Theorems.Rfc8032.Common

/-! RFC 8032, section 5.2. -/
set_option exponentiation.threshold 1000

namespace Standards.Rfc8032.Ed448
open Rfc7748 Edwards

theorem sqrt_some {a x : F} (h : sqrt a = some x) : x ^ 2 = a := by
  simp only [sqrt] at h
  split_ifs at h with h1
  exact Option.some.inj h ▸ h1

theorem sqrt_none {a : F} : sqrt a = none ↔ ¬IsSquare a := by
  refine ⟨fun h ha => ?_, fun h => Option.eq_none_iff_forall_ne_some.2 fun x hx => h ⟨x, by rw [← sqrt_some hx, sq]⟩⟩
  have := sqrt_three (by decide +kernel) ha
  simp only [sqrt] at h
  split_ifs at h

theorem den_ne (y : F) : d * y ^ 2 - 1 ≠ 0 := fun h =>
  a_sub_ne (E := edwards448) y (by change 1 - d * y ^ 2 = 0; linear_combination -h)

theorem candidate (u : F) {v : F} (hv : v ≠ 0) :
    u ^ 3 * v * (u ^ 5 * v ^ 3) ^ ((p - 3) / 4) = (u / v) ^ ((p + 1) / 4) := by
  have e₁ : p - 1 = 4 * ((p - 3) / 4) + 2 := by decide +kernel
  have hv' := e₁ ▸ fermat hv
  rw [show (p + 1) / 4 = (p - 3) / 4 + 1 by decide +kernel, div_pow, eq_div_iff (pow_ne_zero _ hv)]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu' := e₁ ▸ fermat hu
  generalize (p - 3) / 4 = e at *
  linear_combination u ^ (e + 1) * u ^ (4 * e + 2) * hv' + u ^ (e + 1) * hu'

/-- The candidate root of erratum 5759 has the same square. -/
theorem candidate_5759 (u : F) {v : F} (hv : v ≠ 0) :
    (u * (u * v) ^ ((p - 3) / 4)) ^ 2 = ((u / v) ^ ((p + 1) / 4)) ^ 2 := by
  have e₁ : p - 1 = 4 * ((p - 3) / 4) + 2 := by decide +kernel
  have hv' := e₁ ▸ fermat hv
  rw [show (p + 1) / 4 = (p - 3) / 4 + 1 by decide +kernel, div_pow, div_pow, eq_div_iff (by positivity)]
  generalize (p - 3) / 4 = e at *
  linear_combination u ^ (2 * e + 2) * hv'

/-- The equation that the erratum prints does not hold, here for `y = 8`, the ordinate of a point. -/
theorem candidate_5759_ne : let (u, v) : F × F := (8 ^ 2 - 1, d * 8 ^ 2 - 1)
    u * (u * v) ^ ((p - 3) / 4) ≠ (u / v) ^ ((p + 1) / 4) ∧ (decode (bytesLE 8)).isSome := by decide +kernel

/-- Steps 2 and 3 of 5.2.3, for a candidate root `c u v`. -/
private def root (c : F → F → F) (y : F) : Option F :=
  let u := y ^ 2 - 1
  let v := d * y ^ 2 - 1
  let x := c u v
  if v * x ^ 2 ≠ u then none else some x

private theorem root_sound {c} (x y) (h : root c y = some x) : edwards448.OnCurve (x, y) := by
  change 1 * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2
  simp only [root] at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  linear_combination -(not_not.1 h1)

private theorem root_complete {c : F → F → F} (hc : ∀ u v, v ≠ 0 → c u v ^ 2 = ((u / v) ^ ((p + 1) / 4)) ^ 2)
    (x y) (h : edwards448.OnCurve (x, y)) : (root c y).isSome := by
  have hv := den_ne y
  have := sqrt_three (by decide +kernel) (a := (y ^ 2 - 1) / (d * y ^ 2 - 1))
    ⟨x, by change 1 * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 at h; rw [div_eq_iff hv]; linear_combination h⟩
  rw [← hc _ _ hv, eq_div_iff hv, mul_comm _ (d * y ^ 2 - 1)] at this
  simp only [root]
  split_ifs <;> first | rfl | tauto

private def decodeWith (c : F → F → F) (s : Vector Byte 57) : Option (F × F) :=
  (GF.ofNat? p (natOfBytesLE s % 2 ^ 455)).bind fun y => (root c y).bind fun x =>
    if x = 0 ∧ ((natOfBytesLE s).testBit 455).toNat = 1 then none
    else some (if ((natOfBytesLE s).testBit 455).toNat ≠ x.val % 2 then -x else x, y)

private theorem decode_eq (s : Vector Byte 57) :
    decode s = decodeWith (fun u v => u ^ 3 * v * (u ^ 5 * v ^ 3) ^ ((p - 3) / 4)) s := by
  simp only [decode, decodeWith, root, Option.bind_eq_bind]
  congr; funext y; split <;> rfl

/-- `r` represents the point `P`. -/
structure Represents (r : Projective) (P : edwards448.Point) : Prop where
  z : r.z ≠ 0
  x : r.x = P.1.1 * r.z
  y : r.y = P.1.2 * r.z

theorem Represents.ofAffine (P : edwards448.Point) : Represents (.ofAffine P.1) P :=
  ⟨one_ne_zero, (mul_one _).symm, (mul_one _).symm⟩

theorem Represents.toAffine {r : Projective} {P : edwards448.Point} (hr : Represents r P) : r.toAffine = P.1 := by
  simp [Projective.toAffine, hr.x, hr.y, hr.z]

theorem represents_zero {Z : F} (h : Z ≠ 0) : Represents ⟨0, Z, Z⟩ 0 := ⟨h, (zero_mul _).symm, (one_mul _).symm⟩

private theorem sum {P Q : edwards448.Point} {k : F} (hk : k ≠ 0) :
    let (f, g) := (1 - d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2, 1 + d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2)
    Represents ⟨(P.1.1 * Q.1.2 + Q.1.1 * P.1.2) * f * k, (P.1.2 * Q.1.2 - 1 * P.1.1 * Q.1.1) * g * k, f * g * k⟩ (P + Q) := by
  obtain ⟨hg, hf⟩ := Edwards.den_ne P.2 Q.2
  refine ⟨mul_ne_zero (mul_ne_zero hf hg) hk, ?_, ?_⟩
  · change _ = _ / _ * _; rw [div_mul_eq_mul_div, eq_div_iff hg]; ring
  · change _ = _ / _ * _; rw [div_mul_eq_mul_div, eq_div_iff hf]; change _ = (_ - 1 * _ * _) * _; ring

theorem represents_add {r s : Projective} {P Q : edwards448.Point} (hr : Represents r P) (hs : Represents s Q) :
    Represents (add r s) (P + Q) := by
  convert sum (P := P) (Q := Q) (pow_ne_zero 4 (mul_ne_zero hr.z hs.z)) using 1
  simp only [add, hr.x, hr.y, hs.x, hs.y]
  congr 1 <;> ring

theorem represents_double {r : Projective} {P : edwards448.Point} (hr : Represents r P) :
    Represents (double r) (P + P) := by
  have c : 1 * P.1.1 ^ 2 + P.1.2 ^ 2 = 1 + d * P.1.1 ^ 2 * P.1.2 ^ 2 := P.2
  have t : d * P.1.1 * P.1.1 * P.1.2 * P.1.2 = P.1.1 ^ 2 + P.1.2 ^ 2 - 1 := by linear_combination -c
  convert sum (P := P) (Q := P) (neg_ne_zero.2 (pow_ne_zero 4 hr.z)) using 1
  simp only [double, hr.x, hr.y, t]
  congr 1 <;> ring

theorem nat_encode (x y : F) : natOfBytesLE (encode (x, y)) = y.val + 2 ^ 455 * (x.val % 2) := by
  have := nat_setTop (n := 56) (y.bytesLE 57) (x.val % 2) (by omega)
    (by rw [nat_bytesLE]; exact y.val_lt.trans (by decide +kernel))
  rwa [nat_bytesLE] at this

private theorem decodeWith_eq_some {c : F → F → F} (hc : ∀ u v, v ≠ 0 → c u v ^ 2 = ((u / v) ^ ((p + 1) / 4)) ^ 2)
    {s : Vector Byte 57} {P : F × F} : decodeWith c s = some P ↔ edwards448.OnCurve P ∧ encode P = s := by
  have lt : natOfBytesLE s < 2 ^ 456 := by simpa using natOfBytesLE_lt s
  have h0 : ((natOfBytesLE s).testBit 455).toNat < 2 := by cases Nat.testBit .. <;> simp
  have hn : natOfBytesLE s / 2 ^ 455 = ((natOfBytesLE s).testBit 455).toNat := by rw [Nat.toNat_testBit]; omega
  rw [decodeWith, decode_iff (by decide +kernel) h0 hn (root c) root_sound (root_complete hc), ← nat_encode]
  exact and_congr_right fun _ => ⟨natOfBytesLE_inj, fun h => by rw [h]⟩

/-- Decoding is the inverse of encoding: it accepts the encodings of points and nothing else. -/
theorem decode_eq_some {s : Vector Byte 57} {P : F × F} : decode s = some P ↔ edwards448.OnCurve P ∧ encode P = s :=
  decode_eq s ▸ decodeWith_eq_some fun u _ hv => by rw [candidate u hv]

/-- 5.2.3 with the candidate root of erratum 5759. -/
def decode5759 (s : Vector Byte 57) : Option (F × F) := do
  let n := natOfBytesLE s
  let x_0 := (n.testBit 455).toNat
  let y ← GF.ofNat? p (n % 2 ^ 455)
  let u := y ^ 2 - 1
  let v := d * y ^ 2 - 1
  let x := u * (u * v) ^ ((p - 3) / 4)
  if v * x ^ 2 ≠ u then none
  else if x = 0 ∧ x_0 = 1 then none
  else some (if x_0 ≠ x.val % 2 then -x else x, y)

theorem decode5759_eq (s : Vector Byte 57) : decode5759 s = decode s := by
  have : decode5759 s = decodeWith (fun u v => u * (u * v) ^ ((p - 3) / 4)) s := by
    simp only [decode5759, decodeWith, root, Option.bind_eq_bind]
    congr; funext y; split <;> rfl
  exact Option.ext fun _ => by rw [this, decodeWith_eq_some fun u _ hv => candidate_5759 u hv, decode_eq_some]

theorem encode_inj {P Q : edwards448.Point} (h : encode P.1 = encode Q.1) : P = Q :=
  Subtype.ext (Option.some.inj ((decode_eq_some.2 ⟨P.2, h⟩).symm.trans (decode_eq_some.2 ⟨Q.2, rfl⟩)))

theorem mul_eq (n : ℕ) (P : edwards448.Point) : mul n P.1 = (n • P).1 :=
  (iterate_nsmul Represents (.ofAffine 0) (.ofAffine P) (fun _ _ _ _ => represents_add) n).toAffine

private theorem order : addOrderOf edwards448.base = L := order_edwards448.1
theorem L_nsmul : L • edwards448.base = 0 := order ▸ addOrderOf_nsmul_eq_zero _
private theorem coprime : Nat.Coprime 4 L := by decide +kernel

/-- The integer `k` of signing and verification. -/
def challenge (v : Scheme) (R A : Vector Byte 57) (M : Bytes) : ℕ :=
  natOfBytesLE (v.H (R ++ A ++ v.PH M))

/-- The integer `r` of signing. -/
def nonce (v : Scheme) (k : Vector Byte 57) (M : Bytes) : ℕ :=
  natOfBytesLE (v.H (first 57 ((SHAKE256 k 114).toList.drop 57) ++ v.PH M))

variable {e : Equation} {v : Scheme} {A : Vector Byte 57} {M : Bytes} {σ : Vector Byte 114}

private def Check (e : Equation) (R' A' : F × F) (S k : ℕ) : Prop :=
  match e with
  | .multiplied => mul 4 (mul S B) = edwards448.add (mul 4 R') (mul 4 (mul k A'))
  | .plain => mul S B = edwards448.add R' (mul k A')

private theorem holds_iff (A' R' : edwards448.Point) (S k : ℕ) : e.Holds 4 edwards448.base R' A' S k ↔ Check e R'.1 A'.1 S k := by
  have (n : ℕ) : mul n B = (n • edwards448.base).1 := mul_eq n edwards448.base
  cases e <;> simp only [Equation.Holds, Check, this, mul_eq, ← Point.val_add, Subtype.ext_iff]

private theorem verify_eq : verify e v A M σ ↔ ∃ R' S A', decode (first 57 σ.toList) = some R' ∧
    GF.ofNat? L (natOfBytesLE (first 57 (σ.toList.drop 57))) = some S ∧ decode A = some A' ∧
    Check e R' A' S.val (challenge v (first 57 σ.toList) A M) := by
  unfold verify challenge
  extract_lets R k
  change _ ↔ ∃ R' S A', decode R = _ ∧ _ ∧ _ ∧ Check _ _ _ _ k
  generalize k = k, decode R = R', decode A = A, GF.ofNat? L _ = S
  cases R' <;> cases S <;> cases A <;> cases e <;> dsimp only <;> rw [Id.run_pure] <;> simp [Check]

/-- What verification accepts, in terms of the group. -/
theorem verify_iff : verify e v A M σ ↔ ∃ (A' R' : edwards448.Point) (S : GF L),
    A = encode A'.1 ∧ σ = encode R'.1 ++ S.bytesLE 57 ∧
    e.Holds 4 edwards448.base R' A' S.val (challenge v (encode R'.1) A M) := by
  simp only [verify_eq, decode_eq_some, GF.ofNat?_eq_some, holds_iff]
  constructor
  · rintro ⟨R', S, A', ⟨hR, eR⟩, hS, ⟨hA, eA⟩, h⟩
    have hS : S.bytesLE 57 = first 57 (σ.toList.drop 57) := natOfBytesLE_inj (by rw [nat_bytesLE, hS])
    exact ⟨⟨A', hA⟩, ⟨R', hR⟩, S, eA.symm, by rw [hS, eR]; exact (halves (n := 57) σ).symm, by rw [eR]; exact h⟩
  · rintro ⟨A', R', S, rfl, rfl, h⟩
    obtain ⟨h1, h2⟩ := first_append (encode R'.1) (S.bytesLE 57) (h := by simp) (h' := by simp)
    rw [h1, h2]
    exact ⟨R', S, A', ⟨R'.2, rfl⟩, nat_bytesLE .., ⟨A'.2, rfl⟩, h⟩

theorem sign_eq (k : Vector Byte 57) : sign v k M = let R := encode (mul (nonce v k M % L) B)
    R ++ (GF.ofNat L (nonce v k M + challenge v R (publicKey k) M % L * secretScalar k)).bytesLE 57 := by
  unfold sign nonce challenge; rfl

/-- A signature passes both equations. -/
theorem verify_sign (k : Vector Byte 57) : verify e v (publicKey k) M (sign v k M) := by
  have (n : ℕ) : mul n B = (n • edwards448.base).1 := mul_eq n edwards448.base
  refine verify_iff.2 ⟨secretScalar k • edwards448.base, (nonce v k M % L) • edwards448.base, .ofNat L _,
    by rw [publicKey, this], by rw [sign_eq, this], ?_⟩
  rw [GF.val_ofNat]
  exact Equation.holds_sign L_nsmul

private theorem parts {P Q : edwards448.Point} {S S' : GF L}
    (h : encode P.1 ++ S.bytesLE 57 = encode Q.1 ++ S'.bytesLE 57) : P = Q ∧ S = S' := by
  obtain ⟨h1, h2⟩ := Vector.append_inj h
  exact ⟨encode_inj h1, GF.ext (by simpa only [nat_bytesLE] using congrArg (natOfBytesLE ·.toList) h2)⟩

theorem multiplied_of_plain (h : verify .plain v A M σ) : verify .multiplied v A M σ := by
  obtain ⟨A', R', S, h1, h2, h3⟩ := verify_iff.1 h
  exact verify_iff.2 ⟨A', R', S, h1, h2, Equation.multiplied_of_plain h3⟩

/-- The two equations agree where `A` and `R` are in the subgroup that `B` generates. -/
theorem multiplied_iff_plain {A' R' : edwards448.Point} {S : GF L} (hA : L • A' = 0) (hR : L • R' = 0) :
    verify .multiplied v (encode A'.1) M (encode R'.1 ++ S.bytesLE 57) =
      verify .plain v (encode A'.1) M (encode R'.1 ++ S.bytesLE 57) := by
  rw [Bool.eq_iff_iff]
  refine ⟨fun h => ?_, multiplied_of_plain⟩
  obtain ⟨A'', R'', S', h1, h2, h3⟩ := verify_iff.1 h
  obtain rfl := encode_inj h1
  obtain ⟨rfl, rfl⟩ := parts h2
  exact verify_iff.2 ⟨_, _, _, rfl, rfl, (Equation.multiplied_iff_plain coprime L_nsmul hR hA).1 h3⟩

/-- Two valid signatures with the same first half are equal. -/
theorem S_unique {R S S' : Vector Byte 57} (h : verify e v A M (R ++ S)) (h' : verify e v A M (R ++ S')) :
    S = S' := by
  obtain ⟨A₁, R₁, S₁, h1, h2, h3⟩ := verify_iff.1 h
  obtain ⟨A₂, R₂, S₂, h4, h5, h6⟩ := verify_iff.1 h'
  obtain ⟨rfl, rfl⟩ := Vector.append_inj h2
  obtain ⟨h7, rfl⟩ := Vector.append_inj h5
  obtain rfl := encode_inj h7
  obtain rfl := encode_inj (h1.symm.trans h4)
  rw [GF.ext (Equation.S_unique coprime order S₁.val_lt S₂.val_lt h3 h6)]

/-- The ten most significant bits of a signature are zero. -/
theorem top_bits (k : Vector Byte 57) : natOfBytesLE (sign v k M) < 2 ^ (912 - 10) := by
  obtain ⟨_, R, S, -, h, -⟩ := verify_iff.1 (verify_sign (e := .plain) (v := v) (M := M) k)
  have h1 : natOfBytesLE (encode R.1) < 2 ^ 456 := by simpa using natOfBytesLE_lt (encode R.1)
  have h2 : S.val < 2 ^ 446 := S.val_lt.trans (by decide +kernel)
  rw [h, Vector.toList_append, natOfBytesLE_append, nat_bytesLE, Vector.length_toList]
  omega

end Standards.Rfc8032.Ed448
