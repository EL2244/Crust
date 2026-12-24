import Theorems.Rfc8032.Common

/-! RFC 8032, section 5.1. -/
namespace Standards.Rfc8032.Ed25519
open Rfc7748 Edwards

theorem sqrt_minus_one : (2 ^ ((p - 1) / 4) : F) ^ 2 = -1 := by decide +kernel

theorem sqrt_some {a x : F} (h : sqrt a = some x) : x ^ 2 = a := by
  simp only [sqrt] at h
  split_ifs at h with h1 h2 <;> obtain rfl := Option.some.inj h
  · exact h1
  · rw [mul_pow, sqrt_minus_one, h2]; ring

theorem sqrt_none {a : F} : sqrt a = none ↔ ¬IsSquare a := by
  refine ⟨fun h ha => ?_, fun h => Option.eq_none_iff_forall_ne_some.2 fun x hx => h ⟨x, by rw [← sqrt_some hx, sq]⟩⟩
  have := sqrt_five (by decide +kernel) ha
  simp only [sqrt] at h
  split_ifs at h; tauto

theorem den_ne (y : F) : d * y ^ 2 + 1 ≠ 0 := fun h =>
  a_sub_ne (E := edwards25519) y (by change -1 - d * y ^ 2 = 0; linear_combination -h)

theorem candidate (u : F) {v : F} (hv : v ≠ 0) : u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8) = (u / v) ^ ((p + 3) / 8) := by
  have := fermat hv
  rw [show p - 1 = 8 * ((p - 5) / 8) + 4 by decide +kernel] at this
  rw [show (p + 3) / 8 = (p - 5) / 8 + 1 by decide +kernel, div_pow, eq_div_iff (pow_ne_zero _ hv)]
  generalize (p - 5) / 8 = e at *
  linear_combination u ^ (e + 1) * this

/-- The candidate root of erratum 5758 has the same square up to the sign. -/
theorem candidate_5758 (u : F) {v : F} (hv : v ≠ 0) : let x := u * (u * v) ^ ((p - 5) / 8)
    x ^ 2 = ((u / v) ^ ((p + 3) / 8)) ^ 2 ∨ x ^ 2 = -((u / v) ^ ((p + 3) / 8)) ^ 2 := by
  have := fermat hv
  rw [show p - 1 = (4 * ((p - 5) / 8) + 2) * 2 by decide +kernel, pow_mul, sq_eq_one_iff] at this
  rw [← candidate u hv]
  generalize (p - 5) / 8 = e at *
  have s : (u * v ^ 3 * (u * v ^ 7) ^ e) ^ 2 = (u * (u * v) ^ e) ^ 2 * (v ^ (4 * e + 2)) ^ 3 := by ring
  rcases this with h | h <;> rw [s, h] <;> [left; right] <;> ring

/-- The equation that the erratum prints does not hold, here for `y = 3`, the ordinate of a point. -/
theorem candidate_5758_ne : let (u, v) : F × F := (3 ^ 2 - 1, d * 3 ^ 2 + 1)
    u * (u * v) ^ ((p - 5) / 8) ≠ (u / v) ^ ((p + 3) / 8) ∧ (decode (bytesLE 3)).isSome := by decide +kernel

/-- Steps 2 and 3 of 5.1.3, for a candidate root `c u v`. -/
private def root (c : F → F → F) (y : F) : Option F :=
  let u := y ^ 2 - 1
  let v := d * y ^ 2 + 1
  let x := c u v
  if v * x ^ 2 = u then some x else if v * x ^ 2 = -u then some (x * 2 ^ ((p - 1) / 4)) else none

private theorem root_sound {c} (x y) (h : root c y = some x) : edwards25519.OnCurve (x, y) := by
  change -1 * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2
  simp only [root] at h
  split_ifs at h with h1 h2 <;> obtain rfl := Option.some.inj h
  · linear_combination -h1
  · rw [mul_pow, sqrt_minus_one]; linear_combination h2

private theorem root_complete {c : F → F → F} (hc : ∀ u v, v ≠ 0 →
    c u v ^ 2 = ((u / v) ^ ((p + 3) / 8)) ^ 2 ∨ c u v ^ 2 = -((u / v) ^ ((p + 3) / 8)) ^ 2)
    (x y) (h : edwards25519.OnCurve (x, y)) : (root c y).isSome := by
  have hv := den_ne y
  have := sqrt_five (by decide +kernel) (a := (y ^ 2 - 1) / (d * y ^ 2 + 1))
    ⟨x, by change -1 * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 at h; rw [div_eq_iff hv]; linear_combination h⟩
  have : c (y ^ 2 - 1) (d * y ^ 2 + 1) ^ 2 = (y ^ 2 - 1) / (d * y ^ 2 + 1) ∨
      c (y ^ 2 - 1) (d * y ^ 2 + 1) ^ 2 = -((y ^ 2 - 1) / (d * y ^ 2 + 1)) := by
    rcases hc (y ^ 2 - 1) _ hv with e | e <;> rcases this with e' | e' <;> simp [e, e']
  rw [← neg_div, eq_div_iff hv, eq_div_iff hv, mul_comm _ (d * y ^ 2 + 1)] at this
  simp only [root]
  split_ifs <;> first | rfl | tauto

private def decodeWith (c : F → F → F) (s : Vector Byte 32) : Option (F × F) :=
  (GF.ofNat? p (natOfBytesLE s % 2 ^ 255)).bind fun y => (root c y).bind fun x =>
    if x = 0 ∧ ((natOfBytesLE s).testBit 255).toNat = 1 then none
    else some (if ((natOfBytesLE s).testBit 255).toNat ≠ x.val % 2 then -x else x, y)

private theorem decode_eq (s : Vector Byte 32) :
    decode s = decodeWith (fun u v => u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)) s := by
  simp only [decode, decodeWith, root, Option.bind_eq_bind]
  congr; funext y; split_ifs <;> rfl

/-- The constant of `dom2` is not the encoding of a point. -/
theorem prefix_not_point (h) : decode (first 32 (ascii "SigEd25519 no Ed25519 collisions") h) = none := by
  revert h; decide +kernel

private theorem scale {r : Extended F} {P : edwards25519.Point} (h : Represents r P) {c : F} (hc : c ≠ 0) :
    Represents ⟨c * r.x, c * r.y, c * r.z, c * r.t⟩ P :=
  ⟨mul_ne_zero hc h.z, by simp only [h.x]; ring, by simp only [h.y]; ring, by simp only [h.t]; ring⟩

theorem represents_zero {Z : F} (h : Z ≠ 0) : Represents ⟨0, Z, Z, 0⟩ (0 : edwards25519.Point) :=
  ⟨h, (zero_mul _).symm, (one_mul _).symm, show 0 = 0 * 1 * Z by ring⟩

theorem represents_add {r s : Extended F} {P Q : edwards25519.Point} (hr : Represents r P) (hs : Represents s Q) :
    Represents (add r s) (P + Q) := by
  convert scale (hr.add hs) (c := 4) (by decide +kernel) using 1
  simp only [add, addExtended, show edwards25519.a = -1 from rfl]
  congr 1 <;> ring

theorem represents_double {r : Extended F} {P : edwards25519.Point} (hr : Represents r P) :
    Represents (double r) (P + P) := by
  have c : -1 * P.1.1 ^ 2 + P.1.2 ^ 2 = 1 + d * P.1.1 ^ 2 * P.1.2 ^ 2 := P.2
  have t : d * r.t * r.t = r.y ^ 2 - r.x ^ 2 - r.z ^ 2 := by
    rw [hr.x, hr.y, hr.t]; linear_combination -r.z ^ 2 * c
  convert scale (hr.add hr) (c := -1) (by decide +kernel) using 1
  simp only [double, addExtended, show edwards25519.a = -1 from rfl, t]
  congr 1 <;> ring

private theorem length_PH' (v : Scheme) (x h) : (v.PH x h).length ≤ max x.length 64 := by
  cases v <;> simp [Scheme.PH]

theorem nat_encode (x y : F) : natOfBytesLE (encode (x, y)) = y.val + 2 ^ 255 * (x.val % 2) := by
  have := nat_setTop (n := 31) (y.bytesLE 32) (x.val % 2) (by omega)
    (by rw [nat_bytesLE]; exact y.val_lt.trans (by decide +kernel))
  rwa [nat_bytesLE] at this

private theorem decodeWith_eq_some {c : F → F → F} (hc : ∀ u v, v ≠ 0 →
    c u v ^ 2 = ((u / v) ^ ((p + 3) / 8)) ^ 2 ∨ c u v ^ 2 = -((u / v) ^ ((p + 3) / 8)) ^ 2)
    {s : Vector Byte 32} {P : F × F} : decodeWith c s = some P ↔ edwards25519.OnCurve P ∧ encode P = s := by
  have lt : natOfBytesLE s < 2 ^ 256 := by simpa using natOfBytesLE_lt s
  have h0 : ((natOfBytesLE s).testBit 255).toNat < 2 := by cases Nat.testBit .. <;> simp
  have hn : natOfBytesLE s / 2 ^ 255 = ((natOfBytesLE s).testBit 255).toNat := by rw [Nat.toNat_testBit]; omega
  rw [decodeWith, decode_iff (by decide +kernel) h0 hn (root c) root_sound (root_complete hc), ← nat_encode]
  exact and_congr_right fun _ => ⟨natOfBytesLE_inj, fun h => by rw [h]⟩

/-- Decoding is the inverse of encoding: it accepts the encodings of points and nothing else. -/
theorem decode_eq_some {s : Vector Byte 32} {P : F × F} : decode s = some P ↔ edwards25519.OnCurve P ∧ encode P = s :=
  decode_eq s ▸ decodeWith_eq_some fun u _ hv => .inl (by rw [candidate u hv])

/-- 5.1.3 with the candidate root of erratum 5758. -/
def decode5758 (s : Vector Byte 32) : Option (F × F) := do
  let n := natOfBytesLE s
  let x_0 := (n.testBit 255).toNat
  let y ← GF.ofNat? p (n % 2 ^ 255)
  let u := y ^ 2 - 1
  let v := d * y ^ 2 + 1
  let x := u * (u * v) ^ ((p - 5) / 8)
  let x ← if v * x ^ 2 = u then some x else if v * x ^ 2 = -u then some (x * 2 ^ ((p - 1) / 4)) else none
  if x = 0 ∧ x_0 = 1 then none else some (if x_0 ≠ x.val % 2 then -x else x, y)

theorem decode5758_eq (s : Vector Byte 32) : decode5758 s = decode s := by
  have : decode5758 s = decodeWith (fun u v => u * (u * v) ^ ((p - 5) / 8)) s := by
    simp only [decode5758, decodeWith, root, Option.bind_eq_bind]
    congr; funext y; split_ifs <;> rfl
  exact Option.ext fun _ => by rw [this, decodeWith_eq_some fun u _ hv => candidate_5758 u hv, decode_eq_some]

theorem encode_inj {P Q : edwards25519.Point} (h : encode P.1 = encode Q.1) : P = Q :=
  Subtype.ext (Option.some.inj ((decode_eq_some.2 ⟨P.2, h⟩).symm.trans (decode_eq_some.2 ⟨Q.2, rfl⟩)))

theorem mul_eq (n : ℕ) (P : edwards25519.Point) : mul n P.1 = (n • P).1 :=
  (iterate_nsmul Represents (.ofAffine 0) (.ofAffine P) (fun _ _ _ _ => represents_add) n).toAffine

private theorem order : addOrderOf edwards25519.base = L := order_edwards25519.1
theorem L_nsmul : L • edwards25519.base = 0 := order ▸ addOrderOf_nsmul_eq_zero _
private theorem coprime : Nat.Coprime 8 L := by decide +kernel

/-- The integer `k` of signing and verification. -/
def challenge (v : Scheme) (R A : Vector Byte 32) (M : Bytes) (hM : Short M) : ℕ :=
  natOfBytesLE (v.H (R ++ A ++ v.PH M) (by have := length_PH' v M (by omega); simp; omega))

/-- The integer `r` of signing. -/
def nonce (v : Scheme) (k : Vector Byte 32) (M : Bytes) (hM : Short M) : ℕ :=
  natOfBytesLE (v.H (first 32 ((SHA512 k (by simp)).toList.drop 32) ++ v.PH M) (by have := length_PH' v M (by omega); simp; omega))

variable {e : Equation} {v : Scheme} {A : Vector Byte 32} {M : Bytes} {σ : Vector Byte 64} {hM : Short M}

private def Check (e : Equation) (R' A' : F × F) (S k : ℕ) : Prop :=
  match e with
  | .multiplied => mul 8 (mul S B) = edwards25519.add (mul 8 R') (mul 8 (mul k A'))
  | .plain => mul S B = edwards25519.add R' (mul k A')

private theorem holds_iff (A' R' : edwards25519.Point) (S k : ℕ) : e.Holds 8 edwards25519.base R' A' S k ↔ Check e R'.1 A'.1 S k := by
  have (n : ℕ) : mul n B = (n • edwards25519.base).1 := mul_eq n edwards25519.base
  cases e <;> simp only [Equation.Holds, Check, this, mul_eq, ← Point.val_add, Subtype.ext_iff]

private theorem verify_eq : verify e v A M σ hM ↔ ∃ R' S A', decode (first 32 σ.toList) = some R' ∧
    GF.ofNat? L (natOfBytesLE (first 32 (σ.toList.drop 32))) = some S ∧ decode A = some A' ∧
    Check e R' A' S.val (challenge v (first 32 σ.toList) A M hM) := by
  unfold verify challenge
  extract_lets _ R k
  change _ ↔ ∃ R' S A', decode R = _ ∧ _ ∧ _ ∧ Check _ _ _ _ k
  generalize k = k, decode R = R', decode A = A, GF.ofNat? L _ = S
  cases R' <;> cases S <;> cases A <;> cases e <;> dsimp only <;> rw [Id.run_pure] <;> simp [Check]

/-- What verification accepts, in terms of the group. -/
theorem verify_iff : verify e v A M σ hM ↔ ∃ (A' R' : edwards25519.Point) (S : GF L),
    A = encode A'.1 ∧ σ = encode R'.1 ++ S.bytesLE 32 ∧
    e.Holds 8 edwards25519.base R' A' S.val (challenge v (encode R'.1) A M hM) := by
  simp only [verify_eq, decode_eq_some, GF.ofNat?_eq_some, holds_iff]
  constructor
  · rintro ⟨R', S, A', ⟨hR, eR⟩, hS, ⟨hA, eA⟩, h⟩
    have hS : S.bytesLE 32 = first 32 (σ.toList.drop 32) := natOfBytesLE_inj (by rw [nat_bytesLE, hS])
    exact ⟨⟨A', hA⟩, ⟨R', hR⟩, S, eA.symm, by rw [hS, eR]; exact (halves (n := 32) σ).symm, by rw [eR]; exact h⟩
  · rintro ⟨A', R', S, rfl, rfl, h⟩
    obtain ⟨h1, h2⟩ := first_append (encode R'.1) (S.bytesLE 32) (h := by simp) (h' := by simp)
    rw [h1, h2]
    exact ⟨R', S, A', ⟨R'.2, rfl⟩, nat_bytesLE .., ⟨A'.2, rfl⟩, h⟩

theorem sign_eq (k : Vector Byte 32) : sign v k M hM = let R := encode (mul (nonce v k M hM % L) B)
    R ++ (GF.ofNat L (nonce v k M hM + challenge v R (publicKey k) M hM % L * secretScalar k)).bytesLE 32 := by
  unfold sign nonce challenge; rfl

/-- A signature passes both equations. -/
theorem verify_sign (k : Vector Byte 32) : verify e v (publicKey k) M (sign v k M hM) hM := by
  have (n : ℕ) : mul n B = (n • edwards25519.base).1 := mul_eq n edwards25519.base
  refine verify_iff.2 ⟨secretScalar k • edwards25519.base, (nonce v k M hM % L) • edwards25519.base, .ofNat L _,
    by rw [publicKey, this], by rw [sign_eq, this], ?_⟩
  rw [GF.val_ofNat]
  exact Equation.holds_sign L_nsmul

private theorem parts {P Q : edwards25519.Point} {S S' : GF L}
    (h : encode P.1 ++ S.bytesLE 32 = encode Q.1 ++ S'.bytesLE 32) : P = Q ∧ S = S' := by
  obtain ⟨h1, h2⟩ := Vector.append_inj h
  exact ⟨encode_inj h1, GF.ext (by simpa only [nat_bytesLE] using congrArg (natOfBytesLE ·.toList) h2)⟩

theorem multiplied_of_plain (h : verify .plain v A M σ hM) : verify .multiplied v A M σ hM := by
  obtain ⟨A', R', S, h1, h2, h3⟩ := verify_iff.1 h
  exact verify_iff.2 ⟨A', R', S, h1, h2, Equation.multiplied_of_plain h3⟩

/-- The two equations agree where `A` and `R` are in the subgroup that `B` generates. -/
theorem multiplied_iff_plain {A' R' : edwards25519.Point} {S : GF L} (hA : L • A' = 0) (hR : L • R' = 0) :
    verify .multiplied v (encode A'.1) M (encode R'.1 ++ S.bytesLE 32) hM =
      verify .plain v (encode A'.1) M (encode R'.1 ++ S.bytesLE 32) hM := by
  rw [Bool.eq_iff_iff]
  refine ⟨fun h => ?_, multiplied_of_plain⟩
  obtain ⟨A'', R'', S', h1, h2, h3⟩ := verify_iff.1 h
  obtain rfl := encode_inj h1
  obtain ⟨rfl, rfl⟩ := parts h2
  exact verify_iff.2 ⟨_, _, _, rfl, rfl, (Equation.multiplied_iff_plain coprime L_nsmul hR hA).1 h3⟩

/-- Two valid signatures with the same first half are equal. -/
theorem S_unique {R S S' : Vector Byte 32} (h : verify e v A M (R ++ S) hM) (h' : verify e v A M (R ++ S') hM) :
    S = S' := by
  obtain ⟨A₁, R₁, S₁, h1, h2, h3⟩ := verify_iff.1 h
  obtain ⟨A₂, R₂, S₂, h4, h5, h6⟩ := verify_iff.1 h'
  obtain ⟨rfl, rfl⟩ := Vector.append_inj h2
  obtain ⟨h7, rfl⟩ := Vector.append_inj h5
  obtain rfl := encode_inj h7
  obtain rfl := encode_inj (h1.symm.trans h4)
  rw [GF.ext (Equation.S_unique coprime order S₁.val_lt S₂.val_lt h3 h6)]

/-- The three most significant bits of a signature are zero. -/
theorem top_bits (k : Vector Byte 32) : natOfBytesLE (sign v k M hM) < 2 ^ (512 - 3) := by
  obtain ⟨_, R, S, -, h, -⟩ := verify_iff.1 (verify_sign (e := .plain) (v := v) (M := M) (hM := hM) k)
  have h1 : natOfBytesLE (encode R.1) < 2 ^ 256 := by simpa using natOfBytesLE_lt (encode R.1)
  have h2 : S.val < 2 ^ 253 := S.val_lt.trans (by decide +kernel)
  rw [h, Vector.toList_append, natOfBytesLE_append, nat_bytesLE, Vector.length_toList]
  omega

end Standards.Rfc8032.Ed25519
