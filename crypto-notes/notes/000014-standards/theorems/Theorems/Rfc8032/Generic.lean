import Theorems.Rfc8032.Common

/-! RFC 8032, sections 2 and 3. -/
namespace Standards.Rfc8032

/-! ## 2 -/

/-- The bits of the octets are the bits given, and then zeros. -/
theorem bits_octets (s : Bits) :
    bitsOfBytesLsb (octets s) = s ++ .replicate (8 * ceilDiv s.length 8 - s.length) false := by
  rw [octets, bitsOfBytesLsb_bytesOfBitsLsb, Vector.toList_cast, Vector.toList_append]; simp

theorem example_octets (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool) :
    (octets [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]).toList.map BitVec.toNat =
      [b7.toNat * 128 + b6.toNat * 64 + b5.toNat * 32 + b4.toNat * 16 + b3.toNat * 8 + b2.toNat * 4 + b1.toNat * 2 +
        b0.toNat,
       b15.toNat * 128 + b14.toNat * 64 + b13.toNat * 32 + b12.toNat * 16 + b11.toNat * 8 + b10.toNat * 4 +
        b9.toNat * 2 + b8.toNat] := by
  have byte : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∃ x : Byte, (bitsLsb x).toList = [b0, b1, b2, b3, b4, b5, b6, b7] ∧
      x.toNat = b7.toNat * 128 + b6.toNat * 64 + b5.toNat * 32 + b4.toNat * 16 + b3.toNat * 8 + b2.toNat * 4 +
        b1.toNat * 2 + b0.toNat := by decide +kernel
  obtain ⟨⟨x0, h0, e0⟩, x1, h1, e1⟩ := And.intro (byte b0 b1 b2 b3 b4 b5 b6 b7) (byte b8 b9 b10 b11 b12 b13 b14 b15)
  rw [← e0, ← e1]
  refine congrArg (List.map BitVec.toNat) (bitsOfBytesLsb_injective (a₂ := [x0, x1]) ?_)
  rw [bits_octets]; simp [bitsOfBytesLsb, h0, h1, ceilDiv]

/-- The two conversions are inverse on whole octets. -/
theorem octets_bits (X : Bytes) : (octets (bitsOfBytesLsb X)).toList = X := by
  apply bitsOfBytesLsb_injective
  rw [bits_octets, show 8 * ceilDiv _ 8 - _ = 0 by simp [ceilDiv]; omega]; simp

theorem length_ascii : (ascii "SigEd25519 no Ed25519 collisions").length = 32 ∧ (ascii "SigEd448").length = 8 := by
  decide +kernel

/-- A flag and a context can be read off the front of a string. -/
theorem context_inj {x x' : Byte} {C C' : Context} {M M' : Bytes}
    (h : [x] ++ ([OCTET (OLEN C) C.2] ++ (C ++ M)) = [x'] ++ ([OCTET (OLEN C') C'.2] ++ (C' ++ M'))) : x = x' ∧ C = C' := by
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact ⟨h.1, Subtype.ext (List.append_inj h.2.2 (congrArg BitVec.toNat h.2.1)).1⟩

/-! ## 3 -/

namespace EdDSA
open Edwards
variable {p b : ℕ} [NeZero p] [GF.OddPrime p] {X : EdDSA p b}

/-- The conditions on the parameters, where item 1 is `GF.OddPrime p`. -/
structure Valid (X : EdDSA p b) : Prop where
  size : p < 2 ^ (b - 1)
  encoding : Function.Injective X.encoding
  c : X.c = 2 ∨ X.c = 3
  n : X.c ≤ X.n ∧ X.n < b
  d : ¬IsSquare X.d
  a : X.a ≠ 0 ∧ IsSquare X.a
  B : X.B ≠ (0, 1) ∧ X.E.OnCurve X.B
  L : X.L.Prime ∧ Odd X.L ∧ X.E.mul X.L X.B = (0, 1) ∧ 2 ^ X.c * X.L = Nat.card X.E.Point

/-- The points form a group under the formulas, by the instance for complete curves. -/
theorem Valid.complete (h : X.Valid) : X.E.Complete := ⟨GF.two_ne_zero', h.a.2, h.a.1, h.d⟩

theorem Valid.den_ne (h : X.Valid) {x₁ y₁ x₂ y₂ : GF p} (h₁ : X.E.OnCurve (x₁, y₁)) (h₂ : X.E.OnCurve (x₂, y₂)) :
    1 + X.d * x₁ * x₂ * y₁ * y₂ ≠ 0 ∧ 1 - X.d * x₁ * x₂ * y₁ * y₂ ≠ 0 :=
  @Edwards.den_ne _ _ X.E _ _ _ _ h.complete h₁ h₂

/-- On a complete curve, items 2 and 10 give room for `ENC(S)`, so that the bound on `L` in `sizes` excludes nothing. -/
theorem L_lt (E : Edwards (GF p)) [E.Complete] {c L : ℕ} (hb : 0 < b) (size : p < 2 ^ (b - 1))
    (card : 2 ^ c * L = Nat.card E.Point) : L < 2 ^ b := by
  have h1 := card_le (E := E)
  have h3 : L ≤ 2 ^ c * L := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  rw [GF.card, ← card] at h1
  omega

omit [GF.OddPrime p] in
theorem toList_encPoint (x y : GF p) : (X.encPoint (x, y)).toList = (X.encoding y).toList ++ [X.negative x] := by
  simp only [encPoint, Vector.toList_cast, Vector.toList_push]

theorem Valid.encPoint_inj (h : X.Valid) {P Q : GF p × GF p} (hP : X.E.OnCurve P) (hQ : X.E.OnCurve Q)
    (e : X.encPoint P = X.encPoint Q) : P = Q := by
  have := h.complete
  obtain ⟨⟨x, y⟩, x', y'⟩ := P, Q
  rw [← Vector.toList_inj, toList_encPoint, toList_encPoint] at e
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
  obtain rfl := h.encoding (Vector.toList_inj.1 e₁)
  have : x ^ 2 = x' ^ 2 := mul_left_cancel₀ (a_sub_ne (E := X.E) y) (by
    simp only [OnCurve] at hP hQ; linear_combination hP - hQ)
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 this
  · rfl
  · simp only [negative, neg_neg, List.cons.injEq, decide_eq_decide, and_true] at e₂
    rcases lt_trichotomy (X.encoding x').toList (X.encoding (-x')).toList with l | l | l
    · exact absurd (e₂.1 l) (lt_asymm l)
    · rw [← h.encoding (Vector.toList_inj.1 l)]
    · exact absurd (e₂.2 l) (lt_asymm l)

theorem Valid.parsePoint_eq_some (h : X.Valid) {s : Vector Bool b} {P : GF p × GF p} :
    X.parsePoint s = some P ↔ X.E.OnCurve P ∧ X.encPoint P = s := by
  have found {P} (e : X.parsePoint s = some P) : X.E.OnCurve P ∧ X.encPoint P = s :=
    by simpa [OnCurve, E] using List.find?_some e
  refine ⟨found, fun hP => ?_⟩
  cases e : X.parsePoint s with
  | none =>
    exact absurd (by simpa [OnCurve, E] using hP) (List.find?_eq_none.1 e P (by simp [GF.mem_elements]))
  | some Q => rw [h.encPoint_inj (found e).1 hP.1 ((found e).2.trans hP.2.symm)]

/-- `B` as an element of the group. -/
def Valid.base (h : X.Valid) : X.E.Point := ⟨X.B, h.B.2⟩

theorem Valid.pureVerify_iff (h : X.Valid) {encA : Vector Bool b} {M : Bits} {σ : Vector Bool (2 * b)} {hM} :
    have := h.complete
    X.pureVerify encA M σ hM ↔ ∃ (A R : X.E.Point) (S : GF X.L),
      encA = X.encPoint A.1 ∧ σ.toList = X.encPoint R.1 ++ X.encInt S ∧
      Equation.multiplied.Holds (2 ^ X.c) h.base R A S.val (natOfBitsLsb (X.H (X.encPoint R.1 ++ encA ++ M))) := by
  intro _
  have holds (A R : X.E.Point) (S k : ℕ) : X.E.mul (2 ^ X.c * S) X.B =
      X.E.add (X.E.mul (2 ^ X.c) R.1) (X.E.mul (2 ^ X.c * k) A.1) ↔
      Equation.multiplied.Holds (2 ^ X.c) h.base R A S k := by
    simp only [Equation.Holds, ← mul_nsmul', Subtype.ext_iff, Point.val_add, Point.val_nsmul]; rfl
  have eq : X.pureVerify encA M σ hM = (X.parsePoint encA).any fun A => (X.parsePoint (first b σ.toList)).any fun R =>
      (GF.ofNat? X.L (natOfBitsLsb (first b (σ.toList.drop b)))).any fun S => X.E.mul (2 ^ X.c * S.val) X.B =
        X.E.add (X.E.mul (2 ^ X.c) R) (X.E.mul (2 ^ X.c * natOfBitsLsb (X.H (first b σ.toList ++ encA ++ M))) A) := by
    simp only [pureVerify]
    cases X.parsePoint encA <;> cases X.parsePoint (first b σ.toList) <;> cases GF.ofNat? X.L _ <;> rfl
  simp only [eq, Option.any_eq_true, h.parsePoint_eq_some, GF.ofNat?_eq_some, decide_eq_true_eq]
  constructor
  · rintro ⟨A, ⟨hA, rfl⟩, R, ⟨hR, eR⟩, S, eS, e⟩
    refine ⟨⟨A, hA⟩, ⟨R, hR⟩, S, rfl, ?_, (holds ..).1 (by simpa only [eR] using e)⟩
    have := bitsLsb_natOfBitsLsb (first b (σ.toList.drop b))
    rw [eS] at this
    have eS : X.encInt S = first b (σ.toList.drop b) := by
      rw [← this, encInt]; congr 1
      exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (S.val_lt.trans_le X.sizes.2.2.1)).symm
    simp [eR, eS, List.take_of_length_le, show 2 * b - b = b by omega]
  · rintro ⟨A, R, S, rfl, eσ, e⟩
    have eR : first b σ.toList = X.encPoint R.1 := by simp [← Vector.toList_inj, eσ]
    exact ⟨A.1, ⟨A.2, rfl⟩, R.1, ⟨R.2, eR.symm⟩, S,
      by simp [eσ, List.take_of_length_le, encInt, natOfBitsLsb_bitsLsb], by simpa only [eR] using (holds ..).2 e⟩

/-- A signature verifies under the key that made it, whatever the hash of the key. -/
theorem Valid.pureVerify_pureSign (h : X.Valid) (k : Vector Bool (2 * b)) (M : Bits) (hM) :
    X.pureVerify (X.encPoint (X.A k)) M (X.pureSign k M hM) hM := by
  have := h.complete
  have hB : X.L • h.base = 0 := Subtype.ext ((Point.val_nsmul ..).trans h.L.2.2.1)
  have red (n : ℕ) : (n % X.L) • h.base = n • h.base := (nsmul_eq_mod_nsmul n hB).symm
  refine h.pureVerify_iff.2 ⟨X.s k • h.base, _ • h.base, .ofNat _ _, congrArg _ (Point.val_nsmul _ h.base).symm,
    by rw [Point.val_nsmul]; exact Vector.toList_append, Equation.multiplied_of_plain ?_⟩
  rw [Equation.Holds, GF.val_ofNat, red, add_nsmul, mul_nsmul', Point.val_nsmul]; rfl

theorem Valid.verify_sign (h : X.Valid) (k : Vector Bool b) (M : Bits) (hM) :
    X.verify (X.publicKey k) M (X.sign k M hM) hM :=
  h.pureVerify_pureSign ..

end EdDSA

/-- With a little-endian encoding, the negative elements are the odd ones. -/
theorem negative_iff_odd {p b : ℕ} [NeZero p] [GF.OddPrime p] {X : EdDSA p b}
    (h : ∀ x, natOfBitsLsb (X.encoding x) = x.val) (x : GF p) : X.negative x ↔ x.val % 2 = 1 := by
  rw [EdDSA.negative, decide_eq_true_eq]
  by_cases hx : x = 0
  · subst hx; simp [val_eq_zero.2 rfl]
  have h0 := val_neg_mod_two hx
  have h1 := mt val_eq_zero.1 hx
  have h2 := mt val_eq_zero.1 (neg_ne_zero.2 hx)
  rw [← h, ← h] at h0; rw [← h] at h1 h2 ⊢
  generalize (X.encoding x).toList = u, (X.encoding (-x)).toList = v at *
  match u, v with
  | [], _ | _, [] => contradiction
  | s :: u, t :: v =>
    change (t.toNat + 2 * _) % 2 = 1 - (s.toNat + 2 * _) % 2 at h0
    change _ ↔ (s.toNat + 2 * _) % 2 = 1
    cases s <;> cases t <;> simp [List.cons_lt_cons_iff] at h0 ⊢

end Standards.Rfc8032
