import Theorems.Rfc9380.Suites
import Theorems.Rfc9380Second.AgreeSuites

/-! The two texts have different types for `GF(p^2)`, and agree under the isomorphism `φ`. -/
namespace Standards.Rfc9380Second.Agree
open Rfc9380 (GFp2 toVector ofVector)

/-! ## The second text under an isomorphism of fields -/

section
variable {F F' : Type} [Field F] [Field F'] [DecidableEq F] [DecidableEq F'] [Entries F] [Entries F'] (φ : F ≃+* F')

/-- The isomorphism on points. -/
abbrev points : Option (F × F) → Option (F' × F') := Option.map (Prod.map φ φ)

omit [Entries F] [Entries F']

private theorem map_add (a b : F) (P Q) : Weierstrass.add ⟨φ a, φ b⟩ (points φ P) (points φ Q) = points φ (Weierstrass.add ⟨a, b⟩ P Q) := by
  rcases P with _ | ⟨x, y⟩ <;> rcases Q with _ | ⟨x', y'⟩ <;> try rfl
  simp only [points, Option.map_some, Prod.map, Weierstrass.add, ← map_neg, φ.injective.eq_iff]
  split_ifs <;> simp [map_ofNat]

private theorem map_mul (a b : F) (k P) : Weierstrass.mul ⟨φ a, φ b⟩ k (points φ P) = points φ (Weierstrass.mul ⟨a, b⟩ k P) := by
  unfold Weierstrass.mul
  fun_induction iterate (Weierstrass.add ⟨a, b⟩) none P k <;> rw [iterate] <;> simp_all +zetaDelta [map_add]

private theorem map_descend (i : ℕ) (z t c : F) : descend i (φ z) (φ t) (φ c) = φ (descend i z t c) := by
  fun_induction descend i z t c <;> rw [descend] <;> simp_all [← map_pow, ← _root_.map_mul]

private theorem map_isogeny (k : Isogeny F) (P) :
    Rfc9380Second.Isogeny.map ⟨k.xNum.map φ, k.xDen.map φ, k.yNum.map φ, k.yDen.map φ⟩ (points φ P) = points φ (k.map P) := by
  have (l : List F) (x) : evaluate (l.map φ) (φ x) = φ (evaluate l x) := by induction l <;> simp_all [evaluate]
  rcases P with _ | ⟨x, y⟩
  · rfl
  · simp only [points, Option.map_some, Prod.map, Rfc9380Second.Isogeny.map, this, ← _root_.map_mul, map_eq_zero]
    split_ifs <;> simp

omit [DecidableEq F] [DecidableEq F'] in
private theorem map_onCurve (a b : F) (P) : Weierstrass.OnCurve ⟨φ a, φ b⟩ (points φ P) ↔ Weierstrass.OnCurve ⟨a, b⟩ P := by
  rcases P with _ | ⟨x, y⟩
  · rfl
  · simp only [points, Option.map_some, Prod.map, Weierstrass.OnCurve, ← map_pow, ← _root_.map_mul, ← _root_.map_add,
      φ.injective.eq_iff]

variable [Entries F] [Entries F'] (hq : q F' = q F) (hs : ∀ x, sgn0 (φ x) = sgn0 x)
include hq

private theorem map_isSquare (x : F) : Rfc9380Second.isSquare (φ x) = Rfc9380Second.isSquare x := by
  simp [Rfc9380Second.isSquare, hq, ← map_pow]

private theorem map_tonelliShanks (Z x : F) : Rfc9380Second.tonelliShanks (φ Z) (φ x) = φ (Rfc9380Second.tonelliShanks Z x) := by
  simp [Rfc9380Second.tonelliShanks, oddPart, hq, ← map_descend]

private theorem map_sswuZ {A B Z : F} (h : Rfc9380Second.SswuZ (φ A) (φ B) (φ Z)) : Rfc9380Second.SswuZ A B Z := by
  have g (x) : Rfc9380Second.g (φ A) (φ B) (φ x) = φ (Rfc9380Second.g A B x) := by simp [Rfc9380Second.g]
  simp only [Rfc9380Second.SswuZ, ← _root_.map_mul, ← map_div₀, g, map_isSquare φ hq] at h
  exact ⟨h.1, fun e => h.2.1 (by simp [e]), fun x e => h.2.2.1 (φ x) (by rw [g, e]), h.2.2.2⟩

include hs in
private theorem map_sswu {sqrt sqrt'} (h : ∀ x, sqrt' (φ x) = φ (sqrt x)) (A B Z u : F) :
    Rfc9380Second.sswu sqrt' (φ A) (φ B) (φ Z) (φ u) = Prod.map φ φ (Rfc9380Second.sswu sqrt A B Z u) := by
  have (s : Bool) (y : F) : Rfc9380Second.signed s (φ y) = φ (Rfc9380Second.signed s y) := by simp [Rfc9380Second.signed, hs, apply_ite φ]
  simp only [Rfc9380Second.sswu, Rfc9380Second.g, ← map_one φ, ← map_pow, ← _root_.map_mul, ← _root_.map_add, ← map_neg,
    ← map_div₀, map_eq_zero, ← apply_ite φ, map_isSquare φ hq, h, hs, this, Prod.map]
  congr!

end

/-! ## GF(p^2) -/

section
variable {p : ℕ} [NeZero p] [GF.OddPrime p] {n : GF p} [Fact ¬IsSquare n]

attribute [-instance] Quadratic.instMul Quadratic.instAdd GFp2.instMul GFp2.instAdd in
/-- 2.1. -/
def φ : Quadratic n ≃+* GFp2 p n where
  toFun x := ⟨x.a, x.b⟩
  invFun x := ⟨x.x_1, x.x_2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem I : Rfc9380.I = φ (Quadratic.I : Quadratic n) := rfl

theorem sgn0Quadratic (x : Quadratic n) : Rfc9380.sgn0_m_eq_2 (φ x) = sgn0Quadratic x := by
  have : GF.val (0 : GF p) = 0 := Nat.zero_mod p
  by_cases h : x.a = 0 <;> simp [Rfc9380.sgn0_m_eq_2, Rfc9380Second.sgn0Quadratic, Rfc9380Second.sgn0Prime, toVector, φ, h, this]
  rfl

theorem sgn0 (x : Quadratic n) : Rfc9380.sgn0 (φ x) = sgn0 x := by
  rw [← Rfc9380.sgn0_m_eq_2_eq, sgn0Quadratic, Quadratic.sgn0Quadratic_eq]

theorem isSquareQuadratic [h : Fact (3 < p)] (x : Quadratic n) : Rfc9380.I5.is_square (φ x) = isSquareQuadratic x := by
  let _ := entries (F := GFp2 p n); have := same (F := GFp2 p n)
  rw [Rfc9380.I5.is_square_eq (β := n) (by
      rw [sq]; exact GFp2.ext (show 0 * 0 + n * 1 * 1 = n by simp) (show (0 * 1 + 1 * 0 : GF p) = 0 by simp)), isSquare, map_isSquare φ rfl, Quadratic.isSquareQuadratic_eq h.out]

private theorem hash {S : Suite (Quadratic n)} (DST : Tag) (D) (h : S.expander.short S.k DST = .ok D) (msg count) :
    Rfc9380.hash_to_field (GFp2 p n) D S.L
      (match S.expander with | .xmd _ H => Rfc9380.expand_message_xmd H | .xof _ H => Rfc9380.expand_message_xof H) msg count =
      (S.hash DST msg count).toOption.map (·.map φ) := by
  refine (hashToField (expand h msg)).trans ?_
  simp only [Suite.hash, Rfc9380Second.hashToField]
  change ((Expander.expand _ _ msg DST (count * 2 * S.L)).map _).toOption =
    ((Expander.expand _ _ msg DST (count * 2 * S.L)).map _).toOption.map _
  cases Expander.expand _ _ msg DST (count * 2 * S.L)
  · rfl
  · refine congrArg some (.trans (congrArg _ (funext fun i => ?_)) (Vector.map_ofFn ..).symm)
    exact GFp2.ext (Vector.getElem_ofFn ..) (Vector.getElem_ofFn ..)

private theorem isogenous [Fact (3 < p)] {a b A B Z : Quadratic n} {A' B' Z' h k} {ψ : Isogeny (Quadratic n)}
    (e : isogeny k = ⟨ψ.xNum.map φ, ψ.xDen.map φ, ψ.yNum.map φ, ψ.yDen.map φ⟩) (e' : A' = φ A ∧ B' = φ B ∧ Z' = φ Z) (u) :
    Rfc9380.map_to_curve_simple_swu_AB0 (Rfc9380.sqrt_ts_ct Z' · h) A' B' Z' k.iso_map (φ u) =
      points φ ((Mapping.sswuIsogenous (A := a) (B := b) Z A B ψ).map (Rfc9380Second.tonelliShanks Z) u) := by
  let _ := entries (F := GFp2 p n); have s := same (F := GFp2 p n)
  obtain ⟨rfl, rfl, rfl⟩ := e'
  refine (sswuIsogenous (a := 0) (d := 0) ..).trans ?_
  rw [Mapping.map, e, show (Rfc9380.sqrt_ts_ct (φ Z) · h) = _ from funext fun _ => tonelliShanks ..,
    map_sswu φ rfl (fun x => (s.sgn0 _).symm.trans (sgn0 x)) (map_tonelliShanks φ rfl _)]
  exact map_isogeny φ _ (some _)

end

/-! ## BLS12-381 G2 -/

open Rfc9380 hiding Suite

instance : GF.OddPrime pBls := inferInstanceAs (GF.OddPrime Rfc9380.BLS12381.p)
instance : Fact ¬IsSquare (-1 : GF pBls) := ⟨GF.not_isSquare (by decide +kernel)⟩

instance : Fact (3 < pBls) := ⟨by decide +kernel⟩

attribute [local irreducible] map_to_curve_simple_swu_AB0 Rfc9380Second.sswu Rfc9380Second.Isogeny.map
  Rfc9380Second.tonelliShanks

attribute [-instance] Quadratic.instMul Quadratic.instAdd GFp2.instMul GFp2.instAdd in
/-- 8.8.2: `φ` for the base field. -/
def φ₂ : Fp2 ≃+* Rfc9380.BLS12381G2.F := φ

private theorem curve : Rfc9380.BLS12381G2.E = ⟨φ₂ (0 : Fp2), φ₂ (⟨4, 4⟩ : Fp2)⟩ := congrArg (Weierstrass.mk _) (by decide +kernel)

theorem isogenyG2 : isogeny Rfc9380.BLS12381G2.isogeny =
    ⟨isogenyG2.xNum.map φ₂, isogenyG2.xDen.map φ₂, isogenyG2.yNum.map φ₂, isogenyG2.yDen.map φ₂⟩ := by
  simp only [isogeny, Isogeny.mk.injEq]; decide +kernel

theorem BLS12381G2 : Matches BLS12381G2_XMD_SHA256_SSWU_RO BLS12381G2_XMD_SHA256_SSWU_NU BLS12381G2
    (Rfc9380Second.tonelliShanks ⟨-2, -1⟩) φ₂ (points φ₂) :=
  ⟨by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => (congrArg (Weierstrass.add · _ _) curve).trans (map_add ..),
    fun _ _ => (congrArg (Weierstrass.mul · _ _) curve).trans (map_mul ..), hash,
    fun u => isogenous (n := (-1 : GF pBls)) (a := 0) (b := ⟨4, 4⟩) (A := ⟨0, 240⟩) (B := ⟨1012, 1012⟩) (Z := ⟨-2, -1⟩) isogenyG2
      (by refine ⟨?_, ?_, ?_⟩ <;> apply GFp2.ext <;> decide +kernel) u⟩

theorem validG2 : Rfc9380Second.BLS12381G2.f.Valid := by
  let _ := entries (F := Rfc9380.BLS12381G2.F); have := same (F := Rfc9380.BLS12381G2.F)
  obtain ⟨_, law⟩ := Quadratic.lawful (n := (-1 : GF pBls)) (by decide +kernel)
  have e : Rfc9380.BLS12381G2.A' = φ₂ ⟨0, 240⟩ ∧ Rfc9380.BLS12381G2.B' = φ₂ ⟨1012, 1012⟩ ∧ Rfc9380.BLS12381G2.Z = φ₂ ⟨-2, -1⟩ := by
    decide +kernel
  have c := ((SswuZ ..).1 Rfc9380.BLS12381G2.recommended.criteria).2
  rw [e.1, e.2.1, e.2.2] at c
  refine ⟨⟨by decide +kernel, law.sswuZ_iff.1 (map_sswuZ φ₂ rfl c)⟩, ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩, fun P h => ?_⟩
  have := Rfc9380.BLS12381G2.iso_map_onCurve (Prod.map φ₂ φ₂ P)
    (by rw [Rfc9380.BLS12381G2.E', e.1, e.2.1]; exact (map_onCurve φ₂ _ _ (some P)).2 h)
  rw [Isogeny.map, isogenyG2, curve] at this
  exact (map_onCurve φ₂ ..).1 (map_isogeny φ₂ _ (some P) ▸ this)

theorem frobenius (x : Fp2) : Rfc9380.BLS12381G2.frobenius (φ₂ x) = φ₂ (frobenius x) :=
  (Rfc9380.BLS12381G2.frobenius_eq _).trans ((map_pow φ₂ x _).symm.trans (congrArg φ₂ (Quadratic.pow_p x)))

/-- The isomorphism on ratios. -/
def ratios (R : Ratios Fp2) : Rfc9380.Ratios Rfc9380.BLS12381G2.F := (φ₂ R.xn, φ₂ R.xd, φ₂ R.yn, φ₂ R.yd)

theorem psi (R : Ratios Fp2) : Rfc9380.BLS12381G2.psi (ratios R) = ratios (psi R) ∧
    Rfc9380.BLS12381G2.psi2 (ratios R) = ratios (psi2 R) := by
  have p (k) : (pBls - 1) / k = (Rfc9380.BLS12381.p - 1) / k := rfl
  have I : φ₂ Quadratic.I = Rfc9380.I := rfl
  have mk (a b c d) : ratios ⟨a, b, c, d⟩ = (φ₂ a, φ₂ b, φ₂ c, φ₂ d) := rfl
  rw [Rfc9380Second.psi, psi2, mk, mk, mk, p, p]
  simp only [Rfc9380.BLS12381G2.psi, Rfc9380.BLS12381G2.psi2]
  generalize (Rfc9380.BLS12381.p - 1) / 3 = j, (Rfc9380.BLS12381.p - 1) / 2 = k
  simp only [frobenius, map_div₀, map_pow, _root_.map_add, map_one, map_neg, map_ofNat, one_div, inv_mul_eq_div, I, and_self]

theorem onPoints (P) : Rfc9380.BLS12381G2.affine Rfc9380.BLS12381G2.psi (points φ₂ P) = points φ₂ (onPoints Rfc9380Second.psi P) ∧
    Rfc9380.BLS12381G2.affine Rfc9380.BLS12381G2.psi2 (points φ₂ P) = points φ₂ (onPoints psi2 P) := by
  have (R : Ratios Fp2) : (ratios R).toAffine = Prod.map φ₂ φ₂ R.affine := Prod.ext (map_div₀ ..).symm (map_div₀ ..).symm
  rcases P with _ | ⟨x, y⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨congrArg some ((congrArg _ (psi ⟨x, 1, y, 1⟩).1).trans (this _)),
      congrArg some ((congrArg _ (psi ⟨x, 1, y, 1⟩).2).trans (this _))⟩

/-- G.3: both procedures compute the sum of the relation, in the group of points. -/
theorem clearCofactorG2 : ∃ ψ : Rfc9380.BLS12381G2.E.Point →+ Rfc9380.BLS12381G2.E.Point,
    (∀ P, (ψ P).1 = Rfc9380.BLS12381G2.affine Rfc9380.BLS12381G2.psi P.1) ∧ ∀ P P' Q, P.1 = points φ₂ P' → Spec.ClearsG2 ψ P Q →
      Rfc9380.BLS12381G2.clear_cofactor_bls12381_g2 P.1 = Q.1 ∧ points φ₂ (clearCofactorG2 P') = Q.1 := by
  obtain ⟨ψ, hψ⟩ := Rfc9380.BLS12381G2.endomorphisms _ (.head _)
  have two (P) : Rfc9380.BLS12381G2.affine Rfc9380.BLS12381G2.psi2 P.1 = (ψ (ψ P)).1 := by
    rw [hψ, hψ, Rfc9380.BLS12381G2.psi2_eq]
    obtain ⟨_ | ⟨x, y⟩, _⟩ := P
    exacts [rfl, (Rfc9380.BLS12381G2.affine_toAffine _).1.symm]
  refine ⟨ψ, hψ, fun P P' Q e hQ => ⟨?_, ?_⟩⟩ <;> rw [show Q = _ from hQ]
  · have add (P Q : Rfc9380.BLS12381G2.E.Point) : open BLS12381G2 in P.1 + Q.1 = (P + Q).1 := (Weierstrass.Point.val_add ..).symm
    have sub (P Q : Rfc9380.BLS12381G2.E.Point) : open BLS12381G2 in P.1 - Q.1 = (P - Q).1 := by
      rw [sub_eq_add_neg, Weierstrass.Point.val_add, Weierstrass.Point.val_neg]; rfl
    have c (P : Rfc9380.BLS12381G2.E.Point) : open BLS12381G2 in (-15132376222941642752 : ℤ) * P.1 = (15132376222941642752 • -P).1 := by
      rw [Weierstrass.Point.val_nsmul, Weierstrass.Point.val_neg]; rfl
    have d (P : Rfc9380.BLS12381G2.E.Point) : open BLS12381G2 in (2 : ℤ) * P.1 = (2 • P).1 := (Weierstrass.Point.val_nsmul ..).symm
    simp only [Rfc9380.BLS12381G2.clear_cofactor_bls12381_g2]
    rw [c, d, ← hψ, two, add, c, sub, add, sub, sub]
    exact congrArg _ (by module)
  · have neg (P : Option (Fp2 × Fp2)) : points φ₂ (Weierstrass.neg P) = Weierstrass.neg (points φ₂ P) := by cases P <;> rfl
    simp only [Rfc9380Second.clearCofactorG2, ← map_add, ← map_mul, neg, ← (onPoints _).1, ← (onPoints _).2, ← e]
    rw [← curve]
    simp only [← Weierstrass.Point.val_nsmul, ← hψ, two, ← Weierstrass.Point.val_neg, ← Weierstrass.Point.val_add]
    exact congrArg _ (by module)

end Agree

/-- G.3. -/
theorem psi_iff {x y x' y' : Fp2} : (psi ⟨x, 1, y, 1⟩).affine = (x', y') ↔ Spec.Psi pBls (1 + Quadratic.I) x y x' y' := by
  have : (1 + Quadratic.I : Fp2) ≠ 0 := by decide +kernel
  have f (x : Fp2) : frobenius x = x ^ pBls := (Quadratic.pow_p x).symm
  simp [psi, Ratios.affine, Spec.Psi, f, div_eq_iff, this, eq_comm (b := _ ^ pBls)]

/-! ## The suites meet the relations -/

set_option exponentiation.threshold 521
attribute [local irreducible] sswu elligator2 Isogeny.map Rfc9380.IsogenyMap.iso_map

instance : GF.OddPrime p256 := inferInstanceAs (GF.OddPrime Sp800186.P256.p)
instance : GF.OddPrime p384 := inferInstanceAs (GF.OddPrime Sp800186.P384.p)
instance : GF.OddPrime p521 := inferInstanceAs (GF.OddPrime Sp800186.P521.p)
instance : GF.OddPrime pSecp256k1 := inferInstanceAs (GF.OddPrime Sp800186.secp256k1.p)

private theorem criteria {p : ℕ} [NeZero p] [GF.OddPrime p] [h : Fact (3 < p)] {A B Z : GF p} (c : Rfc9380.SSWU A B Z) :
    (A ≠ 0 ∧ B ≠ 0) ∧ Spec.SswuZ A B Z :=
  let ⟨_, law⟩ := lawful_prime h.out
  ((Agree.SswuZ ..).1 c).imp_right law.sswuZ_iff.1

private instance {id : SuiteId} : Decidable id.Valid := by unfold SuiteId.Valid; infer_instance
private instance {F} [Entries F] {S : Suite F} : Decidable S.Lengths := by unfold Suite.Lengths; split <;> infer_instance

open Weierstrass.Point in
theorem P256.specified : P256.Specified (-10) Rfc9380.P256.E.Point (·.1) :=
  have c := criteria Rfc9380.P256.recommended.criteria
  Suite.specified (lawful_prime (by decide +kernel)) c.2.one (val_add (W := Rfc9380.P256.E))
    (val_nsmul (W := Rfc9380.P256.E)) c (by decide +kernel)

open Weierstrass.Point in
theorem P384.specified : P384.Specified (-12) Rfc9380.P384.E.Point (·.1) :=
  have c := criteria Rfc9380.P384.recommended.criteria
  Suite.specified (lawful_prime (by decide +kernel)) c.2.one (val_add (W := Rfc9380.P384.E))
    (val_nsmul (W := Rfc9380.P384.E)) c (by decide +kernel)

open Weierstrass.Point in
theorem P521.specified : P521.Specified (-4) Rfc9380.P521.E.Point (·.1) :=
  have c := criteria Rfc9380.P521.recommended.criteria
  Suite.specified (lawful_prime (by decide +kernel)) c.2.one (val_add (W := Rfc9380.P521.E))
    (val_nsmul (W := Rfc9380.P521.E)) c (by decide +kernel)

theorem curve25519.specified : curve25519.Specified 2 Rfc7748.curve25519.Point (·.1) :=
  have c := (Agree.Elligator2Curve ..).1 Rfc9380.curve25519.elligator2
  Suite.specified (lawful_prime (by decide +kernel)) c.Z (fun _ _ => rfl)
    (Montgomery.Point.val_nsmul (M := Rfc7748.curve25519)) c (by decide +kernel)

theorem edwards25519.specified : edwards25519.Specified 2 Rfc9380.edwards25519.E.Point (·.1) :=
  have c := (Agree.Elligator2Curve ..).1 Rfc9380.curve25519.elligator2
  Suite.specified (lawful_prime (by decide +kernel)) c.Z (Edwards.Point.val_add (E := Rfc9380.edwards25519.E))
    (Edwards.Point.val_nsmul (E := Rfc9380.edwards25519.E))
    ⟨c, fun _ _ => onCurve_birational (by decide +kernel) (by decide +kernel) one_ne_zero⟩ (by decide +kernel)

theorem curve448.specified : curve448.Specified (-1) Rfc7748.curve448.Point (·.1) :=
  have c := (Agree.Elligator2Curve ..).1 Rfc9380.curve448.elligator2
  Suite.specified (lawful_prime (by decide +kernel)) c.Z (fun _ _ => rfl)
    (Montgomery.Point.val_nsmul (M := Rfc7748.curve448)) c (by decide +kernel)

theorem edwards448.specified : edwards448.Specified (-1) Rfc7748.edwards448.Point (·.1) :=
  have c := (Agree.Elligator2Curve ..).1 Rfc9380.curve448.elligator2
  Suite.specified (lawful_prime (by decide +kernel)) c.Z (Edwards.Point.val_add (E := Rfc7748.edwards448))
    (Edwards.Point.val_nsmul (E := Rfc7748.edwards448))
    ⟨c, fun _ _ => onCurve_fourIsogeny (by decide +kernel)⟩ (by decide +kernel)

open Weierstrass.Point Rfc9380.secp256k1 in
theorem secp256k1.specified : secp256k1.Specified (-11) E.Point (·.1) :=
  have c := criteria recommended.criteria
  Suite.specified (lawful_prime (by decide +kernel)) c.2.one (val_add (W := E)) (val_nsmul (W := E))
    ⟨c, (inferInstance : E.Smooth), (inferInstance : E'.Smooth), fun P h => Agree.Isogeny.map isogeny P ▸ iso_map_onCurve P h⟩
    (by decide +kernel)

open Weierstrass.Point Rfc9380.BLS12381G1 in
theorem BLS12381G1.specified : BLS12381G1.Specified 11 E.Point (·.1) :=
  have c := criteria recommended.criteria
  Suite.specified (lawful_prime (by decide +kernel)) c.2.one (val_add (W := E)) (val_nsmul (W := E))
    ⟨c, (inferInstance : E.Smooth), (inferInstance : E'.Smooth), fun P h => Agree.Isogeny.map isogeny P ▸ iso_map_onCurve P h⟩
    (by decide +kernel)

instance : Weierstrass.Smooth (⟨0, ⟨4, 4⟩⟩ : Weierstrass Fp2) := ⟨by decide +kernel, by decide +kernel⟩

open Weierstrass.Point in
theorem BLS12381G2.specified : BLS12381G2.Specified ⟨-2, -1⟩ (Weierstrass.Point ⟨0, ⟨4, 4⟩⟩) (·.1) :=
  Suite.specified (Quadratic.lawful (by decide +kernel)) Agree.validG2.1.2.one (val_add (F := Fp2) (W := ⟨0, ⟨4, 4⟩⟩))
    (val_nsmul (F := Fp2) (W := ⟨0, ⟨4, 4⟩⟩)) Agree.validG2 (by decide +kernel)

end Standards.Rfc9380Second
