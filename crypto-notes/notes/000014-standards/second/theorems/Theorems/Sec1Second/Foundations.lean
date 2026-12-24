import Standards.Sec1
import Standards.Sec1Second
import Theorems.Domain
import Theorems.Sp800186Second

/-! Section 2 of the second text of SEC 1 agrees with the first text. -/
namespace Standards.Sec1Second.Agree
open Sp800186Second (PolyBasis)
open Sp800186Second.Agree (mul_eq pow_eq div_eq)
variable {K : Fq}

/-! ## Fields and curves -/

/-- The field with the same parameters. -/
def field : Fq → Field
  | Fq.prime p => .prime p inferInstance
  | Fq.binary m r odd => .binary m ⟨by omega⟩ r odd

theorem field_surjective : Function.Surjective field
  | .prime p _ => ⟨.prime p, rfl⟩
  | .binary m _ r odd => ⟨.binary m r odd, rfl⟩

/-- The identity, between the two names of the type of elements. -/
def el : {K : Fq} → K → (field K).Element
  | Fq.prime _, a => a
  | Fq.binary .., a => a

theorem el_bijective : Function.Bijective (el (K := K)) := by cases K <;> exact Function.bijective_id

abbrev affine (P : K × K) : (field K).Affine := (el P.1, el P.2)
abbrev point (P : Point K) : (field K).Point := P.map affine
abbrev curve (E : Standards.Curve K) : Curve (field K) := ⟨el E.a, el E.b⟩

/-- A binary field is a field with more than two elements. Nothing is asked of a prime field. -/
class Proper (K : Fq) : Prop where
  out : match K with
    | Fq.prime _ => True
    | Fq.binary _ r _ => Sp800186Second.Agree.IsField r

instance {p} [NeZero p] : Proper (.prime p) := ⟨trivial⟩
instance {m r odd} [h : Sp800186Second.Agree.IsField r] : Proper (.binary m r odd) := ⟨h⟩

theorem Proper.binary {m r odd} (h : Proper (.binary m r odd)) : Sp800186Second.Agree.IsField r := h.out

/-- Over a binary field, `b ≠ 0` and the point is on the curve. Nothing is asked over a prime field. -/
def On : {K : Fq} → Standards.Curve K → Point K → Prop
  | Fq.prime _, _, _ => True
  | Fq.binary .., E, P => E.b ≠ 0 ∧ E.OnCurve P

theorem On.of_smooth {E : Standards.Curve K} [h : E.Smooth] {P} (hP : E.OnCurve P) : On E P := by
  cases K
  exacts [trivial, ⟨h.out, hP⟩]

theorem ceilLog2 : ceilLog2 = Sec1.clog2 := rfl
theorem q (K : Fq) : (field K).q = K.q := by cases K <;> rfl
theorem mlen (K : Fq) : (field K).mlen = Sec1.mlen K := by cases K <;> rfl

set_option exponentiation.threshold 600 in
theorem reductionPolynomials (m f : ℕ) : f ∈ Field.reductionPolynomials m ↔ (m, f) ∈ Sec1.table1 := by
  have : Sec1.table1 = Field.binarySizes.flatMap fun m => (Field.reductionPolynomials m).map (m, ·) := by decide +kernel
  rw [this]; unfold Field.reductionPolynomials
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  refine ⟨fun h => ⟨m, ?_, f, h, rfl, rfl⟩, fun ⟨_, _, _, h, rfl, rfl⟩ => h⟩
  split at h <;> first | decide | cases h

theorem equation (E : Standards.Curve K) (P) : (curve E).equation (affine P) = decide (E.OnCurve (some P)) := by
  cases K
  · rfl
  · exact decide_eq_decide.2 (Sp800186Second.Agree.BinaryCurve.OnCurve E.binaryWeierstrass (some P))

theorem neg (P : Point K) : Curve.neg (point P) = point (Standards.Curve.neg P) := by cases K <;> cases P <;> rfl

private theorem point_id (P : Point K) : HEq (point P) P := by cases K <;> cases P <;> rfl

theorem binaryAdd {m} {r : BitVec m} [Sp800186Second.Agree.IsField r] (B : BinaryWeierstrass (GF2 m r)) {P Q}
    (hP : B.OnCurve P) (hQ : B.OnCurve Q) : binaryAdd (r := r) B.a P Q = B.add P Q := by
  rcases P with _ | ⟨x₁, y₁⟩ <;> rcases Q with _ | ⟨x₂, y₂⟩ <;> try rfl
  have (a x₁ y₁ x₂ y₂ : PolyBasis r) : Sec1Second.binaryAdd a (some (x₁, y₁)) (some (x₂, y₂)) =
      let (a, x₁, y₁, x₂, y₂) : GF2 m r × GF2 m r × GF2 m r × GF2 m r × GF2 m r := (a, x₁, y₁, x₂, y₂)
      if x₂ = x₁ ∧ y₂ = x₁ + y₁ then none else if x₁ ≠ x₂ then
        let l := (y₁ + y₂) / (x₁ + x₂); let x₃ := l ^ 2 + l + x₁ + x₂ + a; some (x₃, l * (x₁ + x₃) + x₃ + y₁)
      else let l := x₁ + y₁ / x₁; let x₃ := l ^ 2 + l + a; some (x₃, (x₁ ^ 2 + (l + 1) * x₃ : GF2 m r)) := by
    simp only [Sec1Second.binaryAdd, mul_eq, pow_eq]; simp only [div_eq]; rfl
  refine (this ..).trans ?_
  simp only [BinaryWeierstrass.OnCurve] at hP hQ
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₂ = x₁ + y₁
    · simp [BinaryWeierstrass.add, hy]; rfl
    · have : (y₁ + y₂) * (y₂ + (x₁ + y₁)) = 0 := by grind
      obtain rfl : y₁ = y₂ := by grind
      rw [BinaryWeierstrass.add_self (by grind)]; simp only [hy, and_false, ne_eq, not_true, ↓reduceIte]; rfl
  · rw [BinaryWeierstrass.add_of_ne hx]; simp only [Ne.symm hx, false_and, ne_eq, hx, not_false_eq_true, ↓reduceIte]; rfl

variable [h : Proper K] {E : Standards.Curve K} {P Q : Point K}

omit h in
theorem On.none (hP : On E P) : On E none := by
  cases K
  exacts [trivial, ⟨hP.1, trivial⟩]

theorem On.add (hP : On E P) (hQ : On E Q) : On E (E.add P Q) := by
  cases K
  · trivial
  · have := h.binary; exact ⟨hP.1, Sp800186Second.Agree.onCurve_add hP.1 hP.2 hQ.2⟩

theorem On.neg (hP : On E P) : On E (Standards.Curve.neg P) := by
  cases K
  · trivial
  · have := h.binary; have : E.binaryWeierstrass.Smooth := ⟨hP.1⟩
    exact ⟨hP.1, (-(⟨P, hP.2⟩ : E.binaryWeierstrass.Point)).2⟩

theorem add (hP : On E P) (hQ : On E Q) : (curve E).add (point P) (point Q) = point (E.add P Q) := by
  refine eq_of_heq (.trans ?_ (point_id _).symm)
  cases K
  · cases P <;> cases Q <;> rfl
  · have := h.binary
    refine .trans ?_ (heq_of_eq (binaryAdd E.binaryWeierstrass hP.2 hQ.2))
    cases P <;> cases Q <;> rfl

private theorem mul_on (hP : On E P) (k : ℕ) : (curve E).mul k (point P) = point (E.mul k P) ∧ On E (E.mul k P) := by
  induction k using Nat.strong_induction_on with | _ k ih
  rw [Curve.mul, Standards.Curve.mul, iterate.eq_1 (curve E).add, iterate.eq_1 E.add]
  split
  · exact ⟨rfl, hP.none⟩
  obtain ⟨e, s⟩ := ih (k / 2) (by omega)
  simp only [Curve.mul, Standards.Curve.mul] at e s
  simp only [e, add s s]
  split
  exacts [⟨rfl, s.add s⟩, ⟨add (s.add s) hP, (s.add s).add hP⟩]

theorem mul (hP : On E P) (k : ℕ) : (curve E).mul k (point P) = point (E.mul k P) := (mul_on hP k).1
theorem On.mul (hP : On E P) (k : ℕ) : On E (E.mul k P) := (mul_on hP k).2

/-! ## Conversions -/

omit h

theorem whole_octet : @whole = @Sec1.whole ∧ octet = Sec1.octet := ⟨rfl, rfl⟩

theorem bitsToOctets {n} (B : Vector Bool n) : bitsToOctets B = Sec1.bitsToOctets B := by
  have : n ≤ 8 * ceilDiv n 8 ∧ 8 * ceilDiv n 8 < n + 8 := by unfold ceilDiv; omega
  refine congrArg Vector.ofFn (funext fun i => congrArg octet (funext fun j => ?_))
  have := i.isLt; have := j.isLt
  split <;> split <;> (try split) <;> first | rfl | omega | (congr 1; omega)

theorem octetsToBits {n} (M : Vector Byte n) : octetsToBits M = Sec1.octetsToBits M := by
  refine congrArg Vector.ofFn (funext fun i => ?_)
  simp

theorem integerToOctets (x n hx) : integerToOctets x n hx = Sec1.integerToOctets x n hx := by
  ext1 i hi
  apply BitVec.eq_of_toNat_eq
  simp [Sec1Second.integerToOctets, Sec1.integerToOctets, bytesBE, bytesLE, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_cast

theorem octetsToInteger : octetsToInteger = Sec1.octetsToInteger := rfl

theorem elementToOctets (a : K) : (elementToOctets _ (el a)).toList = (Sec1.elementToOctets a).toList := by
  cases K
  · exact congrArg _ (integerToOctets ..)
  · refine congrArg _ (congrArg Vector.ofFn (funext fun i => congrArg octet (funext fun j => ?_)))
    dsimp only; split
    · rfl
    · exact (BitVec.getLsbD_of_ge a _ (Nat.le_of_not_lt ‹_›)).symm

theorem octetsToElement {M : Vector Byte (field K).mlen} {M' : Vector Byte (Sec1.mlen K)} (e : M.toList = M'.toList) :
    octetsToElement _ M = (Sec1.octetsToElement K M').map el := by
  cases K <;> obtain rfl := Vector.toList_inj.1 e
  · exact Option.map_id_apply.symm
  · refine .trans ?_ Option.map_id_apply.symm
    rename_i m r odd
    have : 8 * Sec1.mlen (.binary m r odd) - m < 8 := by simp only [Sec1.mlen, Fq.q, Sec1.clog2_two_pow, ceilDiv]; omega
    refine if_congr ?_ (congrArg (fun a : Vector Bool m => some (BitVec.ofNat m (natOfBitsLsb a))) (congrArg Vector.ofFn
      (funext fun i => by congr 1; omega))) rfl
    change (List.take (8 * Sec1.mlen (.binary m r odd) - m) _).all _ = true ↔ _
    simp only [List.all_eq_true, List.forall_mem_iff_forall_getElem, List.getElem_take, List.length_take,
      Vector.length_toList, Vector.getElem_toList, lt_min_iff]
    exact ⟨fun h j hj => of_decide_eq_true (h j ⟨hj, j.isLt⟩), fun h j hj => decide_eq_true (h ⟨j, hj.2⟩ hj.1)⟩

theorem elementToInteger (a : K) : elementToInteger _ (el a) = Sec1.elementToInteger a := by cases K <;> rfl

theorem integerToElement (x : ℕ) :
    integerToElement (field K) x = (K.ofNat? x).map el ∧ integerToElement (field K) (.negSucc x) = none := by
  cases K <;> exact ⟨Option.map_id_apply.symm, rfl⟩

variable [h : Proper K]

theorem compressedBit (P : K × K) : compressedBit _ (affine P) = decide (Sec1.compressedY P = 1) := by
  obtain ⟨x, y⟩ := P
  cases K with
  | prime => exact decide_eq_decide.2 (by rw [Sec1.compressedY, Fin.ext_iff, val_mod]; change y.val % 2 = 1 ↔ _; omega)
  | binary m r odd =>
    have := h.binary
    have : NeZero m := ⟨by omega⟩
    have (x y : PolyBasis r) : Sec1Second.compressedBit (field (.binary m r odd)) (x, y) =
        decide (Sec1.compressedY (K := .binary m r odd) (x, y) = 1) := by
      by_cases e : x = 0
      · subst e; rfl
      simp only [field, Sec1Second.compressedBit, e, ↓reduceIte]
      rw [Sp800186Second.Agree.PolyBasis.constant, mul_eq, Sp800186Second.Agree.PolyBasis.inverse_eq_inv]
      exact congrArg (fun t : Fin 2 => decide (t = 1)) (@if_no _ _ (_) e ..).symm
    exact this x y

theorem pointToOctets (c : Bool) (P : Point K) : pointToOctets _ c (point P) = Sec1.pointToOctets c P := by
  rcases P with _ | ⟨x, y⟩
  · rfl
  have (t : Fin 2) : (decide (t = 1) = false) = (t = 0) := by revert t; decide
  simp [Sec1Second.pointToOctets, Sec1.pointToOctets, elementToOctets, compressedBit (x, y), this, -decide_eq_false_iff_not]

theorem recoverY (E : Standards.Curve K) (x : K) (t : Fin 2) :
    recoverY (curve E) (el x) (t = 1) = (Sec1.recoverY E x t).map el := by
  cases K <;> refine .trans ?_ Option.map_id_apply.symm
  · have (β : ℕ) : (β % 2 = (decide (t = 1)).toNat) = (β mod 2 = t) := by
      rw [eq_iff_iff, @Fin.ext_iff _ _ t, val_mod]; fin_cases t <;> simp <;> omega
    simp only [field, Sec1Second.recoverY, Sec1.recoverY, Sp800186Second.Agree.tonelliShanks, this]; rfl
  · have := h.binary
    have (u : Fin 2) : (decide (u = 1) = decide (t = 1)) = (u = t) := by revert t u; decide
    rename_i m r odd _
    have (a b x : PolyBasis r) : Sec1Second.recoverY (K := field (.binary m r odd)) ⟨a, b⟩ x (t = 1) =
        Sec1.recoverY (K := .binary m r odd) ⟨a, b⟩ x t := by
      simp only [field, Sec1Second.recoverY, Sec1.recoverY, Sp800186Second.Agree.PolyBasis.constant, mul_eq,
        Sp800186Second.Agree.solveQuadratic, this]
      simp only [pow_eq]; simp only [Sp800186Second.Agree.PolyBasis.inverse_eq_inv]; rfl
    exact this E.a E.b x

theorem On.recoverY (hP : On E P) {x y : K} {t} (e : Sec1.recoverY E x t = some y) : On E (some (x, y)) := by
  cases K
  · trivial
  have := h.binary
  refine ⟨hP.1, ?_⟩
  simp only [Sec1.recoverY] at e
  change y ^ 2 + x * y = x ^ 3 + E.a * x ^ 2 + E.b
  split at e
  · cases e; have := GF2.sq_pow E.b; grind
  · obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 e
    have := Sp800186.solveQuadratic_sound hz
    cases e; split <;> grind

theorem octetsToPoint (E : Standards.Curve K) (M : Bytes) :
    octetsToPoint (curve E) M = (Sec1.octetsToPoint E M).map point := by
  have r0 x := recoverY E x 0
  have r1 x := recoverY E x 1
  simp only [Sec1Second.octetsToPoint, Sec1.octetsToPoint]
  split
  · rfl
  by_cases h₁ : M.length = Sec1.mlen K + 1
  · rw [dif_yes h₁, dif_yes (mlen K ▸ h₁), octetsToElement (M' := Sec1.rightmost _ M) (by simp [Sec1.rightmost, h₁, mlen])]
    cases Sec1.octetsToElement K _
    · rfl
    simp only [Fin.isValue, zero_ne_one, decide_false, decide_true] at r0 r1
    split; swap; split
    all_goals simp [r0, r1, Option.map_bind, Option.bind_map]
  rw [dif_no h₁, dif_no (mlen K ▸ h₁)]
  by_cases h₂ : M.length = 2 * Sec1.mlen K + 1
  · rw [dif_yes h₂, dif_yes (mlen K ▸ h₂), octetsToElement (M' := Sec1.leftmost _ M.tail) (by simp [mlen]),
      octetsToElement (M' := Sec1.rightmost _ M) (by simp [Sec1.rightmost, h₂, mlen]; congr 2; omega)]
    have e x y := equation E (x, y)
    cases Sec1.octetsToElement K _ <;> cases Sec1.octetsToElement K _ <;> by_cases M[0] = 4#8 <;> simp [*, guard]
    split <;> rfl
  · rw [dif_no h₂, dif_no (mlen K ▸ h₂)]; rfl

theorem On.octetsToPoint (hP : On E P) {M R} (e : Sec1.octetsToPoint E M = some R) : On E R := by
  simp only [Sec1.octetsToPoint] at e
  split at e
  · cases e; exact hP.none
  split at e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at e
    obtain ⟨x, -, e⟩ := e
    repeat' split at e
    all_goals simp only [Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, false_and, exists_false] at e
    all_goals obtain ⟨_, -, _, e, rfl⟩ := e; exact hP.recoverY e
  split at e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, x, -, y, -, _, e, rfl⟩ := e
    cases K
    exacts [trivial, ⟨hP.1, by simpa [guard] using e⟩]
  · cases e

end Standards.Sec1Second.Agree
