import Theorems.Sp800186.Auxiliary
import Theorems.Curve

/-! D.1, and D.2.1. The theorems on Weierstrass curves hold for both kinds of field. -/
namespace Standards.Sp800186
variable {K : Fq} {p : ℕ} [NeZero p]

/-- The coordinates as numbers. -/
abbrev vals (P : GF p × GF p) : ℕ × ℕ := (P.1.val, P.2.val)

private theorem order_iff {G : Type} [AddGroup G] {n : ℕ} (hn : n.Prime) (P : G) : addOrderOf P = n ↔ P ≠ 0 ∧ n • P = 0 :=
  have := Fact.mk hn
  ⟨fun e => ⟨by rintro rfl; simp [← e] at hn; exact Nat.not_prime_one hn, e ▸ addOrderOf_nsmul_eq_zero P⟩,
    fun h => addOrderOf_eq_prime h.2 h.1⟩

@[local simp] private theorem run_ite (c : Prop) [Decidable c] (a b : Id Bool) :
    (if c then a else b).run = if c then a.run else b.run := apply_ite ..

private theorem integerToFieldElement_val (a : K) : integerToFieldElement K (Fq.val a) = a :=
  integerToFieldElement_fieldElementToInteger a

/-- D.1.1.1, D.1.4.1. -/
theorem partialValidation_iff (E : Curve K) (Q) :
    partialValidation E Q ↔ ∃ P, E.OnCurve (some P) ∧ Q = Point.val (some P) := by
  constructor
  · rcases Q with _ | ⟨x, y⟩ <;> simp only [partialValidation]
    · simp
    · split
      · rename_i a b e
        obtain ⟨rfl, rfl⟩ : x = Fq.val a ∧ y = Fq.val b := by simpa [Fq.ofNat?_eq_some] using e
        exact fun h => ⟨(a, b), by simpa using h, rfl⟩
      · simp
  · rintro ⟨⟨x, y⟩, h, rfl⟩; simp [partialValidation, Point.val, Fq.ofNat?_val, h]

/-- D.1.1.2, D.1.4.2. -/
theorem fullValidation_iff [K.Valid] (D : Domain K) [h : D.Valid] (Q) :
    fullValidation D Q ↔ ∃ P : D.Point, addOrderOf P = D.n ∧ Q = Point.val P.1 := by
  have : fullValidation D Q ↔ partialValidation D.toCurve Q ∧
      D.mul D.n (Q.map fun (x, y) => (integerToFieldElement K x, integerToFieldElement K y)) = none := by
    simp [fullValidation]
  simp only [this, partialValidation_iff, order_iff h.prime, Ne, ← Curve.Point.val_eq_none, Curve.Point.val_nsmul]
  constructor
  · rintro ⟨⟨P, h, rfl⟩, e⟩
    exact ⟨⟨_, h⟩, ⟨by simp, by simpa [Point.val, integerToFieldElement_val] using e⟩, rfl⟩
  · rintro ⟨⟨_ | P, h⟩, ⟨n, e⟩, rfl⟩
    exacts [(n rfl).elim, ⟨⟨P, h, rfl⟩, by simpa [Point.val, integerToFieldElement_val] using e⟩]

/-- D.1.1: on a curve of prime order the two procedures agree. -/
theorem fullValidation_eq_partial [K.Valid] (D : Domain K) [h : D.Valid] (one : D.h = 1) (Q) :
    fullValidation D Q = partialValidation D.toCurve Q := by
  rw [Bool.eq_iff_iff, fullValidation_iff, partialValidation_iff]
  simp only [order_iff h.prime, Ne, ← Curve.Point.val_eq_none (P := (_ : D.Point))]
  constructor
  · rintro ⟨⟨_ | P, h⟩, ⟨n, -⟩, rfl⟩
    exacts [(n rfl).elim, ⟨P, h, rfl⟩]
  · rintro ⟨P, hP, rfl⟩
    refine ⟨⟨_, hP⟩, ⟨by simp, Curve.Point.val_eq_none.2 ?_⟩, rfl⟩
    rw [← one_mul D.n, ← one, ← h.card]; exact card_nsmul_eq_zero'

variable [GF.OddPrime p]

omit [NeZero p] [GF.OddPrime p] in
private theorem ofNat?_val (a : GF p) : GF.ofNat? p a.val = some a := GF.ofNat?_eq_some.2 rfl

/-- D.1.2.1. -/
theorem partialValidationMontgomery_iff (M : Montgomery (GF p)) (Q) :
    partialValidationMontgomery M Q ↔ ∃ P, M.OnCurve (some P) ∧ Q = some (vals P) := by
  have eq (u : GF p) : u * (u ^ 2 + M.A * u + 1) = u ^ 3 + M.A * u ^ 2 + u := by ring
  constructor
  · rcases Q with _ | ⟨x, y⟩ <;> simp only [partialValidationMontgomery, eq]
    · simp
    · split
      · rename_i a b e
        obtain ⟨rfl, rfl⟩ : x = a.val ∧ y = b.val := by simpa [GF.ofNat?_eq_some] using e
        exact fun h => ⟨(a, b), by simpa [Montgomery.OnCurve] using h, rfl⟩
      · simp
  · rintro ⟨⟨x, y⟩, h, rfl⟩; simpa [partialValidationMontgomery, ofNat?_val, eq, Montgomery.OnCurve] using h

/-- D.1.2.2. -/
theorem fullValidationMontgomery_iff (D : MontgomeryDomain p) [D.Smooth] (hn : D.n.Prime) (Q) :
    fullValidationMontgomery D Q ↔ ∃ P : D.Point, addOrderOf P = D.n ∧ Q = P.1.map vals := by
  have : fullValidationMontgomery D Q ↔ partialValidationMontgomery D.toMontgomery Q ∧
      D.mul D.n (Q.map fun (u, v) => (.ofNat p u, .ofNat p v)) = none := by simp [fullValidationMontgomery]
  have zero : (0 : D.Point).1 = none := rfl
  simp only [this, partialValidationMontgomery_iff, order_iff hn, Ne, Subtype.ext_iff, Montgomery.Point.val_nsmul]
  constructor
  · rintro ⟨⟨P, h, rfl⟩, e⟩
    exact ⟨⟨_, h⟩, ⟨nofun, by simpa [GF.ofNat_val, zero] using e⟩, rfl⟩
  · rintro ⟨⟨_ | P, h⟩, ⟨n, e⟩, rfl⟩
    exacts [(n rfl).elim, ⟨⟨P, h, rfl⟩, by simpa [GF.ofNat_val, zero] using e⟩]

omit [GF.OddPrime p] in
/-- D.1.3.1. -/
theorem partialValidationEdwards_iff (E : Edwards (GF p)) (Q) :
    partialValidationEdwards E Q ↔ ∃ P, E.OnCurve P ∧ Q = vals P := by
  constructor
  · obtain ⟨x, y⟩ := Q
    simp only [partialValidationEdwards]
    split
    · rename_i a b e
      obtain ⟨rfl, rfl⟩ : x = a.val ∧ y = b.val := by simpa [GF.ofNat?_eq_some] using e
      exact fun h => ⟨(a, b), by simpa [Edwards.OnCurve] using h, rfl⟩
    · simp
  · rintro ⟨⟨x, y⟩, h, rfl⟩; simpa [partialValidationEdwards, ofNat?_val, Edwards.OnCurve] using h

/-- D.1.3.2. -/
theorem fullValidationEdwards_iff (D : EdwardsDomain p) [D.Complete] (hn : D.n.Prime) (Q) :
    fullValidationEdwards D Q ↔ ∃ P : D.Point, addOrderOf P = D.n ∧ Q = vals P.1 := by
  have : fullValidationEdwards D Q ↔ partialValidationEdwards D.toEdwards Q ∧ Q ≠ (0, 1) ∧
      D.mul D.n (.ofNat p Q.1, .ofNat p Q.2) = (0, 1) := by simp [fullValidationEdwards]
  have zero (P : GF p × GF p) : vals P = (0, 1) ↔ P = (0, 1) := by
    have : vals ((0, 1) : GF p × GF p) = (0, 1) :=
      Prod.ext (Nat.zero_mod p) (Nat.mod_eq_of_lt (lt_trans one_lt_two GF.OddPrime.two_lt))
    rw [← this]; exact ⟨fun e => Prod.ext (GF.ext (congrArg (·.1) e)) (GF.ext (congrArg (·.2) e)), congrArg _⟩
  have val_zero : (0 : D.Point).1 = (0, 1) := rfl
  simp only [this, partialValidationEdwards_iff, order_iff hn, Ne, Subtype.ext_iff, Edwards.Point.val_nsmul]
  constructor
  · rintro ⟨⟨P, h, rfl⟩, n, e⟩
    exact ⟨⟨_, h⟩, ⟨mt (zero P).2 n, by simpa [GF.ofNat_val, val_zero] using e⟩, rfl⟩
  · rintro ⟨⟨P, h⟩, ⟨n, e⟩, rfl⟩
    exact ⟨⟨P, h, rfl⟩, mt (zero P).1 n, by simpa [GF.ofNat_val, val_zero] using e⟩

/-- D.2.1: decompression gives the point of the curve with the given compression, if there is one. -/
theorem decompressPrime_eq_some_iff (W : Weierstrass (GF p)) (C) (P) :
    decompressPrime W C = some P ↔ W.OnCurve P ∧ compressPrime P = C := by
  rcases C with _ | ⟨x, t⟩
  · rcases P with _ | P <;> simp [decompressPrime, compressPrime, Weierstrass.OnCurve]
  have step (y : GF p) : (do
      let mut y := y
      if y = 0 ∧ t = 1 then none
      if t ≠ y.val mod 2 then y := -y
      return some (x, y) : Option (Option _)) = (selectRoot y t).map fun y => some (x, y) := by
    simp only [selectRoot, eq_comm (a := t)]; split_ifs <;> simp_all
  simp only [decompressPrime, step]
  rcases P with _ | ⟨x', y'⟩
  · simp [compressPrime, Option.bind_eq_some_iff]
  simp only [compressPrime, Weierstrass.OnCurve, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    selectRoot_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨y, e, _, ⟨h, rfl⟩, rfl, rfl⟩
    exact ⟨by rw [← sqrt_sound e]; rcases h with rfl | rfl <;> ring, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl⟩
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (mt sqrt_eq_none_iff.1 (not_not.2 ⟨y', h.symm.trans (sq y')⟩))
    exact ⟨y, e, y', ⟨sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (sqrt_sound e).symm), rfl⟩, rfl, rfl⟩

/-- D.2: compression followed by decompression is the identity. -/
theorem decompressPrime_compressPrime (W : Weierstrass (GF p)) {P} (h : W.OnCurve P) :
    decompressPrime W (compressPrime P) = some P := (decompressPrime_eq_some_iff ..).2 ⟨h, rfl⟩

end Standards.Sp800186
