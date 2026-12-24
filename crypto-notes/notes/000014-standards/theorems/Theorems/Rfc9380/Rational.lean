import Theorems.Rfc9380.Field
import Theorems.Curve.Models

/-! D and G.1: the rational maps, and projective coordinates. -/
namespace Standards.Rfc9380
variable {F : Type} [Field F] {E : Edwards F} {M : Montgomery F} {s t v w : F}

/-! ## D.1 -/

/-- D.1: the relations between the coefficients are inverse to each other. -/
theorem montgomeryOf_edwardsOf (two : (2 : F) ≠ 0) (hK : M.B ≠ 0) : montgomeryOf (edwardsOf M) = M := by
  have e : (M.A + 2) / M.B - (M.A - 2) / M.B = 2 * 2 / M.B := by ring
  simp only [montgomeryOf, edwardsOf, e]; congr 1 <;> field_simp <;> ring

theorem edwardsOf_montgomeryOf (two : (2 : F) ≠ 0) (h : E.a ≠ E.d) : edwardsOf (montgomeryOf E) = E := by
  have := sub_ne_zero.2 h
  simp only [montgomeryOf, edwardsOf, show (4 : F) = 2 * 2 by norm_num]; congr 1 <;> field_simp <;> ring

/-- D.1: they take the curves of 6.8 to those of 6.7, and back. -/
theorem smooth_montgomeryOf (two : (2 : F) ≠ 0) (ha : E.a ≠ 0) (hd : E.d ≠ 0) (h : E.a ≠ E.d) :
    (montgomeryOf E).Smooth := by
  have := sub_ne_zero.2 h
  have four : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
  refine ⟨two, div_ne_zero four this, sub_ne_zero.1 ?_⟩
  rw [show (montgomeryOf E).A ^ 2 - 4 = 4 * 4 * E.a * E.d / (E.a - E.d) ^ 2 by simp only [montgomeryOf]; field_simp; ring]
  simp [*]

theorem edwardsOf_ne [h : M.Smooth] : (edwardsOf M).a ≠ 0 ∧ (edwardsOf M).d ≠ 0 ∧ (edwardsOf M).a ≠ (edwardsOf M).d := by
  have := mul_ne_zero h.two h.two; have := h.A; have := h.B
  simp only [edwardsOf]; grind

variable [DecidableEq F]

/-- D.1. -/
theorem monty_to_edw_generic_eq {p m : ℕ} [NeZero p] [GF.OddPrime p] [Basis F p m] [Basis.Lawful F] (s t : F) :
    monty_to_edw_generic s t = montgomeryToEdwards (s, t) := by
  simp only [monty_to_edw_generic, montgomeryToEdwards, inv0_eq, CMOV, ← add_eq_zero_iff_eq_neg]
  grind

/-- D.1: both maps land on the curve. -/
theorem montgomeryToEdwards_onCurve (h : E.a ≠ E.d) {P} (c : (montgomeryOf E).OnCurve (some P)) :
    E.OnCurve (montgomeryToEdwards P) := by
  have := sub_ne_zero.2 h
  obtain ⟨s, t⟩ := P
  simp only [montgomeryToEdwards, montgomeryOf, Montgomery.OnCurve, ← add_eq_zero_iff_eq_neg] at *
  split <;> rename_i n <;> simp only [Edwards.OnCurve]
  · ring
  · obtain ⟨_, _⟩ := not_or.1 n; field_simp at c ⊢; linear_combination -s * c

theorem edwardsToMontgomery_onCurve (hK : M.B ≠ 0) {P} (c : (edwardsOf M).OnCurve P) :
    M.OnCurve (edwardsToMontgomery P) := by
  obtain ⟨v, w⟩ := P
  simp only [edwardsToMontgomery, edwardsOf, Edwards.OnCurve] at *
  split <;> rename_i n <;> simp only [Montgomery.OnCurve]
  obtain ⟨_, n⟩ := not_or.1 n; have := sub_ne_zero.2 (Ne.symm n)
  field_simp at c ⊢; linear_combination -(1 + w) * c

/-- D.1: the maps are inverse to each other outside the exceptional cases. -/
theorem edwardsToMontgomery_montgomeryToEdwards [h : M.Smooth] (c : M.OnCurve (some (s, t))) (ht : t ≠ 0) (hs : s ≠ -1) :
    edwardsToMontgomery (montgomeryToEdwards (s, t)) = some (s, t) := by
  have := h.two; have := h.B
  have : s ≠ 0 := by rintro rfl; simp [Montgomery.OnCurve, *] at c
  have : s + 1 ≠ 0 := by grind
  have e : 1 - (s - 1) / (s + 1) = 2 / (s + 1) := by field_simp; ring
  have : (s - 1) / (s + 1) ≠ 1 := by grind
  simp only [montgomeryToEdwards, edwardsToMontgomery, div_eq_zero_iff, or_self, ite_false, *]
  congr 2 <;> field_simp <;> ring

theorem montgomeryToEdwards_edwardsToMontgomery (two : (2 : F) ≠ 0) (h : E.a ≠ E.d) (c : E.OnCurve (v, w)) (hv : v ≠ 0) :
    (edwardsToMontgomery (v, w)).map montgomeryToEdwards = some (v, w) := by
  rw [Edwards.OnCurve] at c
  have : w ≠ 1 := by grind
  have : 1 - w ≠ 0 := by grind
  have : 1 + w ≠ 0 := by grind
  have e : (1 + w) / (1 - w) + 1 = 2 / (1 - w) := by field_simp; ring
  have : (1 + w) / (1 - w) ≠ -1 := by grind
  simp only [montgomeryToEdwards, edwardsToMontgomery, Option.map_some, div_eq_zero_iff, mul_eq_zero, or_self, ite_false, *]
  congr 2 <;> field_simp; ring

/-- D.1: for a complete curve the exceptional case is the point of order two. -/
theorem exceptional_iff [h : E.Complete] [M.Smooth] {c : F} (m : E.Matches M c) (e : M.OnCurve (some (s, t))) :
    t = 0 ∨ s = -1 ↔ 2 • (⟨_, e⟩ : M.Point) = 0 := by
  have : s ≠ -1 := by
    rintro rfl
    have := (m.right_inv e).2; have := h.two
    simp [Edwards.ofMontgomery, Edwards.toMontgomery] at *; grind
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Subtype.ext_iff]
  change _ ↔ some (s, t) = some (s, -t)
  have := h.two
  grind

/-- D.1: on a complete curve the maps are those of an isomorphism of groups, but that they take the point of order
two to the identity. -/
theorem rational_maps_eq [E.Complete] : ∃ (_ : (montgomeryOf E).Smooth) (φ : E.Point ≃+ (montgomeryOf E).Point),
    (∀ P, edwardsToMontgomery P.1 = if 2 • P = 0 then none else (φ P).1) ∧
    ∀ Q st, Q.1 = some st → montgomeryToEdwards st = if 2 • Q = 0 then (0, 1) else (φ.symm Q).1 := by
  have m : E.Matches (montgomeryOf E) 1 := Edwards.matches_montgomery
  refine ⟨m.smooth, m.addEquiv, fun ⟨(v, w), c⟩ => ?_, ?_⟩
  · have := Edwards.x_eq_zero c
    simp only [Edwards.Point.two_nsmul_eq_zero, edwardsToMontgomery]
    change _ = if v = 0 then none else Edwards.toMontgomery 1 (v, w)
    simp only [Edwards.toMontgomery]
    grind
  · rintro ⟨_, c⟩ ⟨s, t⟩ rfl
    have := m.smooth
    simp only [← exceptional_iff m c, montgomeryToEdwards]
    exact ite_congr rfl (fun _ => rfl) fun _ => Prod.ext (congrArg (· / t) (one_mul s).symm) rfl

/-! ## D.2 -/

/-- D.2: the two maps are inverse isomorphisms of groups. -/
theorem montgomery_weierstrass [M.Smooth] (three : (3 : F) ≠ 0) :
    ∃ (_ : (weierstrassOf M).Smooth) (φ : M.Point ≃+ (weierstrassOf M).Point),
      (∀ P, (φ P).1 = P.1.map (montgomeryToWeierstrass M)) ∧ ∀ Q, (φ.symm Q).1 = Q.1.map (weierstrassToMontgomery M) := by
  refine ⟨M.smooth_weierstrass three, M.equivWeierstrass three, fun P => ?_, fun Q => ?_⟩ <;>
    refine congrArg (Option.map · _) (funext fun _ => ?_) <;>
    simp only [montgomeryToWeierstrass, weierstrassToMontgomery] <;> grind

/-- D: a point of the Weierstrass curve is taken to the Montgomery curve, and on to the twisted Edwards curve. -/
theorem weierstrassToMontgomery_onCurve (three : (3 : F) ≠ 0) [M.Smooth] {P} (c : (weierstrassOf M).OnCurve (some P)) :
    M.OnCurve (some (weierstrassToMontgomery M P)) := by
  obtain ⟨_, φ, -, e⟩ := montgomery_weierstrass (M := M) three
  have := (φ.symm ⟨_, c⟩).2
  rwa [e] at this

theorem weierstrassToEdwards_onCurve (two : (2 : F) ≠ 0) (three : (3 : F) ≠ 0) (ha : E.a ≠ 0) (hd : E.d ≠ 0) (h : E.a ≠ E.d)
    {P} (c : (weierstrassOf (montgomeryOf E)).OnCurve (some P)) :
    E.OnCurve (montgomeryToEdwards (weierstrassToMontgomery (montgomeryOf E) P)) :=
  have := smooth_montgomeryOf two ha hd h
  montgomeryToEdwards_onCurve h (weierstrassToMontgomery_onCurve three c)

/-- D: the definitions agree with those of SP 800-186, Appendix B, outside the exceptional cases. -/
theorem maps_eq_sp800186 {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Edwards (GF p)) (M : Montgomery (GF p)) (x y : GF p) :
    montgomeryOf E = Sp800186.montgomeryOf E ∧ edwardsOf M = Sp800186.edwardsOf M ∧
    weierstrassOf M = Sp800186.weierstrassOf M ∧
    (y ≠ 0 → x ≠ -1 → montgomeryToEdwards (x, y) = Sp800186.montgomeryToEdwards (some (x, y))) ∧
    (x ≠ 0 → y ≠ 1 → edwardsToMontgomery (x, y) = Sp800186.edwardsToMontgomery (x, y)) ∧
    ((3 : GF p) ≠ 0 → some (montgomeryToWeierstrass M (x, y)) = Sp800186.montgomeryToWeierstrass M (some (x, y))) := by
  refine ⟨rfl, rfl, rfl, fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩
  · simp [montgomeryToEdwards, Sp800186.montgomeryToEdwards, Sp800186.toEdwardsBy, *]
  · simp [edwardsToMontgomery, Sp800186.edwardsToMontgomery, Sp800186.toMontgomeryBy, mul_comm, *]
  · simp only [montgomeryToWeierstrass, Sp800186.montgomeryToWeierstrass]; grind

/-! ## G.1 -/

omit [DecidableEq F]

/-- G.1: the denominators are not zero, and the point is `P`. -/
def Ratios.Represents (R : Ratios F) (P : F × F) : Prop := R.2.1 ≠ 0 ∧ R.2.2.2 ≠ 0 ∧ R.toAffine = P

/-- G.1. -/
theorem toAffine_ofAffine (P : F × F) : Homogeneous.toAffine (ofAffine P) = P ∧ Jacobian.toAffine (ofAffine P) = P := by
  simp [Homogeneous.toAffine, Jacobian.toAffine, ofAffine]

theorem Ratios.Represents.toHomogeneous {R : Ratios F} {P} (h : R.Represents P) :
    R.toHomogeneous.2.2 ≠ 0 ∧ Homogeneous.toAffine R.toHomogeneous = P := by
  obtain ⟨_, _, rfl⟩ := h
  simp only [Ratios.toHomogeneous, Homogeneous.toAffine, toAffine]; grind

theorem Ratios.Represents.toJacobian {R : Ratios F} {P} (h : R.Represents P) :
    R.toJacobian.2.2 ≠ 0 ∧ Jacobian.toAffine R.toJacobian = P := by
  obtain ⟨_, _, rfl⟩ := h
  simp only [Ratios.toJacobian, Jacobian.toAffine, toAffine]; grind

end Standards.Rfc9380
