import Theorems.Curve.Chord

/-! The points of a smooth Weierstrass curve as a group. -/
namespace Standards.Weierstrass
open WeierstrassCurve
variable {F : Type} [Field F] [DecidableEq F] (W : Weierstrass F)

/-- The points of the curve. -/
abbrev Point := {P // W.OnCurve P}

variable {W} [h : W.Smooth]

/-- The points are Mathlib's. -/
noncomputable def Point.ofAffine : W.toAffine.Point ≃ W.Point :=
  .ofBijective (fun Q => ⟨coords 1 Q, (W.onCurve_iff _).2 ⟨Q, rfl⟩⟩)
    ⟨fun _ _ e => coords_injective one_ne_zero (congrArg Subtype.val e),
     fun P => let ⟨Q, e⟩ := (W.onCurve_iff _).1 P.2; ⟨Q, Subtype.ext e⟩⟩

instance : Zero W.Point := ⟨⟨none, trivial⟩⟩
instance : Add W.Point := ⟨fun P Q => ⟨W.add P.1 Q.1, by
  obtain ⟨P, rfl⟩ := Point.ofAffine.surjective P
  obtain ⟨Q, rfl⟩ := Point.ofAffine.surjective Q
  exact (W.onCurve_iff _).2 ⟨_, (W.add_coords P Q).symm⟩⟩⟩
instance : Neg W.Point := ⟨fun P => ⟨neg P.1, by
  obtain ⟨P, rfl⟩ := Point.ofAffine.surjective P
  exact (W.onCurve_iff _).2 ⟨_, (W.neg_coords P).symm⟩⟩⟩

theorem Point.ofAffine_add (P Q : W.toAffine.Point) : ofAffine (P + Q) = ofAffine P + ofAffine Q :=
  Subtype.ext (W.add_coords P Q).symm

noncomputable instance : AddCommGroup W.Point :=
  groupOfInjective Point.ofAffine.symm Point.ofAffine.symm.injective (Point.ofAffine.symm_apply_eq.2 rfl)
    (fun P Q => by rw [Equiv.symm_apply_eq, Point.ofAffine_add]; simp)
    (fun P => by
      obtain ⟨P, rfl⟩ := Point.ofAffine.surjective P
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply]; exact Subtype.ext (W.neg_coords P))

/-- The group of points is Mathlib's. -/
noncomputable def Point.equivAffine : W.toAffine.Point ≃+ W.Point := ⟨ofAffine, ofAffine_add⟩

omit [DecidableEq F] h in
theorem Point.val_zero : (0 : W.Point).1 = none := rfl
theorem Point.val_add (P Q : W.Point) : (P + Q).1 = W.add P.1 Q.1 := rfl
omit [DecidableEq F] in
theorem Point.val_neg (P : W.Point) : (-P).1 = neg P.1 := rfl
theorem Point.val_nsmul (k : ℕ) (P : W.Point) : (k • P).1 = W.mul k P.1 :=
  (iterate_nsmul (fun a (P : W.Point) => a = P.1) rfl rfl (by rintro _ _ P Q rfl rfl; rfl) k).symm

instance [Finite F] : Finite W.Point := inferInstanceAs (Finite {_P // _})

end Standards.Weierstrass
