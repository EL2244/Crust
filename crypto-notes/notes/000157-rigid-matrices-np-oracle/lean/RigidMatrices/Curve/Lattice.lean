import RigidMatrices.Curve.Degree

/-!
# Rings of functions as lattices

The functions with no poles outside the `n` rational points lie among the Laurent series as the integers lie among the
real numbers: none is small, and every series is near one. These are the paper's facts (Uniqueness) and
(Interpolation). The constant `c` in the second is about the genus divided by `n`.
-/

noncomputable section

-- Mathlib's own setting. Instances on a subalgebra of the Laurent series need it.
set_option maxSynthPendingDepth 3

namespace RigidMatrices.Curve

open Laurent
open scoped LaurentSeries

variable {𝔸 K : Type} [CommRing 𝔸] [Field K] [Algebra K 𝔸] {R : Subalgebra K 𝔸⸨X⸩} {a c : ℕ} {d : ℤ}

/-- A factor with leading coefficient 1 raises the degree by exactly its own. -/
theorem Laurent.DegreeLE.of_mul {u f : 𝔸⸨X⸩} (monic : Leading a 1 u) :
    DegreeLE (a + d) (u * f) → DegreeLE d f := by
  induction f using induction_on_degree d with
  | small f degree => exact fun _ => degree
  | step k above f degree ih =>
    refine fun product => ih f (degree.pred ?_) product
    simpa [product (a + k) (by omega)] using (monic.mul degree.leading).2.symm

/-- `R` is a discrete ring of Laurent series, in which leading terms of degree `c` can be prescribed. -/
structure IsLattice (R : Subalgebra K 𝔸⸨X⸩) (c : ℕ) : Prop where
  v_mem : v ∈ R
  discrete : ∀ f ∈ R, DegreeLE (-1) f → f = 0
  interpolate : ∀ α, ∃ f ∈ R, Leading c α f

/-- The Riemann–Roch space of the functions with poles of order at most `d`. -/
abbrev RiemannRoch (R : Subalgebra K 𝔸⸨X⸩) (d : ℤ) : Type := {f : R // DegreeLE d f.val}

namespace IsLattice

/-- Leading terms of any degree from `c` on can be prescribed. -/
theorem exists_leading (hR : IsLattice R c) (le : c ≤ d) (α : 𝔸) : ∃ f ∈ R, Leading d α f := by
  obtain ⟨k, rfl⟩ := Int.le.dest le
  obtain ⟨f, mem, leading⟩ := hR.interpolate α
  exact ⟨f * v ^ k, mul_mem mem (pow_mem hR.v_mem k), by simpa using leading.mul (leading_v_pow k)⟩

/-- Division with remainder. -/
theorem division (hR : IsLattice R c) {u : 𝔸⸨X⸩} (monic : Leading a 1 u) (h : 𝔸⸨X⸩) :
    ∃ f ∈ R, DegreeLE (a + (c - 1)) (h - u * f) := by
  induction h using induction_on_degree (a + (c - 1)) with
  | small h degree => exact ⟨0, zero_mem _, by simpa using degree⟩
  | step k above h degree ih =>
    obtain ⟨f, mem, leading⟩ := hR.exists_leading (d := k - a) (by omega) (coeff k h)
    obtain ⟨f', mem', small⟩ := ih (h - u * f) (degree.leading.cancel (by simpa using monic.mul leading))
    exact ⟨f + f', add_mem mem mem', by rwa [mul_add, ← sub_sub]⟩

variable [Finite 𝔸]

/-- Riemann–Roch spaces are finite, since a function is determined by its coefficients of `v ^ k` for `k ≥ 0`. -/
theorem finite (hR : IsLattice R c) (d : ℤ) : Finite (RiemannRoch R d) := by
  refine .of_injective (fun f (k : Fin (d.toNat + 1)) => coeff k.val f.1.1) fun f g same => Subtype.ext (Subtype.ext ?_)
  refine sub_eq_zero.1 (hR.discrete _ (sub_mem f.1.2 g.1.2) fun k nonneg => ?_)
  rcases lt_or_ge d k with above | below
  · exact f.2.sub g.2 k above
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    rw [map_sub, sub_eq_zero]
    exact congrFun same ⟨k, by omega⟩

/-- Each further order of pole multiplies their size by at most `|𝔸|`. -/
theorem card_le (hR : IsLattice R c) (a : ℕ) :
    Nat.card (RiemannRoch R (a + (c - 1))) ≤ Nat.card 𝔸 ^ a * Nat.card (RiemannRoch R (c - 1)) := by
  induction a with
  | zero => rw [Nat.cast_zero, zero_add, pow_zero, one_mul]
  | succ a ih =>
    have := hR.finite
    choose lift mem leading using hR.exists_leading (d := (a + 1 : ℕ) + (c - 1)) (by omega)
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun f => (coeff ((a + 1 : ℕ) + (c - 1)) f.1.1,
      ⟨f.1 - ⟨_, mem _⟩, (f.2.leading.cancel (leading _)).mono (by omega)⟩))
      fun f g same => Subtype.ext (Subtype.ext ?_)
    simpa using congrArg (fun p => p.2.1.1 + lift p.1) same

/-- A function with `a n` poles has at most `a n` zeros. -/
theorem card_quotient_le (hR : IsLattice R c) {u : R} (monic : Leading a 1 u.val) :
    Finite (R ⧸ Ideal.span {u}) ∧ Nat.card (R ⧸ Ideal.span {u}) ≤ Nat.card 𝔸 ^ a := by
  have := hR.finite
  have onto : Function.Surjective fun f : RiemannRoch R (a + (c - 1)) => Ideal.Quotient.mk (.span {u}) f.1 := by
    intro z
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f, mem, small⟩ := hR.division monic h
    lift f to R using mem
    exact ⟨⟨h - u * f, by simpa using small⟩, by simp⟩
  refine ⟨.of_surjective _ onto, ?_⟩
  choose remainder residue using onto
  have : Nonempty (RiemannRoch R (c - 1)) := ⟨0, .zero⟩
  refine Nat.le_of_mul_le_mul_right (le_trans ?_ (hR.card_le a)) Nat.card_pos
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun p => ⟨(remainder p.1).1 + u * p.2.1, (remainder p.1).2.add (monic.1.mul p.2.2)⟩) fun (z, f) (z', g) same => ?_
  have same : (remainder z).1 + u * f.1 = (remainder z').1 + u * g.1 := congrArg Subtype.val same
  obtain rfl : z = z' := by simpa [residue] using congrArg (Ideal.Quotient.mk (.span {u})) same
  exact congrArg _ <| Subtype.ext <| Subtype.ext <|
    (monic.isUnit isUnit_one).mul_left_cancel (congrArg Subtype.val (add_left_cancel same))

end IsLattice

end RigidMatrices.Curve
