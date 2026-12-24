import MappingClasses.Cover.Deck

/-!
# Deck transformations are isometries of the hyperbolic plane

`Definitions` describes a deck transformation only by what it does to the cusps and the edges. Here we check that the
symmetries of the Farey tessellation are exactly the Möbius transformations `x ↦ (a x + b) / (c x + d)` that come from
SL₂(ℤ). So the deck group is a subgroup of PSL₂(ℤ).
-/

noncomputable section

namespace MappingClasses.Sanity

open Equiv MatrixGroups

/-- The action of SL₂(ℤ) on the projective line `ℚ ∪ {∞}`. -/
def moebius : SL(2, ℤ) →* Perm Cusp :=
  (MulAction.toPermHom (GL (Fin 2) ℚ) (OnePoint ℚ)).comp (Matrix.SpecialLinearGroup.mapGL ℚ)

/-- The cusp `p / q`. -/
private def fraction (p q : ℤ) : Cusp := if q = 0 then ⊤ else (p / q : ℚ)

private theorem fraction_num_den {ε : ℤ} (ne : ε ≠ 0) : ∀ x : Cusp, fraction (ε * x.num) (ε * x.den) = x
  | ⊤ => ite_eq_left (mul_zero ε)
  | (q : ℚ) => by simp [fraction, Cusp.num, Cusp.den, ne, mul_div_mul_left, Rat.num_div_den]

private theorem num_den_fraction {p q : ℤ} (h : IsCoprime p q) :
    ∃ ε : ℤ, |ε| = 1 ∧ (fraction p q).num = ε * p ∧ (fraction p q).den = ε * q := by
  obtain rfl | ne := eq_or_ne q 0
  · have unit := isCoprime_zero_right.1 h
    exact ⟨p, Int.isUnit_iff_abs_eq.1 unit, (Int.isUnit_mul_self unit).symm, (mul_zero p).symm⟩
  obtain ⟨ε, hp, hq⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den p ne
  have unit := h.isUnit_of_dvd' ⟨_, hp⟩ ⟨_, hq⟩
  have square := Int.isUnit_mul_self unit
  rw [fraction, ite_eq_right ne]
  generalize (p / q : ℚ) = r at hp hq
  exact ⟨ε, Int.isUnit_iff_abs_eq.1 unit, by simp [Cusp.num, Cusp.den, hp, hq, ← mul_assoc, square]⟩

private theorem moebius_apply (A : SL(2, ℤ)) :
    ∀ x : Cusp, moebius A x = fraction (A 0 0 * x.num + A 0 1 * x.den) (A 1 0 * x.num + A 1 1 * x.den)
  | ⊤ => by
    have : moebius A ⊤ = if (A 1 0 : ℚ) = 0 then ⊤ else ((A 0 0 / A 1 0 : ℚ) : Cusp) := OnePoint.smul_infty_eq_ite _
    simp [this, fraction, Cusp.num, Cusp.den]
  | (q : ℚ) => by
    have : moebius A q = if A 1 0 * q + A 1 1 = 0 then ⊤ else
      (((A 0 0 * q + A 0 1) / (A 1 0 * q + A 1 1) : ℚ) : Cusp) := OnePoint.smul_some_eq_ite
    have row (a b : ℤ) : ((a * q.num + b * q.den : ℤ) : ℚ) = (a * q + b) * q.den := by simp [add_mul, mul_assoc]
    simp only [this, fraction, Cusp.num, Cusp.den, ← Int.cast_eq_zero (α := ℚ), row]
    simp [mul_div_mul_right]

/-- A Möbius transformation keeps determinants, up to a sign for each cusp. So it keeps the edges and the order. -/
private theorem moebius_mem (A : SL(2, ℤ)) : moebius A ∈ modular := by
  have det : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := A.1.det_fin_two ▸ A.2
  have coprime (x : Cusp) : IsCoprime (A 0 0 * x.num + A 0 1 * x.den) (A 1 0 * x.num + A 1 1 * x.den) := by
    obtain ⟨u, v, one⟩ : IsCoprime x.num x.den := by cases x; exacts [isCoprime_one_left, Rat.isCoprime_num_den _]
    exact ⟨u * A 1 1 - v * A 1 0, v * A 0 0 - u * A 0 1, by linear_combination (u * x.num + v * x.den) * det + one⟩
  choose ε unit num den using fun x => moebius_apply A x ▸ num_den_fraction (coprime x)
  have keeps (x y : Cusp) : (moebius A x).det (moebius A y) = ε x * ε y * x.det y := by
    simp only [Cusp.det, num, den]
    linear_combination ε x * ε y * (x.num * y.den - x.den * y.num) * det
  refine mem_modular (fun x y z h => ?_) fun x y h => show |Cusp.det _ _| = 1 by simp [keeps, unit, h.abs_det]
  refine (ccw_or_ccw (by simpa using h.ne₁₂) (by simpa using h.ne₂₃) (by simpa using h.ne₁₃)).resolve_right fun k => ?_
  have reversed := k.det_pos
  rw [keeps, keeps, keeps, Cusp.det_comm x y, Cusp.det_comm z x, Cusp.det_comm y z] at reversed
  linarith [mul_nonneg (sq_nonneg (ε x * ε y * ε z)) h.det_pos.le]

/-- The symmetries of the Farey tessellation are the Möbius transformations. -/
theorem range_moebius : moebius.range = modular := by
  refine le_antisymm (fun _ ⟨A, eq⟩ => eq ▸ moebius_mem A) fun γ mem => ?_
  have unit := Int.isUnit_iff_abs_eq.2 (farey_base.map mem).abs_det
  -- The columns of the matrix are the images of `∞` and `0`.
  let ε := (γ ⊤).det (γ 0)
  let A : SL(2, ℤ) := ⟨!![(γ ⊤).num, ε * (γ 0).num; (γ ⊤).den, ε * (γ 0).den], by
    rw [Matrix.det_fin_two_of, ← Int.isUnit_mul_self unit]; simp only [ε, Cusp.det]; ring⟩
  refine ⟨A, modular.ext (moebius_mem A) mem farey_base.ne ?_ ?_⟩
  · rw [moebius_apply, ← fraction_num_den one_ne_zero (γ ⊤)]
    simp [A, show Cusp.num ⊤ = 1 from rfl, show Cusp.den ⊤ = 0 from rfl]
  · rw [moebius_apply, ← fraction_num_den unit.ne_zero (γ 0)]
    simp [A, ε, show Cusp.num 0 = 0 from rfl, show Cusp.den 0 = 1 from rfl]

/-- Every deck transformation is a Möbius transformation. -/
theorem deck_le_range_moebius (T : Triangulation) : T.deck ≤ moebius.range := range_moebius ▸ T.deck_le_modular

end MappingClasses.Sanity
