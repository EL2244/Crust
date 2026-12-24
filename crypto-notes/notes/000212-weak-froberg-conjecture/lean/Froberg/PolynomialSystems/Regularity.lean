import Froberg.Background.ModSquares
/-!
# Reading off the degree of regularity

The degree of regularity is the first degree in which the Hilbert series of the parts of highest degree has a zero.
So a lower bound on that series is a lower bound on the degree of regularity.
-/
namespace Froberg
open Submodule
open MvPolynomial
open PowerSeries (coeff)

theorem firstNonpositive_eq {K : PowerSeries ℝ} {e : ℕ} (before : ∀ i < e, 0 < coeff i K) (h : coeff e K ≤ 0) :
    firstNonpositive K = e :=
  le_antisymm (iInf₂_le e h) (le_iInf₂ fun i hi => Nat.cast_le.2 (not_lt.1 fun lt => (before i lt).not_ge hi))

/-- A quotient whose Hilbert series is at least [K]₊ does not vanish before the first nonpositive coefficient. -/
theorem firstNonpositive_le_of_vanishes {F R α : Type*} [Field F] [CommRing R] [Algebra F R]
    {forms : ℕ → Submodule F R} [ConnectedGrading forms] {f : α → R} {K : PowerSeries ℝ}
    (bound : truncation K ≼ hilbertSeries forms f) {e : ℕ} (vanishes : ∀ p ∈ forms e, p ∈ Ideal.span (Set.range f)) :
    firstNonpositive K ≤ e := by
  obtain ⟨i, hi, nonpos⟩ : ∃ i ≤ e, coeff i K ≤ 0 := by
    by_contra! pos
    have zero : dimModulo (forms e) ((Ideal.span (Set.range f)).restrictScalars F) = 0 :=
      dimModulo_eq_zero_iff.2 vanishes
    have := bound e
    rw [coeff_truncation_of_pos pos, hilbertSeries, PowerSeries.coeff_mk, zero, Nat.cast_zero] at this
    exact (pos e le_rfl).not_ge this
  exact iInf₂_le_of_le i nonpos (Nat.cast_le.2 hi)

/-! ## The part of highest degree -/

variable {F : Type*} [Field F] {n : ℕ}

theorem topPart_isHomogeneous (g : Poly F n) : IsHomogeneous (topPart g) (totalDegree g) :=
  homogeneousComponent_isHomogeneous _ g

/-- Terms of lower degree do not change the part of highest degree. -/
theorem topPart_sub {f l : Poly F n} {d : ℕ} (hf : IsHomogeneous f d) (nonzero : f ≠ 0) (hl : totalDegree l < d) :
    topPart (f - l) = f := by
  have component : homogeneousComponent d (f - l) = f := by
    rw [map_sub, homogeneousComponent_of_mem hf, ite_eq_left rfl, homogeneousComponent_eq_zero _ _ hl, sub_zero]
  have degree : totalDegree (f - l) = d := le_antisymm (totalDegree_sub_le hf.totalDegree_le hl.le)
    (not_lt.1 fun lt => nonzero (component.symm.trans (homogeneousComponent_eq_zero _ _ lt)))
  rw [topPart, degree, component]

theorem topPart_X_sq_sub (j : Fin n) {l : Poly F n} (hl : totalDegree l ≤ 1) : topPart (X j ^ 2 - l) = X j ^ 2 :=
  topPart_sub (isHomogeneous_X_pow j 2) (pow_ne_zero 2 (X_ne_zero j)) (Nat.lt_succ_of_le hl)

/-- The squares of the variables generate all forms of degree `e` exactly when e > n. -/
theorem squares_generate_iff (e : ℕ) :
    (∀ p ∈ Poly.forms F n e, p ∈ Ideal.span (Set.range fun j => (X j : Poly F n) ^ 2)) ↔ n < e := by
  rw [← Nat.choose_eq_zero_iff, ← ModSquares.finrank_forms (F := F), Submodule.finrank_eq_zero, eq_bot_iff,
    ModSquares.forms, map_le_iff_le_comap]
  exact forall₂_congr fun _ _ => ModSquares.mk_eq_zero.symm

/-- Including the field equations xⱼ² = xⱼ amounts to working in Rₙ. -/
theorem vanishes_modSquares {m e : ℕ} {g : Fin m → Poly F n}
    (vanishes : ∀ p ∈ Poly.forms F n e,
      p ∈ Ideal.span (Set.range fun i => topPart (Fin.append g (fun j => X j ^ 2 - X j) i))) :
    ∀ a ∈ ModSquares.forms F n e, a ∈ Ideal.span (Set.range fun i => ModSquares.mk F n (topPart (g i))) := by
  rintro _ ⟨p, hp, rfl⟩
  refine Ideal.mem_comap (f := ModSquares.mk F n) |>.1 (Ideal.span_le.2 ?_ (vanishes p hp))
  refine Set.range_subset_iff.2 fun i => Ideal.mem_comap.2 ?_
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact Ideal.subset_span ⟨i, rfl⟩
  | right j =>
    rw [Fin.append_right, topPart_X_sq_sub j (totalDegree_X_le j),
      ModSquares.mk_eq_zero.2 (Ideal.subset_span ⟨j, rfl⟩)]
    exact zero_mem _

end Froberg
