import Lueck.Background.Lang

/-!
# The plane is not simply connected

The surface `w ^ q - w = x ^ h (y ^ q - y)` is étale over the plane, because in characteristic `p` the derivative of
`w ^ q - w` is `-1`. It is irreducible, because its part above a line `y = b` with `b ^ q - b = 1` is the curve
`x ^ h = w ^ q - w`, to which Eisenstein's criterion applies at `w = 0`.
-/

noncomputable section

open Polynomial

namespace Lueck

variable {R K : Type} [CommRing R] [Field K] {q h : ℕ}

theorem etale_adjoinRoot {f : R[X]} (monic : f.Monic) (separable : f.Separable) : Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, e⟩ := separable
  let P : StandardEtalePair R := ⟨f, monic, 1, b, a, 0, by linear_combination e⟩
  exact .of_equiv (P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit _ _ (AdjoinRoot.mk P.f P.g) (isUnit_one.map _)).symm.restrictScalars R))

/-- The polynomial `w ^ q - w - z` in `w`. -/
def artinSchreier (q : ℕ) (z : R) : R[X] := X ^ q - X - C z

theorem separable_artinSchreier (char : (q : R) = 0) (z : R) : (artinSchreier q z).Separable :=
  ⟨0, -1, by simp [artinSchreier, derivative_X_pow, char]⟩

variable (hq : 1 < q)

include hq

theorem isMonicOfDegree_artinSchreier [Nontrivial R] (z : R) : (artinSchreier q z).IsMonicOfDegree q :=
  ((isMonicOfDegree_X_pow R q).sub (natDegree_X.trans_lt hq)).sub ((natDegree_C z).trans_lt (by omega))

theorem irreducible_curve (hh : 0 < h) : Irreducible (artinSchreier q (X ^ h : K[X])) := by
  have monic := monic_X_pow_sub_C (X ^ q - X : K[X]) hh.ne'
  have prime := (Ideal.span_singleton_prime X_ne_zero).2 (prime_X (R := K))
  have eisenstein : (X ^ h - C (X ^ q - X) : K[X][X]).IsEisensteinAt (.span {X}) := by
    refine monic.isEisensteinAt_of_mem_of_notMem prime.ne_top (fun {n} lt => ?_) ?_
    · rw [natDegree_X_pow_sub_C] at lt
      rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_sub, coeff_X_pow, ite_eq_right lt.ne, coeff_C]
      split_ifs <;> simp [(Nat.zero_lt_of_lt hq).ne]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff, coeff_sub, coeff_C_zero]
      exact fun zero => by simpa [hh.ne, hq.ne] using zero 1 one_lt_two
  have curve := (eisenstein.irreducible prime monic.isPrimitive (by rwa [natDegree_X_pow_sub_C])).map Bivariate.swap
  refine Associated.irreducible ⟨-1, ?_⟩ curve
  simp [artinSchreier, Bivariate.swap_X, Bivariate.swap_Y]

theorem irreducible_surface [IsAlgClosed K] (hh : 0 < h) :
    Irreducible (artinSchreier q (.X 0 ^ h * (.X 1 ^ q - .X 1) : MvPolynomial (Fin 2) K)) := by
  obtain ⟨b, hb⟩ := exists_pow_sub_self_eq hq (1 : K)
  refine (isMonicOfDegree_artinSchreier hq _).monic.irreducible_of_irreducible_map
    (MvPolynomial.eval₂Hom C ![X, C b]) _ ?_
  have hb : C b ^ q - C b = 1 := by simpa using congrArg C hb
  rw [artinSchreier, Polynomial.map_sub, map_C]
  simpa [artinSchreier, hb] using irreducible_curve (K := K) hq hh

/-- If it is irreducible, the equation `w ^ q - w = z` defines a connected finite étale cover with `q` sheets. -/
theorem artinSchreier_covers [IsDomain R] [UniqueFactorizationMonoid R] (char : (q : R) = 0) {z : R}
    (irreducible : Irreducible (artinSchreier q z)) :
    let A := AdjoinRoot (X ^ q - X - C z)
    IsDomain A ∧ Module.Finite R A ∧ Algebra.Etale R A ∧ Module.finrank R A = q :=
  let ⟨degree, monic⟩ := isMonicOfDegree_artinSchreier hq z
  ⟨AdjoinRoot.isDomain_of_prime irreducible.prime, monic.finite_adjoinRoot,
    etale_adjoinRoot monic (separable_artinSchreier char z), (AdjoinRoot.powerBasis' monic).finrank.trans degree⟩

end Lueck
