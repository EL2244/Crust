import Shared.Algebra.Fields.Cyclotomic

/-!
# The irreducible factors of a cyclotomic polynomial

Over a finite field, the factors of `Φᵣ` are the minimal polynomials of the primitive `r`th roots of unity `x`. We name
a factor by its value at a number `t`. The name is a known polynomial in `x`, and any polynomial is easy to sum over the
roots of unity. So sums over the factors can be computed without knowing any of them.
-/

noncomputable section

namespace PolynomialFactoring

open Finset Polynomial

variable {K : Type} [Field K] {r : ℕ} {x : AlgebraicClosure K}

open Classical in
/-- The monic irreducible factors of the `r`th cyclotomic polynomial. -/
def cyclotomicFactors (K : Type) [Field K] (r : ℕ) : Finset K[X] :=
  (primitiveRoots r (AlgebraicClosure K)).image (minpoly K)

/-- The irreducible polynomial whose roots are the `j`th powers of those of `f`. -/
def powerRoots (j : ℕ) (f : K[X]) : K[X] := minpoly K (AdjoinRoot.root f ^ j)

/-- The product of `t - y` over the conjugates `y` of a primitive `r`th root of unity, as a polynomial in that root. -/
def factorName (r : ℕ) (t : K) : K[X] :=
  ∏ k ∈ range (orderOf (Nat.card K : ZMod r)), (C t - X ^ ((Nat.card K : ZMod r) ^ k).val)

/-- The sum of the values of `w` at the primitive `r`th roots of unity. -/
def sumAtRootsOfUnity (r : ℕ) (w : K[X]) : K :=
  ∑ k ∈ range (w.natDegree + 1), w.coeff k * ((if r ∣ k then (r : K) else 0) - 1)

theorem powerRoots_minpoly (j : ℕ) (x : AlgebraicClosure K) : powerRoots j (minpoly K x) = minpoly K (x ^ j) := by
  have := Fact.mk (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) x))
  let φ := AdjoinRoot.liftAlgHom (minpoly K x) (Algebra.ofId K _) x (minpoly.aeval K x)
  have root : φ (AdjoinRoot.root _) = x := AdjoinRoot.liftAlgHom_root ..
  rw [powerRoots, ← minpoly.algHom_eq φ φ.toRingHom.injective, map_pow, root]

theorem aeval_cyclotomic_eq_zero [NeZero (r : K)] : aeval x (cyclotomic r K) = 0 ↔ IsPrimitiveRoot x r := by
  have : NeZero (r : AlgebraicClosure K) := .nat_of_injective (algebraMap K _).injective
  rw [← eval_map_algebraMap, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]

/-- A reducible divisor of `Φᵣ` has two roots that are not conjugate. -/
theorem exists_roots_minpoly_ne [NeZero (r : K)] {g : K[X]} (dvd : g ∣ cyclotomic r K) (pos : 0 < g.natDegree)
    (reducible : ¬Irreducible g) :
    ∃ x y : AlgebraicClosure K, aeval x g = 0 ∧ aeval y g = 0 ∧ minpoly K x ≠ minpoly K y := by
  obtain ⟨f, f', nonunit, nonunit', rfl⟩ :=
    (irreducible_or_factor (not_isUnit_of_natDegree_pos g pos)).resolve_left reducible
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) f (mt isUnit_iff_degree_eq_zero.2 nonunit)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) f' (mt isUnit_iff_degree_eq_zero.2 nonunit')
  exact ⟨x, y, by simp [hx], by simp [hy], fun same => minpoly.not_isUnit K x
    (squarefree_cyclotomic r K _ ((mul_dvd_mul (minpoly.dvd K x hx) (same ▸ minpoly.dvd K y hy)).trans dvd))⟩

variable [prime : Fact r.Prime]

theorem mem_cyclotomicFactors {f : K[X]} :
    f ∈ cyclotomicFactors K r ↔ ∃ x : AlgebraicClosure K, IsPrimitiveRoot x r ∧ minpoly K x = f := by
  simp only [cyclotomicFactors, mem_image, mem_primitiveRoots prime.out.pos]

/-- Raising the roots to a power permutes the factors, and can take any one of them to any other. -/
theorem exists_powerRoots_eq {f g : K[X]} (hf : f ∈ cyclotomicFactors K r) (hg : g ∈ cyclotomicFactors K r) :
    ∃ j < r, ¬r ∣ j ∧ powerRoots j f = g ∧
      Set.MapsTo (powerRoots j) (cyclotomicFactors K r : Set K[X]) (cyclotomicFactors K r) ∧
      Set.InjOn (powerRoots j) (cyclotomicFactors K r : Set K[X]) := by
  obtain ⟨x, hx, rfl⟩ := mem_cyclotomicFactors.1 hf
  obtain ⟨y, hy, rfl⟩ := mem_cyclotomicFactors.1 hg
  obtain ⟨j, lt, coprime, rfl⟩ := hx.isPrimitiveRoot_iff.1 hy
  obtain ⟨m, -, inverse⟩ := Nat.exists_mul_mod_eq_one_of_coprime coprime prime.out.one_lt
  refine ⟨j, lt, prime.out.coprime_iff_not_dvd.1 coprime.symm, powerRoots_minpoly j x, fun f hf => ?_,
    Set.LeftInvOn.injOn (f₁' := powerRoots m) fun f hf => ?_⟩
  all_goals obtain ⟨z, hz, rfl⟩ := mem_cyclotomicFactors.1 hf
  · exact mem_cyclotomicFactors.2 ⟨_, hz.pow_of_coprime j coprime, (powerRoots_minpoly j z).symm⟩
  · rw [powerRoots_minpoly, powerRoots_minpoly, ← pow_mul, pow_eq_pow_mod _ hz.pow_eq_one, inverse, pow_one]

theorem sum_primitiveRoots_pow {L : Type} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ r) (k : ℕ) :
    ∑ x ∈ primitiveRoots r L, x ^ k = (if r ∣ k then (r : L) else 0) - 1 := by
  classical
  have powers : primitiveRoots r L = ((range r).erase 0).image (ζ ^ ·) := eq_of_superset_of_card_ge
    (image_subset_iff.2 fun i hi => (mem_primitiveRoots prime.out.pos).2 (hζ.pow_of_coprime i
      (Nat.coprime_of_lt_prime (ne_of_mem_erase hi) (mem_range.1 (mem_of_mem_erase hi)) prime.out).symm))
    (by rw [card_image_of_injOn (hζ.injOn_pow.mono (coe_subset.2 (erase_subset ..))), hζ.card_primitiveRoots,
      Nat.totient_prime prime.out, card_erase_of_mem (mem_range.2 prime.out.pos), card_range])
  rw [powers, sum_image (hζ.injOn_pow.mono (coe_subset.2 (erase_subset ..))),
    sum_erase_eq_sub (mem_range.2 prime.out.pos)]
  simp only [pow_right_comm ζ _ k, pow_zero, one_pow, ← hζ.pow_eq_one_iff_dvd]
  split_ifs with one
  · simp [one]
  · rw [geom_sum_eq one, pow_right_comm, hζ.pow_eq_one, one_pow, sub_self, zero_div]

theorem natDegree_minpoly_eq_orderOf [Finite K] (hx : IsPrimitiveRoot x r) :
    (minpoly K x).natDegree = orderOf (Nat.card K : ZMod r) := by
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.natDegree_eq_orderOf (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)) (minpoly.aeval K x)
    prime.out.ne_zero hx

theorem aeval_factorName [Finite K] (hx : IsPrimitiveRoot x r) (t : K) :
    aeval x (factorName r t) = algebraMap K _ ((minpoly K x).eval t) := by
  have := Fintype.ofFinite K
  have integral := Algebra.IsIntegral.isIntegral (R := K) x
  rw [← eval₂_at_apply, ← eval_map, FiniteField.map_eq_prod_X_sub_C_pow (minpoly.irreducible integral)
    (minpoly.monic integral) (minpoly.aeval K x), natDegree_minpoly_eq_orderOf hx, factorName, map_prod, eval_prod]
  refine prod_congr rfl fun k _ => ?_
  rw [← Nat.cast_pow, ZMod.val_natCast]
  simp [← pow_eq_pow_mod _ hx.pow_eq_one]

variable [NeZero (r : K)]

theorem cyclotomicFactors_nonempty : (cyclotomicFactors K r).Nonempty :=
  let ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) r
  ⟨_, mem_cyclotomicFactors.2 ⟨ζ, hζ, rfl⟩⟩

theorem card_cyclotomicFactors_lt : #(cyclotomicFactors K r) < r := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) r
  exact card_image_le.trans_lt (hζ.card_primitiveRoots.trans_lt (Nat.totient_lt r prime.out.one_lt))

theorem orderOf_card_pos [Finite K] : 0 < orderOf (Nat.card K : ZMod r) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) r
  exact natDegree_minpoly_eq_orderOf hζ ▸ minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral ζ)

theorem algebraMap_sumAtRootsOfUnity (w : K[X]) :
    algebraMap K _ (sumAtRootsOfUnity r w) = ∑ x ∈ primitiveRoots r (AlgebraicClosure K), aeval x w := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) r
  simp only [aeval_eq_sum_range, Algebra.smul_def]
  rw [sum_comm]
  simp [sumAtRootsOfUnity, ← mul_sum, sum_primitiveRoots_pow hζ, apply_ite (algebraMap K _)]

/-- A sum over the factors is a sum over the roots of unity, in which each factor occurs as often as its degree. -/
theorem mul_sum_cyclotomicFactors [Finite K] {φ : K[X] → K} {w : K[X]}
    (value : ∀ x : AlgebraicClosure K, IsPrimitiveRoot x r → aeval x w = algebraMap K _ (φ (minpoly K x))) :
    orderOf (Nat.card K : ZMod r) * ∑ f ∈ cyclotomicFactors K r, φ f = sumAtRootsOfUnity r w := by
  classical
  have mem {x : AlgebraicClosure K} := mem_primitiveRoots (ζ := x) prime.out.pos
  refine (algebraMap K (AlgebraicClosure K)).injective ?_
  rw [algebraMap_sumAtRootsOfUnity, sum_congr rfl fun x hx => value x (mem.1 hx), ← map_sum, sum_comp φ (minpoly K),
    mul_sum]
  refine congrArg _ (sum_congr rfl fun f hf => ?_)
  obtain ⟨x, hx, rfl⟩ := mem_cyclotomicFactors.1 hf
  have integral := Algebra.IsIntegral.isIntegral (R := K) x
  rw [nsmul_eq_mul, ← natDegree_minpoly_eq_orderOf hx,
    ← card_rootSet_eq_natDegree (K := AlgebraicClosure K) (Algebra.IsSeparable.isSeparable K x) (IsAlgClosed.splits _),
    ← Set.toFinset_card]
  congr 3
  ext y
  rw [Set.mem_toFinset, ← isConjRoot_iff_mem_minpoly_rootSet integral, mem_filter, mem, isConjRoot_def, eq_comm,
    iff_and_self, ← aeval_cyclotomic_eq_zero, ← minpoly.dvd_iff]
  exact fun same => same ▸ minpoly.dvd K x (aeval_cyclotomic_eq_zero.2 hx)

end PolynomialFactoring
