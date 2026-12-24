import RigidMatrices.Curve.Lattice
import RigidMatrices.Curve.Tower.Tame
import RigidMatrices.Curve.Tower.Discrete

/-!
# The ring of regular functions

The coordinate ring of the tower is singular above the zeros of `δ = v ^ |K| - v`, and has too few functions of low
degree. We pass to the ring of all functions that are bounded there, in the sense that their high Frobenius powers
have a common denominator.

The point is that this ring interpolates at a degree that does not depend on the level. Take a polynomial in the
coordinates with the wanted leading coefficient, of any degree `d`. Its `d`-th section, for `q > d`, has the same
leading coefficient at degree 0, and by tameness it has the denominator `δ`. This takes the place of the Riemann–Roch
theorem.
-/

noncomputable section

namespace RigidMatrices.Curve

open Laurent
open scoped LaurentSeries

variable {K : Type} [Field K] [Fintype K] {ℓ n j k k' q : ℕ} {f g : (Fin n → K)⸨X⸩}

/-- The leading term of `δ ^ k`. -/
theorem leading_branch_pow (k : ℕ) : Leading (k * Fintype.card K : ℕ) 1 (branch K (v : (Fin n → K)⸨X⸩) ^ k) := by
  have := Fintype.one_lt_card (α := K)
  simpa [branch, sub_eq_add_neg] using
    ((leading_v_pow (𝔸 := Fin n → K) (Fintype.card K)).add_lower leading_v.1.neg (by omega)).pow k

/-- `R` behaves as the functions on a smooth curve that is tamely ramified over the line, and only at the zeros of
`δ`. -/
structure IsTame (R : Subalgebra K (Fin n → K)⸨X⸩) : Prop extends IsLattice R (Fintype.card K) where
  sections : ∀ q, FrobeniusPower K q → ∀ i < q, ∀ f ∈ R, branch K v ^ 2 * sectionOf q i f ∈ R
  normal : ∀ f, (∀ i : ℕ, branch K v ^ 2 * f ^ i ∈ R) → f ∈ R

namespace Tower

variable {T : Tower K ℓ n}

/-- All high Frobenius powers of `f` have the denominator `δ ^ k`. -/
private def HasDenominator (T : Tower K ℓ n) (j k : ℕ) (f : (Fin n → K)⸨X⸩) : Prop :=
  ∀ q, FrobeniusPower K q → k ≤ q → branch K v ^ k * f ^ q ∈ T.ring j

private theorem branch_pow_mem (k : ℕ) : branch K v ^ k ∈ T.ring j := pow_mem (sub_mem (pow_mem T.v_mem _) T.v_mem) k

private theorem HasDenominator.mono (h : T.HasDenominator j k f) (le : k ≤ k') : T.HasDenominator j k' f :=
  fun q hq large => by
    rw [← pow_sub_mul_pow _ le, mul_assoc]
    exact mul_mem (branch_pow_mem _) (h q hq (by omega))

private theorem HasDenominator.add (hf : T.HasDenominator j k f) (hg : T.HasDenominator j k g) :
    T.HasDenominator j k (f + g) := fun q hq large => by
  rw [hq.add_pow, mul_add]
  exact add_mem (hf q hq large) (hg q hq large)

private theorem HasDenominator.mul (hf : T.HasDenominator j k f) (hg : T.HasDenominator j k' g) :
    T.HasDenominator j (k + k') (f * g) := fun q hq large => by
  rw [pow_add, mul_pow, mul_mul_mul_comm]
  exact mul_mem (hf q hq (by omega)) (hg q hq (by omega))

private theorem hasDenominator_of_mem (mem : f ∈ T.ring j) : T.HasDenominator j 0 f :=
  fun q _ _ => mul_mem (branch_pow_mem _) (pow_mem mem q)

/-- The functions of level `j` that have no poles but those of `v`. -/
def regular (T : Tower K ℓ n) (j : ℕ) : Subalgebra K (Fin n → K)⸨X⸩ where
  carrier := {f | ∃ k, T.HasDenominator j k f}
  add_mem' := fun ⟨k, hf⟩ ⟨k', hg⟩ => ⟨k + k', (hf.mono (by omega)).add (hg.mono (by omega))⟩
  mul_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.mul hg⟩
  algebraMap_mem' a := ⟨0, hasDenominator_of_mem (Subalgebra.algebraMap_mem _ a)⟩

theorem ring_le_regular : T.ring j ≤ T.regular j := fun _ mem => ⟨0, hasDenominator_of_mem mem⟩

/-- A function is regular if one of its Frobenius powers is a polynomial in the coordinates. -/
private theorem regular_of_pow (hq : FrobeniusPower K q) (mem : f ^ q ∈ T.ring j) : f ∈ T.regular j :=
  ⟨q, fun q' hq' large => by
    obtain ⟨i, rfl⟩ := hq.dvd_of_le hq' large
    exact mul_mem (branch_pow_mem _) (pow_mul f q i ▸ pow_mem mem i)⟩

/-- The regular functions are discrete, and interpolate at the degree `|K|`. -/
private theorem isLattice (T : Tower K ℓ ((ℓ + 1) ^ j)) : IsLattice (T.regular j) (Fintype.card K) where
  v_mem := ring_le_regular T.v_mem
  discrete := by
    rintro f ⟨k, denominator⟩ small
    obtain ⟨q, hq, large⟩ := FrobeniusPower.exists_gt K (k * Fintype.card K + k)
    have zero :=
      T.discrete _ (denominator q hq (by omega)) (((leading_branch_pow k).1.mul (small.pow q)).mono (by omega))
    have zero : f ^ q = 0 := ((leading_branch_pow k).isUnit isUnit_one).mul_left_cancel (zero.trans (mul_zero _).symm)
    exact Laurent.ext fun i => by rw [← coeff_pow hq, zero, map_zero, map_zero]
  interpolate α := by
    obtain ⟨d, f, mem, leading⟩ := T.exists_leading α
    obtain ⟨q, hq, large⟩ := FrobeniusPower.exists_gt K d
    have constant : Leading 0 α (sectionOf q d f) :=
      ⟨leading.1.sectionOf hq (by omega), by simpa [coeff_sectionOf hq] using leading.2⟩
    exact ⟨_, regular_of_pow hq (T.tame hq large mem), by simpa using (leading_branch_pow 1).mul constant⟩

/-- One denominator serves all regular functions, because finitely many of them generate the rest over `K[v]`. -/
private theorem exists_common_denominator (T : Tower K ℓ ((ℓ + 1) ^ j)) :
    ∃ k, ∀ f ∈ T.regular j, T.HasDenominator j k f := by
  have := T.isLattice.finite (Fintype.card K)
  have := Fintype.ofFinite (RiemannRoch (T.regular j) (Fintype.card K))
  choose k denominator using fun f : RiemannRoch (T.regular j) (Fintype.card K) => f.1.2
  have generators (f) (mem : f ∈ T.regular j) (degree : DegreeLE (Fintype.card K) f) :
      T.HasDenominator j (∑ g, k g) f :=
    HasDenominator.mono (denominator ⟨⟨f, mem⟩, degree⟩)
      (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  refine ⟨∑ g, k g, fun f => ?_⟩
  induction f using induction_on_degree (𝔸 := Fin ((ℓ + 1) ^ j) → K) (Fintype.card K) with
  | small f degree => exact fun mem => generators f mem degree
  | step d above f degree ih =>
    intro mem
    obtain ⟨g, mem', leading⟩ := T.isLattice.interpolate (coeff d f)
    obtain ⟨i, rfl⟩ := Int.le.dest above.le
    have rest := ih (f - g * v ^ i) (degree.leading.cancel (by simpa using leading.mul (leading_v_pow i)))
      (sub_mem mem (mul_mem mem' (pow_mem T.isLattice.v_mem i)))
    simpa using rest.add ((generators g mem' leading.1).mul (hasDenominator_of_mem (pow_mem T.v_mem i)))

/-- **The regular functions are those of a smooth curve whose genus is `O(n)`.** -/
theorem isTame (T : Tower K ℓ ((ℓ + 1) ^ j)) : IsTame (T.regular j) where
  toIsLattice := T.isLattice
  sections := by
    rintro q hq i hi f ⟨k, denominator⟩
    obtain ⟨q', hq', large⟩ := FrobeniusPower.exists_gt K k
    have mem : (branch K v ^ q * f) ^ q' ∈ T.ring j := by
      rw [mul_pow, ← pow_mul, ← pow_sub_mul_pow _ (large.le.trans (Nat.le_mul_of_pos_left q' hq.pos)), mul_assoc]
      exact mul_mem (branch_pow_mem _) (denominator q' hq' large.le)
    have := regular_of_pow (hq'.mul hq) (T.tame (hq'.mul hq) (Nat.mul_lt_mul_of_pos_left hi hq'.pos) mem)
    rwa [sectionOf_pow hq hq', sectionOf_pow_mul hq hi, ← mul_assoc, ← sq] at this
  normal f bounded := by
    obtain ⟨k, common⟩ := T.exists_common_denominator
    obtain ⟨q, hq, large⟩ := FrobeniusPower.exists_gt K k
    refine ⟨k + 2 * q, fun q' hq' large' => ?_⟩
    obtain ⟨i, rfl⟩ := hq.dvd_of_le hq' (by omega)
    convert common _ (bounded i) q hq large.le using 1
    ring

end Tower

end RigidMatrices.Curve
