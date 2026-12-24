import PolynomialFactoring.Arithmetic.Quotient
import Shared.Algebra.Fields.Existence

/-!
# A function that is not constant, with values in the prime field

Let `f` be a reducible polynomial over the field `F` with `q = pᵐ` elements, and let it divide `x ^ qᵈ - x`, where `d`
is the degree of one of its irreducible factors. Modulo `f`, each trace `y + yᵖ + y ^ p² + ⋯` with `m d` terms satisfies
`bᵖ = b`. This file shows that the trace of some monomial is not a constant.
-/

noncomputable section

namespace PolynomialFactoring

open Finset Polynomial

/-- The sum of the first `N` iterated `p`th powers of `y`. -/
def powerTrace {A : Type} [CommRing A] (p N : ℕ) (y : A) : A := ∑ k ∈ range N, y ^ p ^ k

theorem map_powerTrace {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p N : ℕ) (y : A) :
    φ (powerTrace p N y) = powerTrace p N (φ y) := by
  simp only [powerTrace, map_sum, map_pow]

theorem isUnit_mk_iff {R : Type} [CommRing R] {f t : R[X]} : IsUnit (AdjoinRoot.mk f t) ↔ IsCoprime f t := by
  rw [isUnit_iff_exists_inv, AdjoinRoot.mk_surjective.exists]
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨v, u, h⟩ => ⟨u, by simpa [mul_comm] using congrArg (AdjoinRoot.mk f) h⟩⟩
  obtain ⟨v, hv⟩ := AdjoinRoot.mk_eq_mk.1 (show AdjoinRoot.mk f 1 = AdjoinRoot.mk f (t * u) by simp [hu])
  exact ⟨v, u, by linear_combination -hv⟩

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {f π : F[X]} {N : ℕ}

/-- A trace over a full period is fixed by the `p`th power. -/
theorem powerTrace_pow_card {A : Type} [CommRing A] [Algebra K A] {y : A} (period : y ^ Fintype.card K ^ N = y) :
    powerTrace (Fintype.card K) N y ^ Fintype.card K = powerTrace (Fintype.card K) N y := by
  have shift := (sum_range_succ (fun k => y ^ Fintype.card K ^ k) N).symm.trans (sum_range_succ' ..)
  rw [period, pow_zero, pow_one, add_left_inj] at shift
  rw [← FiniteField.frobeniusAlgHom_apply K, powerTrace, map_sum, shift]
  simp only [FiniteField.frobeniusAlgHom_apply, pow_succ, pow_mul]

/-- The trace is linear over `K`. So if the traces of the monomials are constants, then so are all traces. -/
theorem powerTrace_constant (monic : f.Monic) (z : PowerBasis K F)
    (monomials : ∀ i < z.dim, ∀ j < f.natDegree, ∃ c : K, algebraMap K (AdjoinRoot f) c =
      powerTrace (Fintype.card K) N (AdjoinRoot.of f (z.gen ^ i) * AdjoinRoot.root f ^ j))
    (y : AdjoinRoot f) : ∃ c : K, algebraMap K (AdjoinRoot f) c = powerTrace (Fintype.card K) N y := by
  let U := (LinearMap.range (Algebra.linearMap K (AdjoinRoot f))).comap
    (∑ k ∈ range N, (FiniteField.frobeniusAlgHom K (AdjoinRoot f) ^ k).toLinearMap)
  have mem (y) : y ∈ U ↔ ∃ c : K, algebraMap K (AdjoinRoot f) c = powerTrace (Fintype.card K) N y := by
    simp only [U, Submodule.mem_comap, LinearMap.mem_range, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
      FiniteField.frobeniusAlgHom_pow_apply, Algebra.linearMap_apply, powerTrace]
  refine (mem y).1 (Submodule.span_le.2 ?_ ((z.basis.smulTower (AdjoinRoot.powerBasis' monic).basis).mem_span y))
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [Module.Basis.smulTower_apply, PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow, Algebra.smul_def]
  exact (mem _).2 (monomials i i.2 j j.2)

/-- On a field with `pᴺ` elements this is the usual trace, which is not the zero function. -/
theorem exists_powerTrace_ne_zero {L : Type} [Field L] [Finite L] [Algebra K L]
    (card : Nat.card L = Fintype.card K ^ N) : ∃ x : L, powerTrace (Fintype.card K) N x ≠ 0 := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card] at card
  obtain rfl := Nat.pow_right_injective Fintype.one_lt_card card
  obtain ⟨x, one⟩ := Algebra.trace_surjective K L 1
  refine ⟨x, ?_⟩
  rw [powerTrace, ← Nat.card_eq_fintype_card, ← FiniteField.algebraMap_trace_eq_sum_pow, one, map_one]
  exact one_ne_zero

/-- If `y ^ M = y` for all `y` modulo `f`, then nothing is nilpotent, and so `f` has no repeated factor. -/
theorem not_dvd_of_pow_eq_self {g : F[X]} {M : ℕ} (ne : f ≠ 0) (product : f = π * g) (nonunit : ¬IsUnit π) (two : 2 ≤ M)
    (period : ∀ y : AdjoinRoot f, y ^ M = y) : ¬π ∣ g := fun dvd => by
  have square : AdjoinRoot.mk f g ^ 2 = 0 := by
    rw [← map_pow, AdjoinRoot.mk_eq_zero, product, sq]
    exact mul_dvd_mul_right dvd g
  have zero := AdjoinRoot.mk_eq_zero.1 ((period _).symm.trans (pow_eq_zero_of_le two square))
  rw [product] at zero ne
  exact nonunit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right (right_ne_zero_of_mul ne)).1 (by rwa [one_mul])))

/-- Some trace is not constant. Write `f = π g`. The trace of a suitable multiple of `g` is zero modulo `g`, but not
modulo `π`. -/
theorem exists_powerTrace_ne (ne : f ≠ 0) (reducible : ¬Irreducible f) (irreducible : Irreducible π) (dvd : π ∣ f)
    (card : Nat.card (AdjoinRoot π) = Fintype.card K ^ N) (period : ∀ y : AdjoinRoot f, y ^ Fintype.card K ^ N = y) :
    ∃ y : AdjoinRoot f, ∀ c : K, algebraMap K (AdjoinRoot f) c ≠ powerTrace (Fintype.card K) N y := by
  have := Fact.mk irreducible
  have : Finite (AdjoinRoot π) := Nat.finite_of_card_ne_zero (card ▸ (Nat.pow_pos Fintype.card_pos).ne')
  obtain ⟨g, product⟩ := id dvd
  -- As `g` is invertible modulo `π`, it has a multiple `g t` whose trace modulo `π` is not zero.
  have invertible : AdjoinRoot.mk π g ≠ 0 := mt AdjoinRoot.mk_eq_zero.1
    (not_dvd_of_pow_eq_self ne product irreducible.not_isUnit (card ▸ Finite.one_lt_card) period)
  obtain ⟨x, trace⟩ := exists_powerTrace_ne_zero card
  obtain ⟨t, ht⟩ := AdjoinRoot.mk_surjective ((AdjoinRoot.mk π g)⁻¹ * x)
  have multiple : AdjoinRoot.mk π (g * t) = x := by rw [map_mul, ht]; exact mul_inv_cancel_left₀ invertible x
  refine ⟨AdjoinRoot.mk f (g * t), fun c constant => ?_⟩
  rw [← map_powerTrace] at constant
  by_cases zero : c = 0
  · -- A trace that is zero modulo `f` is zero modulo `π`.
    rw [zero, map_zero, eq_comm, AdjoinRoot.mk_eq_zero] at constant
    exact trace (multiple ▸ (map_powerTrace ..).symm.trans (AdjoinRoot.mk_eq_zero.2 (dvd.trans constant)))
  · -- A trace that is any other constant makes its divisor `g` a unit.
    have divisor : g ∣ powerTrace (Fintype.card K) N (g * t) :=
      dvd_sum fun k _ => dvd_pow (dvd_mul_right ..) (Nat.pow_pos Fintype.card_pos).ne'
    have coprime := isUnit_mk_iff.1
      (isUnit_of_dvd_unit (map_dvd (AdjoinRoot.mk f) divisor) (constant ▸ (Ne.isUnit zero).map _))
    have unit : IsUnit g := coprime.isUnit_of_dvd' (product ▸ dvd_mul_left ..) dvd_rfl
    exact reducible (product ▸ (irreducible_mul_isUnit unit).2 irreducible)

/-- The trace of some monomial satisfies `bᵖ = b` and is not constant. -/
theorem exists_monomial_trace [Finite F] (monic : f.Monic) (z : PowerBasis K F) (reducible : ¬Irreducible f)
    (irreducible : Irreducible π) (dvd : π ∣ f)
    (period : AdjoinRoot.root f ^ Nat.card F ^ π.natDegree = AdjoinRoot.root f) : ∃ i < z.dim, ∃ j < f.natDegree,
      let b := powerTrace (Fintype.card K) (z.dim * π.natDegree) (AdjoinRoot.of f (z.gen ^ i) * AdjoinRoot.root f ^ j)
      b ^ Fintype.card K = b ∧ ∀ c : K, algebraMap K (AdjoinRoot f) c ≠ b := by
  have := Fintype.ofFinite F
  have card : Nat.card F ^ π.natDegree = Fintype.card K ^ (z.dim * π.natDegree) := by
    rw [Module.natCard_eq_pow_finrank (K := K), z.finrank, pow_mul, Nat.card_eq_fintype_card]
  have period (y : AdjoinRoot f) : y ^ Fintype.card K ^ (z.dim * π.natDegree) = y := by
    obtain ⟨t, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [Nat.card_eq_fintype_card] at period card
    rw [← card, ← AdjoinRoot.aeval_eq, ← FiniteField.aeval_pow_card_pow, period]
  obtain ⟨y, hy⟩ := exists_powerTrace_ne monic.ne_zero reducible irreducible dvd
    ((AdjoinRoot.natCard_eq irreducible.ne_zero).trans card) period
  by_contra none
  obtain ⟨c, hc⟩ := powerTrace_constant (N := z.dim * π.natDegree) monic z (fun i hi j hj => by_contra fun h =>
    none ⟨i, hi, j, hj, powerTrace_pow_card (period _), not_exists.1 h⟩) y
  exact hy c hc

end PolynomialFactoring
