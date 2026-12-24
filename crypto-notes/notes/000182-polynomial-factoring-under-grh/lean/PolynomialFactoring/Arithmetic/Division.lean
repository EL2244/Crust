import PolynomialFactoring.Arithmetic.Polynomials

/-!
# Long division and Euclid's algorithm
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section LongDivision

variable {R : Type} [CommRing R]

/-- The part of the quotient of `f` by `h` that long division has found after `i` steps. -/
def longDivision (f h : R[X]) : ℕ → R[X]
  | 0 => 0
  | i + 1 => longDivision f h i +
    C ((f - h * longDivision f h i).coeff (h.natDegree + (f.natDegree - i))) * X ^ (f.natDegree - i)

theorem natDegree_longDivision_le (f h : R[X]) (i : ℕ) : (longDivision f h i).natDegree ≤ f.natDegree := by
  induction i with
  | zero => simp [longDivision]
  | succ i ih =>
    exact (natDegree_add_le ..).trans (max_le ih ((natDegree_C_mul_X_pow_le ..).trans (Nat.sub_le ..)))

/-- Each step clears one more coefficient of the remainder. -/
theorem coeff_sub_mul_longDivision {f h : R[X]} (monic : h.Monic) {i k : ℕ} (hi : i ≤ f.natDegree + 1)
    (hk : h.natDegree + f.natDegree < k + i) : (f - h * longDivision f h i).coeff k = 0 := by
  induction i with
  | zero => simpa [longDivision] using coeff_eq_zero_of_natDegree_lt (by omega)
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + (f.natDegree - i) := ⟨k - (f.natDegree - i), by omega⟩
    rw [longDivision, mul_add, ← sub_sub, coeff_sub, ← mul_assoc, coeff_mul_X_pow, coeff_mul_C]
    obtain rfl | lt : j = h.natDegree ∨ h.natDegree < j := by omega
    · rw [monic.coeff_natDegree, one_mul, sub_self]
    · rw [ih (by omega) (by omega), coeff_eq_zero_of_natDegree_lt lt, zero_mul, sub_self]

theorem divByMonic_eq_longDivision (f : R[X]) {h : R[X]} (monic : h.Monic) :
    f /ₘ h = longDivision f h (f.natDegree + 1) := by
  nontriviality R
  refine (div_modByMonic_unique _ (f - h * longDivision f h (f.natDegree + 1)) monic ⟨sub_add_cancel .., ?_⟩).1
  rw [degree_eq_natDegree monic.ne_zero, degree_lt_iff_coeff_zero]
  exact fun k hk => coeff_sub_mul_longDivision monic le_rfl (by omega)

end LongDivision

section Euclid

variable {K : Type} [Field K] [DecidableEq K[X]]

/-- One step of Euclid's algorithm. -/
def euclidStep (x : K[X] × K[X]) : K[X] × K[X] := if x.1 = 0 then x else (x.2 % x.1, x.1)

/-- Euclid's algorithm has ended once the number of steps exceeds the degree. -/
theorem euclidStep_iterate {n : ℕ} {f g : K[X]} (h : f ≠ 0 → f.natDegree < n) :
    euclidStep^[n] (f, g) = (0, EuclideanDomain.gcd f g) := by
  induction n generalizing f g with
  | zero => simp [show f = 0 by simpa using h]
  | succ n ih =>
    rw [Function.iterate_succ_apply, euclidStep]
    split_ifs with zero
    · exact ih fun ne => absurd zero ne
    · rw [EuclideanDomain.gcd_val]
      exact ih fun ne => (natDegree_lt_natDegree ne (degree_mod_lt g zero)).trans_le (Nat.le_of_lt_succ (h zero))

theorem natDegree_euclidStep_iterate {d : ℕ} (n : ℕ) {x : K[X] × K[X]} (h : x.1.natDegree ≤ d ∧ x.2.natDegree ≤ d) :
    (euclidStep^[n] x).1.natDegree ≤ d ∧ (euclidStep^[n] x).2.natDegree ≤ d := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    refine ih (x := euclidStep x) ?_
    rw [euclidStep]
    split_ifs with zero
    exacts [h, ⟨(natDegree_le_natDegree (degree_mod_lt _ zero).le).trans h.1, h.1⟩]

end Euclid

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree}

section Ring

variable {R : α → Type} [∀ a, Coded (R a)] [∀ a, CommRing (R a)] {f h : ∀ a, (R a)[X]}

/-- A monic polynomial that has been computed. -/
structure Modulus (e : α → Tree) (h : ∀ a, (R a)[X]) : Prop where
  ptime : PTime e h
  monic : ∀ a, (h a).Monic

theorem Modulus.pull (hh : Modulus e h) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Modulus e' fun a => h (φ a) :=
  ⟨hh.ptime.pull φ hφ, fun _ => hh.monic _⟩

@[effective] protected theorem PTime.divByMonic (hR : Effective e R) (hf : PTime e f) (hh : Modulus e h) :
    PTime e fun a => f a /ₘ h a := by
  have := hh.ptime
  exact (PTime.recursion (σ := fun a => longDivision (f a) (h a)) (n := fun a => (f a).natDegree + 1)
    (fun a i q => q + C ((f a - h a * q).coeff ((h a).natDegree + ((f a).natDegree - i))) * X ^ ((f a).natDegree - i))
    (fun _ _ => rfl) (SmallIf.natDegree_le hR (PTime.natDegree hf).pbound) (fun _ _ _ => natDegree_longDivision_le ..)
    (by effective) (PTime.zeroPolynomial hR) (by effective)).congr fun a => divByMonic_eq_longDivision _ (hh.monic a)

@[effective] protected theorem PTime.modByMonic (hR : Effective e R) (hf : PTime e f) (hh : Modulus e h) :
    PTime e fun a => f a %ₘ h a := by
  have := hh.ptime
  simp only [modByMonic_eq_sub_mul_div]
  effective

end Ring

section Field

variable {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {f g : ∀ a, (K a)[X]}

open Classical in
/-- The monic multiple of a polynomial. For the zero polynomial it is taken to be `1`. -/
def monicPart {K : Type} [Field K] (g : K[X]) : K[X] := if g = 0 then 1 else g * C g.leadingCoeff⁻¹

theorem monic_monicPart {K : Type} [Field K] (g : K[X]) : (monicPart g).Monic := by
  unfold monicPart
  split_ifs with zero
  exacts [monic_one, monic_mul_leadingCoeff_inv zero]

theorem associated_monicPart {K : Type} [Field K] {g : K[X]} (ne : g ≠ 0) : Associated g (monicPart g) := by
  rw [monicPart, ite_eq_right ne]
  exact associated_mul_unit_right _ _ (isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 ne)).isUnit)

@[effective] theorem Modulus.monicPart (hK : Effective e K) (hg : PTime e g) : Modulus e fun a => monicPart (g a) :=
  ⟨by effective, fun _ => monic_monicPart _⟩

@[effective] theorem PTime.divPolynomial (hK : Effective e K) (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => f a / g a := by
  refine .congr (f := fun a => C (g a).leadingCoeff⁻¹ * (f a /ₘ monicPart (g a))) (by effective) fun a => ?_
  by_cases zero : g a = 0 <;> simp [monicPart, div_def, zero]

@[effective] theorem PTime.modPolynomial (hK : Effective e K) (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => f a % g a := by
  simp only [EuclideanDomain.mod_eq_sub_mul_div]
  effective

@[effective] theorem PTime.gcdPolynomial [∀ a, DecidableEq (K a)[X]] (hK : Effective e K) (hf : PTime e f)
    (hg : PTime e g) : PTime e fun a => EuclideanDomain.gcd (f a) (g a) := by
  have small := SmallIf.natDegree_le hK (n := fun a => (f a).natDegree + (g a).natDegree) (by effective)
  have run := PTime.iterate_of_invariant (f := fun _ => euclidStep) (z := fun a => (f a, g a))
    (n := fun a => (f a).natDegree + 1) (small.prod small)
    (fun a i _ => natDegree_euclidStep_iterate i ⟨Nat.le_add_right .., Nat.le_add_left ..⟩)
    (by effective) (by effective) (by effective)
  exact run.snd.congr fun a => by rw [euclidStep_iterate fun _ => Nat.lt_succ_self _]

end Field

end PolynomialFactoring
