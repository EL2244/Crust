import ConcreteGap.Definitions
import ConcreteGap.Extraction.Field

/-!
# The hard function in terms of fields

`hardFunction` is defined on lists of bits. Here we restate it with the elements of its two fields.
-/

noncomputable section
namespace ConcreteGap.HardFunction
open Complexity Finset Modulus
open Polynomial hiding cyclotomic

/-- The value at `ξ` of the polynomial whose `n` coefficients are listed in `t`. -/
def evaluate (P : Modulus) (n : ℕ) (t : ℕ → F2) (ξ : P.Residue) : P.Residue :=
  ∑ i ∈ range n, P.ofBits (skip (i * P.degree) t) * ξ ^ i

/-- The last look-up, at the address `u`. -/
def lastBit (d n : ℕ) (t u : ℕ → F2) : F2 :=
  ∑ i ∈ range (2 * d), (cyclotomic d).toBits (evaluate (cyclotomic d) n t ((cyclotomic d).ofBits u)) i * u (2 * d + i)

/-- A list of bits, continued by zeros. -/
def bitsOf (x : List F2) (i : ℕ) : F2 := x.getD i 0

theorem bitsOf_of_le {x : List F2} {i : ℕ} (h : x.length ≤ i) : bitsOf x i = 0 := by simp [bitsOf, h]

theorem bitsOf_drop (x : List F2) (n : ℕ) : bitsOf (x.drop n) = skip n (bitsOf x) := funext fun i => by simp [bitsOf, skip]

theorem bitsOf_ofFn {n : ℕ} (x : Fin n → F2) : bitsOf (List.ofFn x) = pad x :=
  funext fun i => by by_cases h : i < n <;> simp [bitsOf, pad, h]

theorem ofBits_take (P : Modulus) (x : List F2) : P.ofBits (bitsOf (x.take P.degree)) = P.ofBits (bitsOf x) :=
  P.ofBits_inj.2 fun i hi => by simp [bitsOf, List.getElem?_take, hi]

theorem toBits_ofBits_bitsOf {P : Modulus} {x : List F2} (short : x.length ≤ P.degree) :
    P.toBits (P.ofBits (bitsOf x)) = bitsOf x :=
  funext fun i => by rw [toBits_ofBits]; split_ifs; exacts [rfl, (bitsOf_of_le (by omega)).symm]

theorem mk_toPolynomial {P : Modulus} {x : List F2} (short : x.length ≤ P.degree) :
    AdjoinRoot.mk P.poly (toPolynomial x) = P.ofBits (bitsOf x) := by
  rw [ofBits_eq_mk]
  refine congrArg _ (Polynomial.ext fun i => ?_)
  rcases lt_or_ge i x.length with h | h
  · simp [toPolynomial, coeff_monomial, bitsOf, h, h.trans_le short]
  · simp [toPolynomial, coeff_monomial, bitsOf_of_le h, h]

theorem length_lookUp (d : ℕ) (t ξ : List F2) : (lookUp d t ξ).length = 2 * d := by simp [lookUp]

/-- A look-up evaluates a polynomial. -/
theorem ofBits_lookUp {d : ℕ} (pos : 0 < d) (t : List F2) {ξ : List F2} (short : ξ.length ≤ 2 * d) :
    (cyclotomic d).ofBits (bitsOf (lookUp d t ξ)) =
      evaluate (cyclotomic d) t.length (bitsOf t) ((cyclotomic d).ofBits (bitsOf ξ)) := by
  have value : evaluate (cyclotomic d) t.length (bitsOf t) ((cyclotomic d).ofBits (bitsOf ξ)) = AdjoinRoot.mk (cyclotomic d).poly
      (∑ i ∈ range t.length, toPolynomial ((t.drop (2 * d * i)).take (2 * d)) * toPolynomial ξ ^ i) := by
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, mk_toPolynomial (P := cyclotomic d) short,
      mk_toPolynomial (P := cyclotomic d) (List.length_take_le (2 * d) _), ← bitsOf_drop,
      ← ofBits_take _ (t.drop (i * _)), mul_comm i]
    rfl
  refine (ofBits_eq_iff _).2 fun i (hi : i < 2 * d) => ?_
  rw [value, toBits_mk, poly_cyclotomic pos]
  simp [bitsOf, lookUp, hi]

theorem ofBits_iterate_lookUp {d : ℕ} (pos : 0 < d) (t : List F2) (k : ℕ) {ξ : List F2} (short : ξ.length ≤ 2 * d) :
    bitsOf ((lookUp d t)^[k] ξ) =
      (cyclotomic d).toBits ((evaluate (cyclotomic d) t.length (bitsOf t))^[k] ((cyclotomic d).ofBits (bitsOf ξ))) := by
  induction k generalizing ξ with
  | zero => exact (toBits_ofBits_bitsOf (P := cyclotomic d) short).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (length_lookUp _ _ _).le, ofBits_lookUp pos t short]

/-- The hard function with `k` look-ups before the last, for a seed of `6 d` bits that is followed by `n` more. -/
def chainBit (k d n : ℕ) (x : ℕ → F2) : F2 := lastBit d n (skip (6 * d) x) <|
  (cyclotomic (3 * d)).toBits ((evaluate (cyclotomic (3 * d)) n (skip (6 * d) x))^[k] ((cyclotomic (3 * d)).ofBits x))

/-- The two descriptions agree. -/
theorem hardFunction_eq (x : List F2) :
    hardFunction x = chainBit 63 (3 ^ Nat.log 9 x.length) (x.length - 6 * 3 ^ Nat.log 9 x.length) (bitsOf x) := by
  unfold hardFunction chainBit
  have pos : 0 < 3 ^ Nat.log 9 x.length := by positivity
  generalize 3 ^ Nat.log 9 x.length = d at pos
  generalize 63 = k
  have seed : (cyclotomic (3 * d)).ofBits (bitsOf (x.take (6 * d))) = (cyclotomic (3 * d)).ofBits (bitsOf x) :=
    (show 2 * (3 * d) = 6 * d by omega) ▸ ofBits_take (cyclotomic (3 * d)) x
  rw [← seed, ← bitsOf_drop, ← List.length_drop,
    ← ofBits_iterate_lookUp (by omega) _ k ((List.length_take_le _ _).trans (by omega)), lastBit, ← ofBits_take (cyclotomic d),
    ← ofBits_lookUp pos _ (List.length_take_le (cyclotomic d).degree _),
    toBits_ofBits_bitsOf (P := cyclotomic d) (length_lookUp _ _ _).le]
  rfl

end ConcreteGap.HardFunction
