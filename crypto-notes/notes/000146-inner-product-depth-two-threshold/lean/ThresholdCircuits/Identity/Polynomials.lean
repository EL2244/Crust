import ThresholdCircuits.Identity.Product

/-!
# The generating polynomial and its symmetry

We substitute variables into the product `F`. In the coefficient of a monomial of degree `m`, only the powers
`y ^ 0, …, y ^ m` occur, and reflecting the square reverses their order.
-/

noncomputable section

namespace ThresholdCircuits.Identity

open Finset
open MvPolynomial (monomial)

/-- There are `n` variables at each point. -/
abbrev Var (n : ℕ) : Type := Point × Fin n

/-- A monomial is given by its exponents. -/
abbrev Monomial (n : ℕ) : Type := Var n →₀ ℕ

/-- Polynomials in these variables, with coefficients in `ℤ[y]`. -/
abbrev Poly (n : ℕ) : Type := MvPolynomial (Var n) (Polynomial ℤ)

variable {S : Type} [CommRing S] {n : ℕ} {A : Point → Prop}

/-- The variable `y`. -/
def Y : Poly n := MvPolynomial.C Polynomial.X

/-- The generating polynomial, with the four points taken in the order `σ`. -/
def generating (n : ℕ) (q : Bool) (σ : Point → Point) : Poly n :=
  F (2 * n + 1) q (fun r i => MvPolynomial.X (σ r, i)) fun r i => Y * MvPolynomial.X (σ r, i)

/-! ## Polynomials at some of the points -/

/-- The monomials that have variables only at the points in `A`. -/
abbrev monomialsAt (A : Point → Prop) : Submodule ℕ (Monomial n) := Finsupp.supported ℕ ℕ {v | A v.1}

/-- The polynomials that have variables only at the points in `A`. -/
abbrev ringAt (A : Point → Prop) : Subring (MvPolynomial (Var n) S) := (MvPolynomial.supported S {v | A v.1}).toSubring

theorem Y_mem : (Y : Poly n) ∈ ringAt A := (MvPolynomial.supported _ _).algebraMap_mem Polynomial.X

theorem X_mem {r : Point} (h : A r) (i : Fin n) : (MvPolynomial.X (r, i) : MvPolynomial (Var n) S) ∈ ringAt A :=
  Algebra.subset_adjoin ⟨(r, i), h, rfl⟩

theorem mem_monomialsAt {f : MvPolynomial (Var n) S} {m : Monomial n} (hf : f ∈ ringAt A) (h : f.coeff m ≠ 0) :
    m ∈ monomialsAt A := fun v hv =>
  MvPolynomial.mem_supported.1 hf <|
    (MvPolynomial.mem_vars_iff_mem_support v).2 ⟨m, MvPolynomial.mem_support_iff.2 h, hv⟩

/-- For polynomials in disjoint variables, a coefficient of the product is a product of coefficients. -/
theorem coeff_mul_disjoint {f g : MvPolynomial (Var n) S} {α β : Monomial n} (hf : f ∈ ringAt A)
    (hg : g ∈ ringAt (¬A ·)) (hα : α ∈ monomialsAt A) (hβ : β ∈ monomialsAt (¬A ·)) :
    (f * g).coeff (α + β) = f.coeff α * g.coeff β := by
  rw [MvPolynomial.coeff_mul]
  refine sum_eq_single_of_mem (α, β) (by simp) fun ⟨m, m'⟩ e ne => by_contra fun nonzero => ne ?_
  replace e : m + m' = α + β := by simpa using e
  have hm : m ∈ _ := mem_monomialsAt hf (left_ne_zero_of_mul nonzero)
  have hm' : m' ∈ _ := mem_monomialsAt hg (right_ne_zero_of_mul nonzero)
  rw [Finsupp.mem_supported'] at hα hβ hm hm'
  have same (v) : m v = α v ∧ m' v = β v := by
    have : m v + m' v = α v + β v := congr($e v)
    by_cases hv : A v.1
    · have := hm' v (not_not.2 hv); have := hβ v (not_not.2 hv); omega
    · have := hm v hv; have := hα v hv; omega
  exact Prod.ext (Finsupp.ext fun v => (same v).1) (Finsupp.ext fun v => (same v).2)

/-! ## The symmetry -/

/-- The second polynomial is the first with `y ^ (d - i)` in place of `y ^ i`, in the coefficient of each monomial of
degree `d`. -/
inductive Reversed : Poly n → Poly n → Prop
  | mono (m : Monomial n) (z : ℤ) (i j) :
    i + j = m.degree → Reversed (monomial m (.C z * .X ^ i)) (monomial m (.C z * .X ^ j))
  | add {f g f' g'} : Reversed f g → Reversed f' g' → Reversed (f + f') (g + g')

theorem Reversed.mul {f g f' g' : Poly n} (h : Reversed f g) (h' : Reversed f' g') : Reversed (f * f') (g * g') := by
  induction h with
  | add _ _ i j => rw [add_mul, add_mul]; exact .add i j
  | mono m z i j e =>
    induction h' with
    | add _ _ i j => rw [mul_add, mul_add]; exact .add i j
    | mono m' z' i' j' e' =>
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_mul_mul_comm, mul_mul_mul_comm _ (Polynomial.X ^ j),
        ← map_mul, ← pow_add, ← pow_add]
      exact .mono _ _ _ _ (by rw [map_add]; omega)

theorem Reversed.int (z : ℤ) : Reversed (n := n) (MvPolynomial.C (.C z)) (MvPolynomial.C (.C z)) := by
  have := Reversed.mono (n := n) 0 z 0 0 (by simp)
  rw [pow_zero, mul_one] at this
  exact this

theorem Reversed.neg {f g : Poly n} (h : Reversed f g) : Reversed (-f) (-g) := by
  have e (f : Poly n) : -f = MvPolynomial.C (.C (-1)) * f := by rw [map_neg, map_neg, map_one, map_one]; ring
  rw [e f, e g]
  exact (Reversed.int (-1)).mul h

/-- The pairs of reversed polynomials form a ring. -/
def reversedPairs : Subring (Poly n × Poly n) where
  carrier := {f | Reversed f.1 f.2}
  zero_mem' := by have := Reversed.int (n := n) 0; rw [map_zero, map_zero] at this; exact this
  one_mem' := by have := Reversed.int (n := n) 1; rw [map_one, map_one] at this; exact this
  add_mem' h h' := Reversed.add h h'
  mul_mem' h h' := Reversed.mul h h'
  neg_mem' h := Reversed.neg h

theorem mem_reversedPairs {f g : Poly n} : (f, g) ∈ reversedPairs ↔ Reversed f g := Iff.rfl

theorem Reversed.var (v : Var n) : Reversed (MvPolynomial.X v) (Y * MvPolynomial.X v) ∧
    Reversed (Y * MvPolynomial.X v) (MvPolynomial.X v) := by
  have h₁ := Reversed.mono (Finsupp.single v 1) 1 0 1 (by simp)
  have h₂ := Reversed.mono (Finsupp.single v 1) 1 1 0 (by simp)
  rw [map_one, pow_zero, pow_one, one_mul, one_mul] at h₁ h₂
  rw [Y, MvPolynomial.C_mul_X_eq_monomial]
  exact ⟨h₁, h₂⟩

theorem Reversed.coeff_eq {f g : Poly n} (h : Reversed f g) (m : Monomial n) (j : ℕ) :
    (f.coeff m).coeff j = if j ≤ m.degree then (g.coeff m).coeff (m.degree - j) else 0 := by
  induction h with
  | add _ _ i k => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, i, k]; split_ifs <;> simp
  | mono m' z i k e =>
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases em : m' = m
    · subst em
      simp only [ite_true, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> omega
    · simp [em]

/-- **The symmetry.** -/
theorem coeff_mirror (m : Monomial n) (j : ℕ) : ((generating n true id).coeff m).coeff j =
    if j ≤ m.degree then ((generating n false mirror).coeff m).coeff (m.degree - j) else 0 := by
  let x (r : Point) (i : Fin n) : Poly n := MvPolynomial.X (r, i)
  have pair : F (2 * n + 1) true (fun r i => (x r i, Y * x r i)) (fun r i => (Y * x r i, x r i)) ∈ reversedPairs :=
    F_mem (fun _ _ => (Reversed.var _).1) fun _ _ => (Reversed.var _).2
  rw [F_pair, ← F_mirror Y x] at pair
  exact Reversed.coeff_eq (f := generating n true id) (g := generating n false mirror) (mem_reversedPairs.1 pair) m j

/-- The wire between the points `r` and `s`, as an integer polynomial. -/
def wireBetween (n : ℕ) (r s : Point) : MvPolynomial (Var n) ℤ :=
  wire (fun i => MvPolynomial.X (r, i)) fun i => MvPolynomial.X (s, i)

theorem wireBetween_mem {r s : Point} (h : A r ∧ A s) : wireBetween n r s ∈ ringAt A := wire_mem (X_mem h.1) (X_mem h.2)

/-- **The value at `y = 1`** is the product of the two wires. -/
theorem sum_coeff (m : Monomial n) : ∑ j ∈ range (m.degree + 1), ((generating n true id).coeff m).coeff j =
    (wireBetween n 0 2 * wireBetween n 1 3).coeff m := by
  have : MvPolynomial.map (Polynomial.evalRingHom 1) (generating n true id) =
      wireBetween n 0 2 * wireBetween n 1 3 := by
    simp [generating, map_F, Y, F_self, wireBetween]
  rw [← this, MvPolynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range' (n := m.degree + 1)]
  · simp
  · exact Nat.lt_succ_of_le <| Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
      (coeff_mirror m j).trans (ite_eq_right (by omega))

end ThresholdCircuits.Identity
