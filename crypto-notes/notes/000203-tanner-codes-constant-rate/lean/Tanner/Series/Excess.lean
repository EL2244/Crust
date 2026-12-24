import Shared.Algebra.MvPolynomial.Basic

/-!
# The excess of a polynomial

A polynomial has excess at most `D` in `xᵢ` if each power of `xⱼ` brings with it at most `b i j` powers of `xᵢ`, apart
from `D` free ones. This is a weighted degree in which the other variables have negative weights, so the bounds add
when polynomials are multiplied.
-/

namespace Tanner
open Finset MvPolynomial

variable {F : Type} [Field F] {s : ℕ} {b : Fin s → Fin s → ℕ} {i : Fin s} {D E : ℤ} {p p' : MvPolynomial (Fin s) F}

/-- Every monomial `x ^ m` of `p` has `mᵢ ≤ D + ∑ bᵢⱼ mⱼ`, with the sum over `j ≠ i`. -/
def HasExcess (b : Fin s → Fin s → ℕ) (i : Fin s) (D : ℤ) (p : MvPolynomial (Fin s) F) : Prop :=
  ∀ m ∈ p.support, (m i : ℤ) ≤ D + (∑ j ∈ univ.erase i, b i j * m j : ℕ)

theorem hasExcess_monomial {m : Fin s →₀ ℕ} (h : (m i : ℤ) ≤ D + (∑ j ∈ univ.erase i, b i j * m j : ℕ)) (c : F) :
    HasExcess b i D (monomial m c) := fun _ hm => by
  rwa [mem_singleton.1 (support_monomial_subset hm)]

theorem hasExcess_zero : HasExcess b i D (0 : MvPolynomial (Fin s) F) := by simp [HasExcess]

theorem hasExcess_C (c : F) : HasExcess b i 0 (C c) := hasExcess_monomial (m := 0) (by simp) c

theorem hasExcess_X_self : HasExcess b i 1 (X i : MvPolynomial (Fin s) F) :=
  hasExcess_monomial (by rw [Finsupp.single_eq_same]; omega) 1

theorem hasExcess_X_of_ne {j : Fin s} (h : j ≠ i) : HasExcess b i (-b i j) (X j : MvPolynomial (Fin s) F) :=
  hasExcess_monomial (by simp [Finsupp.single_apply, h]) 1

namespace HasExcess

theorem mono (h : HasExcess b i D p) (hD : D ≤ E) : HasExcess b i E p := fun m hm => by
  have := h m hm
  omega

theorem add (h : HasExcess b i D p) (h' : HasExcess b i D p') : HasExcess b i D (p + p') := fun m hm =>
  (mem_union.1 (support_add hm)).elim (h m) (h' m)

theorem neg (h : HasExcess b i D p) : HasExcess b i D (-p) := by rwa [HasExcess, support_neg]

theorem sub (h : HasExcess b i D p) (h' : HasExcess b i D p') : HasExcess b i D (p - p') :=
  sub_eq_add_neg p p' ▸ h.add h'.neg

theorem sum {ι : Type} {I : Finset ι} {p : ι → MvPolynomial (Fin s) F} (h : ∀ k ∈ I, HasExcess b i D (p k)) :
    HasExcess b i D (∑ k ∈ I, p k) :=
  sum_induction p _ (fun _ _ => add) hasExcess_zero h

theorem mul (h : HasExcess b i D p) (h' : HasExcess b i E p') : HasExcess b i (D + E) (p * p') := fun _ mem => by
  obtain ⟨m, hm, m', hm', rfl⟩ := exists_add_of_mem_support_mul mem
  have := h m hm
  have := h' m' hm'
  simp only [Finsupp.add_apply, Nat.mul_add, sum_add_distrib]
  omega

theorem pow (h : HasExcess b i D p) (n : ℕ) : HasExcess b i (n * D) (p ^ n) := by
  induction n with
  | zero => simpa using hasExcess_C (1 : F)
  | succ n ih => exact pow_succ p n ▸ (ih.mul h).mono (by push_cast; linarith)

end HasExcess

end Tanner
