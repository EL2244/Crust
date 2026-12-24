import AndGates.Definitions
import Shared.Complexity.PolyTime.Search.Field

/-!
# Polynomials over 𝔽₂ as data

A polynomial is written as the list of its coefficients.

Here and in the rest of this folder we use the shared library's calculus of polynomial time. In it, `PTime e f` says
that a Turing machine computes `f a` in polynomial time from the code `e a` of a parameter `a`, and `ext e β` adds one more
argument, of type `β a`.
-/

noncomputable section

namespace AndGates.Shoup

open Complexity Polynomial

theorem monic_of_ne_zero {f : 𝔽₂[X]} (h : f ≠ 0) : f.Monic := F2.eq_one_of_ne_zero (leadingCoeff_ne_zero.2 h)

/-- The coefficients, lowest first. -/
def coefficients (f : 𝔽₂[X]) : List 𝔽₂ := (List.range (f.natDegree + 1)).map f.coeff

theorem coeff_eq_getD (f : 𝔽₂[X]) (i : ℕ) : f.coeff i = (coefficients f).getD i 0 := by
  by_cases h : i < f.natDegree + 1
  · simp [coefficients, h]
  · simp [coefficients, h, coeff_eq_zero_of_natDegree_lt (not_lt.1 h)]

scoped instance : Coded 𝔽₂[X] :=
  .comap coefficients fun f g h => Polynomial.ext fun i => by rw [coeff_eq_getD, h, ← coeff_eq_getD]

variable {α : Type} {e : α → Tree} {f : α → 𝔽₂[X]} {n : α → ℕ}

theorem ptime_coefficients_iff : (PTime e fun a => coefficients (f a)) ↔ PTime e f := Iff.rfl

@[ptime] theorem ptime_coeff (hf : PTime e f) (hn : PTime e n) : PTime e fun a => (f a).coeff (n a) :=
  ((ptime_coefficients_iff.2 hf).getD hn (.const 0)).congr fun _ => coeff_eq_getD ..

@[ptime] theorem ptime_natDegree (hf : PTime e f) : PTime e fun a => (f a).natDegree :=
  have := (ptime_coefficients_iff.2 hf).length
  PTime.congr (f := fun a => (coefficients (f a)).length - 1) (by polytime) fun a => by simp [coefficients]

/-- A polynomial is computed if its coefficients and a bound on its degree are. -/
theorem ptime_of_coeff (hn : PTime e n) (degree : ∀ a, (f a).natDegree ≤ n a)
    (hf : PTime (ext e fun _ => ℕ) fun p => (f p.1).coeff p.2) : PTime e f := by
  have : PTime e fun a => (f a).natDegree := by
    refine PTime.congr (f := fun a => {i ∈ Finset.range (n a + 1) | (f a).coeff i ≠ 0}.sup fun i => i) (by polytime)
      fun a => le_antisymm ?_ (Finset.sup_le fun i hi => le_natDegree_of_ne_zero (Finset.mem_filter.1 hi).2)
    obtain zero | ne := eq_or_ne (f a) 0
    · simp [zero]
    · exact Finset.le_sup (f := fun i => i) (by simp [ne, Nat.lt_succ_of_le (degree a)])
  exact ptime_coefficients_iff.1 (PTime.map (by polytime) hf)

@[ptime] theorem ptime_monicWith {c : ∀ a, Vec (n a)} (hc : PTime e c) : PTime e fun a => monicWith (c a) := by
  have hn := PTime.of_listed_fin hc.listed
  refine ptime_of_coeff hn (fun a => natDegree_le_of_degree_le (degree_monicWith _).le) ?_
  simp only [monicWith, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  polytime

@[ptime] theorem ptime_X_pow_sub_one (hn : PTime e n) : PTime e fun a => (X ^ n a - 1 : 𝔽₂[X]) := by
  refine ptime_of_coeff hn (fun a => (natDegree_sub_le ..).trans (by simp)) ?_
  simp only [coeff_sub, coeff_X_pow, coeff_one]
  polytime

@[ptime] theorem ptime_comp_X_pow (hf : PTime e f) (hn : PTime e n) : PTime e fun a => (f a).comp (X ^ n a) := by
  refine ptime_of_coeff (n := fun a => (f a).natDegree * n a) (by polytime) (fun a => by simp [natDegree_comp]) ?_
  simp only [comp_eq_aeval, aeval_eq_sum_range, finsetSum_coeff, coeff_smul, ← pow_mul, coeff_X_pow, smul_eq_mul]
  polytime

/-- Polynomials of bounded degree have short codes. -/
theorem bounded_of_natDegree_le {P : α → 𝔽₂[X] → Prop} (hn : PTime e n) (degree : ∀ a f, P a f → f.natDegree ≤ n a) :
    Bounded e fun a => {f // P a f} :=
  ((Bounded.const 𝔽₂).list hn.succ.pbound).of_codes
    (fun a f => ⟨coefficients f.1, by simpa [coefficients] using degree a f.1 f.2⟩) fun _ _ => rfl

end AndGates.Shoup
