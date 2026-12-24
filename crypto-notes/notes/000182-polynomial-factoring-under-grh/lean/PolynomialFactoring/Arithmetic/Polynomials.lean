import PolynomialFactoring.Definitions
import PolynomialFactoring.Arithmetic.Effective

/-!
# Computing with polynomials

A polynomial is coded by the list of its coefficients. To compute one it is enough to bound its degree and to compute
each coefficient (`PTime.of_coeff`), and the rules for sums, products and values follow from the schoolbook formulas.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section CoeffList

variable {R : Type} [Semiring R]

theorem getD_reverse_coeffList (f : R[X]) (i : ℕ) : f.coeffList.reverse.getD i 0 = f.coeff i := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  rw [coeffList, withBotSucc_degree_eq_natDegree_add_one ne, List.map_reverse, List.reverse_reverse]
  by_cases h : i < f.natDegree + 1
  · simp [h]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), List.getD_eq_default _ _ (by simpa using h)]

theorem coeffList_injective : Function.Injective (coeffList (R := R)) := fun f g h =>
  Polynomial.ext fun i => by rw [← getD_reverse_coeffList, h, getD_reverse_coeffList]

theorem length_coeffList_sub_one (f : R[X]) : f.coeffList.length - 1 = f.natDegree := by
  classical
  by_cases zero : f = 0 <;> simp [zero]

theorem length_coeffList_le (f : R[X]) : f.coeffList.length ≤ f.natDegree + 1 :=
  Nat.le_add_of_sub_le (length_coeffList_sub_one f).le

instance [Coded R] : Coded R[X] := .comap coeffList coeffList_injective

end CoeffList

variable {α : Type} {e : α → Tree} {R S ι : α → Type} [∀ a, Coded (R a)] [∀ a, CommRing (R a)] [∀ a, Coded (S a)]
  [∀ a, CommRing (S a)] [∀ a, Coded (ι a)] {f g : ∀ a, (R a)[X]} {c : ∀ a, R a} {n : α → ℕ}

/-- Polynomials of polynomial degree have short codes. -/
theorem SmallIf.natDegree_le (hR : Effective e R) (hn : PBound e n) :
    SmallIf e fun a (f : (R a)[X]) => f.natDegree ≤ n a := by
  obtain ⟨b, hb, le⟩ := hR.bounded.list (hn.add (.const 1))
  exact ⟨b, hb, fun a f hf => le a ⟨f.coeffList, (length_coeffList_le f).trans (Nat.succ_le_succ hf)⟩⟩

namespace PTime

@[effective] protected theorem coeffList (hf : PTime e f) : PTime e fun a => (f a).coeffList := hf

@[effective] protected theorem natDegree (hf : PTime e f) : PTime e fun a => (f a).natDegree :=
  .congr (f := fun a => (f a).coeffList.length - 1) (by effective) fun _ => (length_coeffList_sub_one _).symm

@[effective] protected theorem coeff (hR : Effective e R) (hf : PTime e f) (hn : PTime e n) :
    PTime e fun a => (f a).coeff (n a) :=
  .congr (f := fun a => (f a).coeffList.reverse.getD (n a) 0) (by effective) fun _ => (getD_reverse_coeffList ..).symm

@[effective] protected theorem leadingCoeff (hR : Effective e R) (hf : PTime e f) :
    PTime e fun a => (f a).leadingCoeff := PTime.coeff hR hf (PTime.natDegree hf)

/-- A polynomial is computed from a bound on its degree and a formula `c` for its coefficients. -/
theorem of_coeff (hR : Effective e R) (n : α → ℕ) (c : ∀ a, ℕ → R a) (le : ∀ a, (f a).natDegree ≤ n a)
    (eq : ∀ a i, (f a).coeff i = c a i) (hn : PTime e n := by effective)
    (hc : PTime (ext e fun _ => ℕ) fun p => c p.1 p.2 := by effective) : PTime e f := by
  classical
  have length : PTime e fun a => (f a).degree.succ := by
    refine .congr (f := fun a => (Finset.range (n a + 1)).sup fun i => if c a i = 0 then 0 else i + 1) (by effective)
      fun a => ?_
    by_cases zero : f a = 0
    · simp [← eq, zero, Finset.sup_const]
    rw [withBotSucc_degree_eq_natDegree_add_one zero]
    refine le_antisymm (Finset.le_sup_of_le (Finset.mem_range_succ_iff.2 (le a)) (by simp [← eq, zero]))
      (Finset.sup_le fun i _ => ?_)
    split_ifs with h
    exacts [Nat.zero_le _, Nat.succ_le_succ (le_natDegree_of_ne_zero (eq a i ▸ h))]
  refine Complexity.PTime.congr (g := fun a => (f a).coeffList) (length.range.reverse.map hc) fun a => ?_
  exact List.map_congr_left fun i _ => eq a i

@[effective] protected theorem C (hR : Effective e R) (hc : PTime e c) : PTime e fun a => C (c a) :=
  of_coeff hR (fun _ => 0) (fun a i => if i = 0 then c a else 0) (fun _ => (natDegree_C _).le) fun _ _ => coeff_C

@[effective] protected theorem X (hR : Effective e R) : PTime e fun a => (X : (R a)[X]) :=
  of_coeff hR (fun _ => 1) (fun _ i => if 1 = i then 1 else 0) (fun _ => natDegree_X_le) fun _ _ => coeff_X

@[effective] theorem zeroPolynomial (hR : Effective e R) : PTime e fun a => (0 : (R a)[X]) :=
  (PTime.C hR hR.add.zero).congr fun _ => C_0.symm

@[effective] theorem onePolynomial (hR : Effective e R) : PTime e fun a => (1 : (R a)[X]) :=
  (PTime.C hR hR.mul.one).congr fun _ => C_1.symm

@[effective] theorem addPolynomial (hR : Effective e R) (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => f a + g a :=
  of_coeff hR (fun a => max (f a).natDegree (g a).natDegree) (fun a i => (f a).coeff i + (g a).coeff i)
    (fun _ => natDegree_add_le ..) fun _ _ => coeff_add ..

@[effective] theorem negPolynomial (hR : Effective e R) (hf : PTime e f) : PTime e fun a => -f a :=
  of_coeff hR (fun a => (f a).natDegree) (fun a i => -(f a).coeff i) (fun _ => (natDegree_neg _).le)
    fun _ _ => coeff_neg ..

@[effective] theorem subPolynomial (hR : Effective e R) (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => f a - g a := (addPolynomial hR hf (negPolynomial hR hg)).congr fun _ => sub_eq_add_neg ..

@[effective] theorem mulPolynomial (hR : Effective e R) (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => f a * g a :=
  of_coeff hR (fun a => (f a).natDegree + (g a).natDegree)
    (fun a i => ∑ j ∈ Finset.range (i + 1), (f a).coeff j * (g a).coeff (i - j)) (fun _ => natDegree_mul_le)
    fun _ _ => by rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

@[effective] protected theorem derivative (hR : Effective e R) (hf : PTime e f) : PTime e fun a => derivative (f a) :=
  of_coeff hR (fun a => (f a).natDegree - 1) (fun a i => (f a).coeff (i + 1) * (i + 1))
    (fun _ => natDegree_derivative_le _) fun _ _ => coeff_derivative ..

section Lists

variable {l : ∀ a, List (R a)[X]} {s : ∀ a, Finset (ι a)} {F : ∀ a, ι a → (R a)[X]}

/-- Combining a list of polynomials by an operation that at most adds their degrees. -/
theorem foldPolynomials (hR : Effective e R) {op : ∀ a, (R a)[X] → (R a)[X] → (R a)[X]}
    (le : ∀ a x y, (op a x y).natDegree ≤ x.natDegree + y.natDegree) (hl : PTime e l) (hf : PTime e f)
    (hop : PTime (ext (ext e fun a => (R a)[X]) fun p => (R p.1)[X]) fun p => op p.1.1 p.1.2 p.2) :
    PTime e fun a => (l a).foldl (op a) (f a) := by
  have bound : PTime e fun a => (f a).natDegree + (l a).length * ((l a).map fun x => x.natDegree).sum := by effective
  refine .foldl_of_invariant (fun a i y => y.natDegree ≤ (f a).natDegree + i * ((l a).map natDegree).sum)
    ((SmallIf.natDegree_le hR bound.pbound).mono fun a y ⟨i, hi, hy⟩ => hy.trans (by gcongr)) (by simp)
    (fun a i y x hx hy => (le a y x).trans ?_) hl hf hop
  have := List.single_le_sum (l := (l a).map natDegree) (by simp) _ (List.mem_map_of_mem hx)
  rw [Nat.succ_mul]
  omega

@[effective] theorem listSumPolynomial (hR : Effective e R) (hl : PTime e l) : PTime e fun a => (l a).sum :=
  (foldPolynomials hR (op := fun _ x y => x + y) (fun _ _ _ => (natDegree_add_le ..).trans (by omega)) hl
    (zeroPolynomial hR) (by effective)).congr fun _ => List.sum_eq_foldl

@[effective] theorem listProdPolynomial (hR : Effective e R) (hl : PTime e l) : PTime e fun a => (l a).prod :=
  (foldPolynomials hR (op := fun _ x y => x * y) (fun _ _ _ => natDegree_mul_le) hl (onePolynomial hR)
    (by effective)).congr fun _ => List.prod_eq_foldl

@[effective] theorem sumPolynomial (hR : Effective e R) (hs : PTime e s) (hF : PTime (ext e ι) fun p => F p.1 p.2) :
    PTime e fun a => ∑ i ∈ s a, F a i :=
  (listSumPolynomial hR (hs.sorted.map hF)).congr fun _ => (sum_map_sorted ..).symm

@[effective] theorem prodPolynomial (hR : Effective e R) (hs : PTime e s) (hF : PTime (ext e ι) fun p => F p.1 p.2) :
    PTime e fun a => ∏ i ∈ s a, F a i :=
  (listProdPolynomial hR (hs.sorted.map hF)).congr fun _ => (prod_map_sorted ..).symm

end Lists

@[effective] theorem powPolynomial (hR : Effective e R) (hf : PTime e f) (hn : PTime e n) :
    PTime e fun a => f a ^ n a := (listProdPolynomial hR (hn.replicate hf)).congr fun _ => (List.prod_replicate ..).symm

@[effective] protected theorem eval (hR : Effective e R) (hf : PTime e f) (hc : PTime e c) :
    PTime e fun a => (f a).eval (c a) := by
  simp only [eval_eq_sum_range]
  effective

@[effective] theorem compPolynomial (hR : Effective e R) (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => (f a).comp (g a) := by
  simp only [Polynomial.comp, eval₂_eq_sum_range]
  effective

variable {φ : ∀ a, R a →+* S a}

@[effective] protected theorem eval₂ {x : ∀ a, S a} (hR : Effective e R) (hS : Effective e S)
    (hφ : PTime (ext e R) fun p => φ p.1 p.2) (hf : PTime e f) (hx : PTime e x) :
    PTime e fun a => (f a).eval₂ (φ a) (x a) := by
  simp only [eval₂_eq_sum_range]
  effective

@[effective] theorem mapPolynomial (hR : Effective e R) (hS : Effective e S) (hφ : PTime (ext e R) fun p => φ p.1 p.2)
    (hf : PTime e f) : PTime e fun a => (f a).map (φ a) :=
  of_coeff hS (fun a => (f a).natDegree) (fun a i => φ a ((f a).coeff i)) (fun _ => natDegree_map_le)
    fun _ _ => coeff_map ..

end PTime

end PolynomialFactoring
