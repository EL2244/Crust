import BranchingTimeSpace.Definitions
import Shared.Complexity.Math.F2
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# Arithmetic of binary polynomials in polynomial time

A polynomial is written as the list of its coefficients. To compute one, it is enough to compute a bound on its degree and
each coefficient. The tagged rules, here and in the other files of this folder, extend the shared library's tactic
`polytime`; `PTime e f` says that `f a` is computed in polynomial time from the code `e a`.
-/

noncomputable section

namespace BranchingTimeSpace.Shoup

open Complexity Polynomial Finset

/-- Polynomials over `𝔽₂`. -/
abbrev Poly := Polynomial Bit

theorem monic_of_ne_zero {f : Poly} (hf : f ≠ 0) : f.Monic := F2.eq_one_of_ne_zero (leadingCoeff_ne_zero.2 hf)

theorem length_coeffList_le_iff (f : Poly) (n : ℕ) : f.coeffList.length ≤ n ↔ ∀ k, n ≤ k → f.coeff k = 0 := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · rw [← degree_lt_iff_coeff_zero, ← natDegree_lt_iff_degree_lt hf, length_coeffList_eq_ite, ite_eq_right hf, Nat.add_one_le_iff]

theorem getD_coeffList (f : Poly) (k : ℕ) : f.coeffList.reverse.getD k 0 = f.coeff k := by
  obtain lt | le := lt_or_ge k f.coeffList.length
  · rw [length_coeffList_eq_withBotSucc_degree] at lt
    simp [coeffList, lt]
  · rw [List.getD_eq_default _ _ (List.length_reverse.trans_le le), (length_coeffList_le_iff f k).1 le k le_rfl]

instance : Coded Poly := ⟨fun f => enc f.coeffList, fun f g h => Polynomial.ext fun k => by
  rw [← getD_coeffList, enc_injective h, getD_coeffList]⟩

variable {α : Type} {e : α → Complexity.Tree} {f g : α → Poly} {n : α → ℕ}

theorem ptime_coeffList : PTime e (fun a => (f a).coeffList) ↔ PTime e f := Iff.rfl

@[ptime] theorem ptime_natDegree (hf : PTime e f) : PTime e fun a => (f a).natDegree :=
  (ptime_coeffList.2 hf).length.pred.congr fun a => by by_cases h : f a = 0 <;> simp [h]

@[ptime] theorem ptime_coeff (hf : PTime e f) (hn : PTime e n) : PTime e fun a => (f a).coeff (n a) :=
  ((ptime_coeffList.2 hf).reverse.getD hn (.const 0)).congr fun _ => (getD_coeffList ..).symm

/-- A polynomial is computed from its coefficients and a bound on its degree. -/
theorem ptime_of_coeff (hn : PTime e n) (le : ∀ a, (f a).natDegree ≤ n a) (c : α → ℕ → Bit)
    (hc : PTime (Complexity.ext e fun _ => ℕ) fun p => c p.1 p.2) (eq : ∀ a k, (f a).coeff k = c a k) : PTime e f := by
  have length (a) : (f a).coeffList.length = (range (n a + 1)).sup fun k => if c a k = 0 then 0 else k + 1 := by
    refine eq_of_forall_ge_iff fun m => ?_
    have beyond := natDegree_le_iff_coeff_eq_zero.1 (le a)
    simp only [length_coeffList_le_iff, Finset.sup_le_iff, mem_range, ← eq]
    grind
  refine ptime_coeffList.1 (PTime.congr
    (f := fun a => (List.range ((range (n a + 1)).sup fun k => if c a k = 0 then 0 else k + 1)).reverse.map fun k => c a k)
    (by polytime) fun a => ?_)
  rw [← length, length_coeffList_eq_withBotSucc_degree, coeffList, _root_.funext (eq a)]

/-- Polynomials of small degree have short codes. -/
theorem smallIf_natDegree_le (hn : PTime e n) : SmallIf e fun a (f : Poly) => f.natDegree ≤ n a :=
  let ⟨b, hb, le⟩ := SmallIf.length_le (e := e) (β := fun _ => Bit) hn.succ.pbound (by polytime)
  ⟨b, hb, fun a f h => le a f.coeffList (by grind [length_coeffList_eq_ite])⟩

@[polytime] theorem ptime_add (hf : PTime e f) (hg : PTime e g) : PTime e fun a => f a + g a :=
  ptime_of_coeff (n := fun a => max (f a).natDegree (g a).natDegree) (by polytime) (fun _ => natDegree_add_le ..)
    (fun a k => (f a).coeff k + (g a).coeff k) (by polytime) fun _ _ => coeff_add ..

@[polytime] theorem ptime_sub (hf : PTime e f) (hg : PTime e g) : PTime e fun a => f a - g a :=
  ptime_of_coeff (n := fun a => max (f a).natDegree (g a).natDegree) (by polytime) (fun _ => natDegree_sub_le ..)
    (fun a k => (f a).coeff k - (g a).coeff k) (by polytime) fun _ _ => coeff_sub ..

@[polytime] theorem ptime_mul (hf : PTime e f) (hg : PTime e g) : PTime e fun a => f a * g a :=
  ptime_of_coeff (n := fun a => (f a).natDegree + (g a).natDegree) (by polytime) (fun _ => natDegree_mul_le)
    (fun a k => ∑ i ∈ range (k + 1), (f a).coeff i * (g a).coeff (k - i)) (by polytime) fun _ _ => by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Powers, with the exponent in unary. -/
@[polytime] theorem ptime_pow (hf : PTime e f) (hn : PTime e n) : PTime e fun a => f a ^ n a :=
  PTime.recursion (σ := fun a i => f a ^ i) (fun a _ g => g * f a) (fun _ _ => pow_succ ..)
    (smallIf_natDegree_le (hn.mulNat (ptime_natDegree hf)))
    (fun _ _ hi => natDegree_pow_le.trans (Nat.mul_le_mul_right _ hi)) hn
    ((PTime.const (1 : Poly)).congr fun _ => pow_zero _) (by polytime)

@[ptime] theorem ptime_comp (hf : PTime e f) (hg : PTime e g) : PTime e fun a => (f a).comp (g a) :=
  ptime_of_coeff (n := fun a => (f a).natDegree * (g a).natDegree) (by polytime) (fun _ => natDegree_comp_le)
    (fun a k => ∑ i ∈ range ((f a).natDegree + 1), (f a).coeff i * (g a ^ i).coeff k) (by polytime) fun _ _ => by
      simp [comp_eq_aeval, aeval_eq_sum_range, finsetSum_coeff]

@[ptime] theorem pdec_degree_lt (hf : PTime e f) (hg : PTime e g) : PDec e fun a => (f a).degree < (g a).degree := by
  refine PDec.congr (p := fun a => g a ≠ 0 ∧ (f a = 0 ∨ (f a).natDegree < (g a).natDegree)) (by polytime) fun a => ?_
  by_cases zero : g a = 0
  · simp [zero]
  · by_cases zero' : f a = 0
    · simp [zero, zero', bot_lt_iff_ne_bot]
    · simp [zero, zero', natDegree_lt_natDegree_iff zero']

@[polytime] theorem ptime_ofFn {c : ∀ a, Fin (n a) → Bit} (hn : PTime e n) (hc : PTime e c) :
    PTime e fun a => ofFn (n a) (c a) :=
  ptime_of_coeff hn (fun _ => natDegree_le_of_degree_le (ofFn_degree_lt _).le) (fun a k => ∑ i, if i.val = k then c a i else 0)
    (by polytime) fun _ _ => by simp only [ofFn_eq_sum_monomial, finsetSum_coeff, coeff_monomial]

end BranchingTimeSpace.Shoup
