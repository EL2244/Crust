import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
open Polynomial Finset
namespace LadderHypertree
variable {K S L : Type*} [Field K]

/-- a block as the value of a vector of polynomials -/
def ev (a : K) (g : S → L → K[X]) : S → L → K := fun s l => (g s l).eval a

/-- Lemma 2: weights that pass the circuit's test force distinct points, and interpolate -/
theorem circuit_form {b : ℕ} (e lam : Fin b → K) (e₀ : K) (h₀ : ∀ r, e r ≠ e₀)
    (h : ∀ j < b, ∑ r, lam r * e r ^ j = e₀ ^ j) :
    Function.Injective e ∧ ∀ f : K[X], f.degree < b → ∑ r, lam r * f.eval (e r) = f.eval e₀ := by
  classical
  have lin : ∀ f : K[X], f.degree < b → ∑ r, lam r * f.eval (e r) = f.eval e₀ := fun f hf => by
    rcases eq_or_ne f 0 with rfl | n
    · simp
    have hn := (natDegree_lt_iff_degree_lt n).2 hf
    simp only [eval_eq_sum_range' hn, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← h j (mem_range.1 hj), mul_sum]
    exact sum_congr rfl fun r _ => by ring
  refine ⟨by_contra fun n => ?_, lin⟩
  have c : (univ.image e).card < b := by
    refine lt_of_le_of_ne (card_image_le.trans (by simp)) fun c => n fun p q => ?_
    exact card_image_iff.1 (c.trans (by simp)) (mem_coe.2 (mem_univ p)) (mem_coe.2 (mem_univ q))
  have := lin (Lagrange.nodal (univ.image e) id) (by rw [Lagrange.degree_nodal]; exact_mod_cast c)
  rw [sum_eq_zero fun r _ => by
    rw [show e r = id (e r) from rfl, Lagrange.eval_nodal_at_node (mem_image_of_mem e (mem_univ r)), mul_zero]] at this
  refine Lagrange.eval_nodal_not_at_node (fun a ha => ?_) this.symm
  obtain ⟨r, _, rfl⟩ := mem_image.1 ha
  exact (h₀ r).symm

/-- why the digits of a layer must be distinct: fewer than b points leave the value at a new point free -/
theorem repeat_frees [DecidableEq K] (b : ℕ) (A : Finset K) (hA : A.card < b) (f : K → K) (c u : K)
    (h : c ∉ A) : ∃ g : K[X], g.degree < b ∧ (∀ a ∈ A, g.eval a = f a) ∧ g.eval c = u := by
  refine ⟨Lagrange.interpolate (insert c A) id (Function.update f c u), ?_, fun a ha => ?_, ?_⟩
  · refine (Lagrange.degree_interpolate_lt _ (Set.injOn_id _)).trans_le ?_
    rw [card_insert_of_notMem h]; exact_mod_cast hA
  · have := Lagrange.eval_interpolate_at_node (v := id) (Function.update f c u) (Set.injOn_id _)
      (mem_insert_of_mem (b := c) ha)
    rw [Function.update_of_ne (by rintro rfl; exact h ha)] at this; exact this
  · have := Lagrange.eval_interpolate_at_node (v := id) (Function.update f c u) (Set.injOn_id _)
      (mem_insert_self c A)
    rw [Function.update_self] at this; exact this

/-- b distinct digits: the same set as the opened b digits, or one of them is unopened -/
theorem same_or_unopened {A : Type*} [DecidableEq A] (b : ℕ) (d e : ℕ → A) (hd : Set.InjOn d (range b)) :
    (range b).image d = (range b).image e ∨ ∃ r < b, ∀ r' < b, e r' ≠ d r := by
  by_cases c : (range b).image d ⊆ (range b).image e
  · exact Or.inl (eq_of_subset_of_card_le c (by rw [card_image_of_injOn hd]; exact card_image_le))
  · obtain ⟨a, h1, h2⟩ := not_subset.1 c
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
    exact Or.inr ⟨r, mem_range.1 hr, fun r' h e => h2 (mem_image.2 ⟨r', mem_range.2 h, e⟩)⟩

#print axioms circuit_form
#print axioms repeat_frees
end LadderHypertree
