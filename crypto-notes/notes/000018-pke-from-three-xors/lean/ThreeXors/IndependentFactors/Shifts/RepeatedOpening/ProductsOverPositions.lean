import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.ExpansionInDescendants

/-! # Products of many factors

The normal form of Section 23.5 multiplies one factor for each index. This file extends three rules from two factors to
many: windows intersect and multidegrees add, terms from pools that do not conflict combine into one term, and
incomparable antichains add up to an antichain. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

variable {ι X : Type} [Fintype X] [DecidableEq X]

/-- In a product of polynomials with constant coefficients, the windows intersect and the multidegrees add (Lemma
23.2(c)). -/
theorem Symbols.prod_mem_span {N Cl : Type} {S : Symbols X N Cl} (s : Finset ι) {f : ι → Poly X N}
    {p : ι → Finset X → Multiset Cl → Prop} (h : ∀ j ∈ s, f j ∈ S.span fun W G t => G = .univ ∧ p j W t) :
    ∏ j ∈ s, f j ∈ S.span fun W G t =>
      G = .univ ∧ ∃ (w : ι → Finset X) (τ : ι → Multiset Cl), (∀ j ∈ s, p j (w j) (τ j)) ∧
        W = s.inf w ∧ t = ∑ j ∈ s, τ j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Symbols.Mon_le_span_of ⟨rfl, fun _ => ∅, fun _ => 0, by simp, rfl, rfl⟩ (Symbols.C_mem_Mon one_mem_Bl)
  | insert j s hj ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hj]
    refine Symbols.mul_mem_span h.1 (ih h.2) ?_
    rintro W _ t _ _ _ ⟨rfl, hp⟩ ⟨rfl, w, τ, hw, rfl, rfl⟩
    have ne (i) (hi : i ∈ s) : i ≠ j := fun e => hj (e ▸ hi)
    refine ⟨by ext; simp, Function.update w j W, Function.update τ j t, ?_, ?_, ?_⟩
    · simpa +contextual [hp, ne] using hw
    · rw [Finset.inf_insert, Function.update_self, Finset.inf_congr rfl fun i hi => Function.update_of_ne (ne i hi) W w]
      rfl
    · rw [Finset.sum_insert hj, Function.update_self,
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne i hi) t τ]

/-- If their pools do not conflict, then an intersection of large windows is large, and the numbers of literals add. -/
theorem Inside.inf {Nd : Type} {C : Codes} {σ : System Nd C X} {own : ι → Lit Nd C → Prop} {c : ℕ} (s : Finset ι)
    {W : ι → Finset X} (h : ∀ j ∈ s, Inside σ (own j) c .univ (W j))
    (apart : Pairwise fun j j' => Apart (own j) (own j')) :
    Inside σ (fun l => ∃ j ∈ s, own j l) (s.card * c) .univ (s.inf W) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, .empty, by simp⟩
  | insert j s hj ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.inf_insert, Finset.card_insert_of_notMem hj]
    refine (h.1.inter (ih h.2) fun l l' hl ⟨i, hi, hl'⟩ =>
      apart (ne_of_mem_of_not_mem hi hj).symm l l' hl hl').mono ?_
      (by rw [add_mul, one_mul, add_comm]) subset_rfl subset_rfl
    rintro l (hl | ⟨i, hi, hl⟩)
    exacts [⟨j, Finset.mem_insert_self .., hl⟩, ⟨i, Finset.mem_insert_of_mem hi, hl⟩]

/-- A sum of antichains is an antichain if classes from different summands are incomparable. -/
theorem antichain_sum {Rc Ty : Type} (s : Finset ι) {t : ι → Multiset (NodeClass Rc Ty)} (h : ∀ j ∈ s, Antichain (t j))
    (e : Pairwise fun j j' => ∀ c ∈ t j, ∀ c' ∈ t j', ¬c.Related c') : Antichain (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hj]
    refine antichain_add.2 ⟨h.1, ih h.2, fun c hc c' hc' => ?_⟩
    obtain ⟨i, hi, hc'⟩ := Multiset.mem_sum.1 hc'
    exact e (ne_of_mem_of_not_mem hi hj).symm c hc c' hc'

/-- If children of two classes are comparable, then so are the classes. -/
theorem NodeClass.Related.of_child {Rc Ty : Type} {c c' : NodeClass Rc Ty} {r r' : Role Ty}
    (h : (c.child r).Related (c'.child r')) : c.Related c' :=
  h.of_below (d := 1) (d' := 1) ⟨rfl, List.prefix_append .., by simp [child]⟩
    ⟨rfl, List.prefix_append .., by simp [child]⟩

end Pke.IndependentFactors
