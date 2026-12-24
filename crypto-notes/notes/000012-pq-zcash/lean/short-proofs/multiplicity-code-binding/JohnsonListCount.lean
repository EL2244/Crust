import Mathlib
/-! Tuples of fractions that fit a word: distinct tuples share few points, as a Johnson count needs. -/
open Finset Polynomial
namespace FractionTupleList

variable {B ι ω : Type*} [Field B] [Fintype ι] [DecidableEq ι]

lemma roots_le (x : ι → B) (hx : Function.Injective x) (p : B[X]) (hp : p ≠ 0) (S : Finset ι)
    (h : ∀ q ∈ S, p.eval (x q) = 0) : #S ≤ p.natDegree := by
  classical
  rw [← card_image_of_injective S hx]
  apply card_le_degree_of_subset_roots
  intro y hy
  simp only [mem_val, mem_image] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  exact (mem_roots hp).2 (h q hq)

/-- The tuple φ of rational functions has a representative P_i/D (not necessarily reduced),
deg D ≤ r, deg P_i < k+r, with D U_i = P_i at every point of S (points where
D vanishes are allowed). U q i = entry of row i in column q. -/
def Fits (x : ι → B) (U : ι → ω → B) (k r : ℕ) (φ : ω → RatFunc B) (S : Finset ι) : Prop :=
  ∃ (D : B[X]) (P : ω → B[X]), D ≠ 0 ∧ D.natDegree ≤ r ∧ (∀ i, (P i).degree < (k + r : ℕ)) ∧
    (∀ i, φ i = algebraMap _ _ (P i) / algebraMap _ _ D) ∧
    ∀ q ∈ S, ∀ i, D.eval (x q) * U q i = (P i).eval (x q)

/-- **Two distinct fraction tuples share fewer than k+2r points.** -/
theorem agree_lt {x : ι → B} (hx : Function.Injective x) {U : ι → ω → B} {k r : ℕ}
    {φ φ' : ω → RatFunc B} {S S' : Finset ι} (h : Fits x U k r φ S) (h' : Fits x U k r φ' S')
    (hne : φ ≠ φ') : #(S ∩ S') < k + 2 * r := by
  obtain ⟨D, P, hD, hDr, hP, hφ, hS⟩ := h
  obtain ⟨D', P', hD', hDr', hP', hφ', hS'⟩ := h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hz : P i * D' - P' i * D ≠ 0 := by
    intro h0
    apply hi
    rw [hφ, hφ', div_eq_div_iff (RatFunc.algebraMap_ne_zero hD) (RatFunc.algebraMap_ne_zero hD'),
      ← map_mul, ← map_mul, sub_eq_zero.1 h0]
  have aux : ∀ (p d : B[X]), p.degree < (k + r : ℕ) → d.natDegree ≤ r →
      (p * d).degree < (k + 2 * r : ℕ) := by
    intro p d hp hd
    by_cases h0 : p * d = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · have hp0 := left_ne_zero_of_mul h0
      rw [← natDegree_lt_iff_degree_lt hp0] at hp
      rw [← natDegree_lt_iff_degree_lt h0]
      have := natDegree_mul_le (p := p) (q := d)
      omega
  have hdeg : (P i * D' - P' i * D).natDegree < k + 2 * r := by
    rw [natDegree_lt_iff_degree_lt hz]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (aux _ _ (hP i) hDr') (aux _ _ (hP' i) hDr))
  refine lt_of_le_of_lt (roots_le x hx _ hz _ ?_) hdeg
  intro q hq
  rw [mem_inter] at hq
  rw [eval_sub, eval_mul, eval_mul, ← hS q hq.1 i, ← hS' q hq.2 i]; ring

/-- **A fitting set names the tuple**: a set of ≥ k+2r points fits at most one tuple. -/
theorem names {x : ι → B} (hx : Function.Injective x) {U : ι → ω → B} {k r : ℕ}
    {φ φ' : ω → RatFunc B} {S : Finset ι} (hS : k + 2 * r ≤ #S) (h : Fits x U k r φ S)
    (h' : Fits x U k r φ' S) : φ = φ' := by
  by_contra hne
  have := agree_lt hx h h' hne
  rw [inter_self] at this; omega

/-- non-vacuity and tightness of agree_lt (k=1, r=1: k+2r-1 = 2 common points): X and 1/X on
x = 1, -1. -/
example : let x : Fin 2 → ℚ := ![1, -1]
    Fits x (fun q (_ : Unit) => x q) 1 1 (fun _ => algebraMap ℚ[X] _ X / algebraMap ℚ[X] _ 1) univ ∧
    Fits x (fun q (_ : Unit) => x q) 1 1 (fun _ => algebraMap ℚ[X] _ 1 / algebraMap ℚ[X] _ X) univ := by
  intro x
  constructor
  · refine ⟨1, fun _ => X, one_ne_zero, by simp, fun _ => ?_, fun _ => rfl, by simp⟩
    rw [degree_X]; norm_num
  · refine ⟨X, fun _ => 1, X_ne_zero, by simp, fun _ => ?_, fun _ => rfl, ?_⟩
    · rw [degree_one]; norm_num
    · intro q _ _; fin_cases q <;> simp [x]

#print axioms agree_lt
#print axioms names
end FractionTupleList
