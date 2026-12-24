import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen
/-!
# Revealing independent sets one by one

The probability that the sets are disjoint is the mean of `a₁ a₂ ⋯` in the greedy process, and Jensen's inequality bounds this by
the exponential of `∑ E ln a_i`. We apply the identity and the inequality together, one step at a time. In that form they also
allow an event to be avoided in each step, as Theorem 6.3 requires.
-/
noncomputable section
open Finset Function Real

namespace MirrorTheory
variable {Ω X : Type} [DecidableEq Ω]

/-- Jensen's inequality on an event. -/
theorem pr_mul_exp_le (ν : Law X) (A : X → Prop) [DecidablePred A] (f : X → ℝ) :
    ν.pr A * exp ((ν.cond A).ex f) ≤ ν.ex fun x => if A x then exp (f x) else 0 :=
  (mul_le_mul_of_nonneg_left (Law.jensen_exp _ f) (ν.pr_nonneg A)).trans_eq (ν.pr_mul_ex_cond A _)

/-- Give the covered set `U` the value `Φ j U` before step `j`, and a failed run the value zero. If step `j` keeps a
fraction `c j` of the value on average, and a complete run has value one, then the run succeeds with probability at least
`Φ 0 ∅ * ∏ c j`. -/
theorem le_pr_success {k : ℕ} (ν : Fin k → Law X) (B : Fin k → X → Finset Ω) (E : Fin k → (Fin k → X) → Prop)
    [∀ j ω, Decidable (E j ω)] (adapted : ∀ j, DependsOn (E j) (Set.Iic j))
    {Possible : ℕ → Finset Ω → Prop} (start : Possible 0 ∅)
    (next : ∀ (j : Fin k) U, Possible j U → ∀ x ∈ (ν j).support, Disjoint (B j x) U → Possible (j + 1) (U ∪ B j x))
    (Φ : ℕ → Finset Ω → ℝ) (finish : ∀ U, Φ k U = 1) (c : Fin k → ℝ) (nonneg : ∀ j, 0 ≤ c j)
    (step : ∀ (j : Fin k) ω U, Possible j U →
      c j * Φ j U ≤ (ν j).ex fun x => if Disjoint (B j x) U ∧ ¬E j (update ω j x) then Φ (j + 1) (U ∪ B j x) else 0) :
    Φ 0 ∅ * ∏ j, c j ≤ (Law.pi ν).pr fun ω => (Pairwise fun i j => Disjoint (B i (ω i)) (B j (ω j))) ∧ ∀ j, ¬E j ω := by
  let before (t : ℕ) : Finset (Fin k) := {j | j < t}
  have mem_before {t} {j : Fin k} : j ∈ before t ↔ j < t := by simp [before]
  have before_succ (j : Fin k) : before (j + 1) = insert j (before j) := by
    ext i; rw [mem_insert, mem_before, mem_before, Fin.ext_iff]; omega
  let covered (t : ℕ) (ω : Fin k → X) : Finset Ω := (before t).biUnion fun j => B j (ω j)
  let Fits (ω : Fin k → X) (j : Fin k) : Prop := Disjoint (B j (ω j)) (covered j ω) ∧ ¬E j ω
  have covered_succ (j : Fin k) (ω) : covered (j + 1) ω = covered j ω ∪ B j (ω j) := by
    simp only [covered, before_succ, biUnion_insert, union_comm]
  have covered_update {i j : Fin k} (h : i ≤ j) (ω x) : covered i (update ω j x) = covered i ω :=
    biUnion_congr rfl fun t ht => by rw [update_of_ne (by have := mem_before.1 ht; omega)]
  have fits_update (j : Fin k) (ω x) : (∀ i ∈ before j, Fits (update ω j x) i) ↔ ∀ i ∈ before j, Fits ω i :=
    forall₂_congr fun i hi => by
      have h : i < j := mem_before.1 hi
      simp only [Fits, covered_update h.le, update_of_ne h.ne, adapted i fun t ht => update_of_ne (lt_of_le_of_lt ht h).ne x ω]
  have possible (ω) (hω : ω ∈ (Law.pi ν).support) (t) (ht : t ≤ k) (fits : ∀ i ∈ before t, Fits ω i) :
      Possible t (covered t ω) := by
    induction t with
    | zero => simpa [covered, before] using start
    | succ t ih =>
      rw [before_succ ⟨t, ht⟩, forall_mem_insert] at fits
      rw [covered_succ ⟨t, ht⟩]
      exact next ⟨t, ht⟩ _ (ih (by omega) fits.2) _ (Law.mem_support_pi.1 hω _) fits.1.1
  let value (t : ℕ) : ℝ := (Law.pi ν).ex fun ω => if ∀ i ∈ before t, Fits ω i then Φ t (covered t ω) else 0
  have keeps (j : Fin k) : c j * value j ≤ value (j + 1) := by
    refine (Law.ex_const_mul _ _ _).ge.trans ((Law.ex_mono_support _ fun ω hω => ?_).trans (Law.ex_pi_update ν j _).ge)
    simp only [before_succ, forall_mem_insert, fits_update]
    by_cases fits : ∀ i ∈ before j, Fits ω i
    · simp only [eq_true fits, and_true, ite_true]
      simpa only [Fits, covered_succ, covered_update le_rfl, update_self] using step j ω _ (possible ω hω j j.2.le fits)
    · simp [eq_false fits]
  have so_far (t : ℕ) (ht : t ≤ k) : Φ 0 ∅ * ∏ j ∈ before t, c j ≤ value t := by
    induction t with
    | zero => simp [value, covered, before]
    | succ t ih =>
      rw [before_succ ⟨t, ht⟩, prod_insert (by simp [mem_before]), mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (nonneg _)).trans (keeps ⟨t, ht⟩)
  have all : before k = univ := eq_univ_of_forall fun j => mem_before.2 j.2
  refine (all ▸ so_far k le_rfl).trans ?_
  simp only [value, finish, ← Law.pr_eq, all, mem_univ, forall_const]
  refine Law.pr_mono _ fun ω fits => ⟨fun i j ne => ?_, fun j => (fits j).2⟩
  have earlier {i j : Fin k} (h : j < i) : Disjoint (B i (ω i)) (B j (ω j)) :=
    (disjoint_biUnion_right _ _ _).1 (fits i).1 j (mem_before.2 h)
  exact ne.lt_or_gt.elim (fun h => (earlier h).symm) earlier

end MirrorTheory
