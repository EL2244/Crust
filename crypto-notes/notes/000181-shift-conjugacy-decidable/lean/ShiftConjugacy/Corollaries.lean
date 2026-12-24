import ShiftConjugacy.Williams
import ShiftConjugacy.Reduction
import ShiftConjugacy.Signs
import ShiftConjugacy.Corollaries.FullShift
/-!
# No missing period, and the test cases

Theorem 1.2 for shifts, from its matrix form in `Reduction`, and Corollary 1.3.
-/
namespace ShiftConjugacy
open Matrix FullShifts
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ} {R : Matrix ι κ ℤ}

/-- Shift equivalent matrices have the same orbit counts, so if one shift is infinite then so is the other. -/
theorem IsEquivalence.infiniteMixing (e : IsEquivalence (toInt A) (toInt B) R) (hA : InfiniteMixing A)
    (hB : Primitive B) : InfiniteMixing B := by
  obtain ⟨q, long⟩ := ((mixing_toInt A).2 hA).eventually_orbits_pos
  rw [e.orbits_eq (nonneg_toInt A) (nonneg_toInt B)] at long
  exact ⟨hB, infinite_of_long_orbits q long⟩

section
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}

theorem Mixing.toIsPrimitive : Mixing A → A.IsPrimitive := fun ⟨nonneg, _, k, two⟩ =>
  ⟨nonneg, k, Periods.length_pos two, fun i j => two_pos.trans_le (two i j)⟩

/-- Between mixing shifts, an isomorphism with a non-negative matrix is an order isomorphism. -/
theorem IsEquivalence.positive_of_nonneg (e : IsEquivalence A B R) (hA : Mixing A) (hB : Mixing B) (hR : Nonneg R) :
    IsPositiveEquivalence A B R := by
  obtain ⟨S, l, e⟩ := e
  obtain ⟨b, hS⟩ := inverse_positive hA.toIsPrimitive hB.toIsPrimitive e ⟨0, by rwa [pow_zero, Matrix.one_mul]⟩
  exact ⟨_, _, by simpa only [pow_zero, Matrix.one_mul] using e.delay 0 b, hR, hS⟩

/-- One of ±φ is an order isomorphism. So for mixing shifts, a shift equivalence over ℤ gives one over ℕ. -/
theorem IsEquivalence.exists_positive (e : IsEquivalence A B R) (hA : Mixing A) (hB : Mixing B) :
    ∃ R', IsPositiveEquivalence A B R' := by
  obtain ⟨a, pos⟩ | ⟨a, neg⟩ := Signs.positive_or_negative hA.toIsPrimitive hB.toIsPrimitive e
  · exact ⟨_, ((IsEquivalence.pow A a).trans e).positive_of_nonneg hA hB pos⟩
  · obtain ⟨_, _, e⟩ := e
    exact ⟨_, ((IsEquivalence.pow A a).trans ⟨_, _, Signs.neg_equivalence e⟩).positive_of_nonneg hA hB neg⟩

end

/-- **Theorem 1.2**, for a shift equivalence whose matrices may have entries of either sign. -/
theorem conjugate_of_all_periods (hA : Primitive A) (hB : Primitive B) (e : IsEquivalence (toInt A) (toInt B) R)
    (periods : ∀ k, 2 ≤ k → ∃ x ∈ edgeShift A, leastPeriod x = k) : Conjugate (edgeShift A) (edgeShift B) := by
  have present (k) (hk : 2 ≤ k) : 0 < orbitCount A k := (orbitCount_pos A (by omega)).2 (periods k hk)
  have infinite : InfiniteMixing A := ⟨hA, infinite_of_long_orbits 2 present⟩
  have mixingA := (mixing_toInt A).2 infinite
  have mixingB := (mixing_toInt B).2 (e.infiniteMixing infinite hB)
  obtain ⟨R, positive⟩ := e.exists_positive mixingA mixingB
  obtain ⟨_, steps⟩ := realizable_of_all_periods mixingA mixingB positive present
  exact conjugate_iff_steps.2 ⟨_, steps⟩

/-! ## Full shifts -/

theorem det_presentation (A : Matrix ι ι ℕ) : (presentation A).det = (toInt A).charpolyRev := by
  simp [presentation, charpolyRev, toInt, Function.comp_def]

/-- The orbit counts and the determinant determine each other, as in equation (3.1). Here both are compared with the
traces of the powers. -/
theorem orbitCount_eq_iff_det_eq : orbitCount A = orbitCount B ↔ (presentation A).det = (presentation B).det := by
  rw [det_presentation, det_presentation, Periods.charpolyRev_eq_iff_traces, ← orbits_toInt, ← orbits_toInt,
    orbits_eq_iff_traces (nonneg_toInt A) (nonneg_toInt B)]

/-- **A shift with d^k points of each period k is conjugate to the full shift.** Its essential part is primitive and
shift equivalent to one vertex with d loops. -/
theorem conjugate_fullShift {d : ℕ} (hd : 2 ≤ d) (traces : ∀ k, 0 < k → (toInt A ^ k).trace = (d : ℤ) ^ k) :
    Conjugate (edgeShift A) (Set.univ : Set (ℤ → Fin d)) := by
  classical
  obtain ⟨_, steps⟩ := conjugate_iff_steps.1 (conjugate_essential A)
  obtain ⟨primitive, _, e⟩ := equivalent_rose (show 0 < d by omega)
    (fun k hk => (steps.isEquivalence.trace_eq hk).symm.trans (traces k hk))
    (fun v => let ⟨w, edge, hw⟩ := v.2.succ; ⟨⟨w, hw⟩, edge⟩)
    (fun v => let ⟨u, edge, hu⟩ := v.2.pred; ⟨⟨u, hu⟩, edge⟩)
  have rose_primitive : Primitive (rose d) :=
    primitive_iff.2 ⟨1, le_rfl, fun _ _ => by rw [pow_one]; exact two_pos.trans_le hd⟩
  have conjugate := conjugate_of_all_periods rose_primitive primitive e.isEquivalence (rose_periods hd)
  exact ((conjugate_essential A).trans conjugate.symm).trans (conjugate_rose d)

/-! ## Positive matrices, and matrices of size 2 -/

/-- A primitive matrix with a finite shift is (1), or has size 0. -/
theorem Primitive.eq_one (hA : Primitive A) (finite : ¬ InfiniteMixing A) : A = 1 := by
  obtain ⟨k, hk, pos⟩ := primitive_iff.1 hA
  rw [← mixing_toInt] at finite
  ext i j
  obtain _ | _ := subsingleton_or_nontrivial ι
  · obtain rfl := Subsingleton.elim i j
    have small : ¬ 2 ≤ A i i := fun two => finite ⟨nonneg_toInt A, ⟨i⟩, 1, fun u v => by
      rw [pow_one, Subsingleton.elim u i, Subsingleton.elim v i]; exact Int.ofNat_le.2 two⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have loop := pos i i
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_subsingleton _ i] at loop
    have := Nat.pos_of_mul_pos_left loop
    rw [one_apply_eq]; omega
  · exact absurd hA.mixing finite

/-- Williams' conjecture holds for A if it has all periods whenever its shift is infinite. -/
theorem conjugate_of_periods_if_infinite (hA : Primitive A) (hB : Primitive B)
    (e : IsPositiveEquivalence (toInt A) (toInt B) R)
    (periods : (edgeShift A).Infinite → ∀ k, 2 ≤ k → ∃ x ∈ edgeShift A, leastPeriod x = k) :
    Conjugate (edgeShift A) (edgeShift B) := by
  by_cases infinite : InfiniteMixing A
  · exact conjugate_of_all_periods hA hB e.isEquivalence (periods infinite.2)
  obtain ⟨S, l, e, hR, hS⟩ := e
  obtain rfl := hB.eq_one fun h => infinite (IsEquivalence.infiniteMixing ⟨_, _, e.symm⟩ h hA)
  obtain rfl := hA.eq_one infinite
  exact conjugate_iff_steps.2 ⟨R, .step S hR hS (by rw [e.RS, toInt_one, one_pow]) (by rw [e.SR, toInt_one, one_pow])⟩

/-- A positive matrix is a rose, or has a loop and a cycle of length 2 through another vertex. -/
theorem periods_of_positive (pos : ∀ i j, 0 < A i j) (infinite : (edgeShift A).Infinite) :
    ∀ k, 2 ≤ k → ∃ x ∈ edgeShift A, leastPeriod x = k := by
  obtain _ | ⟨u, v, ne⟩ := subsingleton_or_nontrivial ι
  · obtain ⟨x, -⟩ := infinite.nonempty
    have two := two_le_of_infinite infinite (x 0).src (x 0).src
    exact all_periods_of_loop (a := 1) (c := 1) two (pos _ _) two (by simp)
  · exact all_periods_of_loop (pos v v) (pos v u) (pos u v) (.inl ne)

/-- A primitive graph on two vertices has edges both ways and a loop. -/
theorem periods_of_two_by_two {A : Mat 2} (hA : Primitive A) : ∀ k, 2 ≤ k → ∃ x ∈ edgeShift A, leastPeriod x = k := by
  obtain ⟨k, -, pos⟩ := primitive_iff.1 hA
  -- If an edge or both loops were absent, every power would have a zero entry.
  have zeros : (A 0 1 = 0 → (A ^ k) 0 1 = 0) ∧ (A 1 0 = 0 → (A ^ k) 1 0 = 0) ∧
      (A 0 0 = 0 → A 1 1 = 0 → (A ^ k) 0 0 = 0 ∨ (A ^ k) 0 1 = 0) := by
    clear pos
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
      grind
  have := pos 0 0; have := pos 0 1; have := pos 1 0
  have out : 0 < A 0 1 := by omega
  have back : 0 < A 1 0 := by omega
  obtain loop | loop : 0 < A 0 0 ∨ 0 < A 1 1 := by omega
  exacts [all_periods_of_loop loop out back (by simp), all_periods_of_loop loop back out (by simp)]

/-- **Corollary 1.3(b).** -/
theorem conjugate_of_two_by_two_or_positive {n : ℕ} {A : Mat n} {R : Matrix (Fin n) κ ℤ} (hA : Primitive A)
    (shape : n = 2 ∨ ∀ i j, 0 < A i j) (hB : Primitive B) (e : IsPositiveEquivalence (toInt A) (toInt B) R) :
    Conjugate (edgeShift A) (edgeShift B) := by
  obtain rfl | positive := shape
  · exact conjugate_of_all_periods hA hB e.isEquivalence (periods_of_two_by_two hA)
  · exact conjugate_of_periods_if_infinite hA hB e (periods_of_positive positive)

/-- **Baker's matrices** are (A_k P⁻¹) P and P (A_k P⁻¹), where P = (k - 1, k; 1, 1) has determinant -1. -/
theorem conjugate_baker {k : ℕ} (hk : 2 ≤ k) :
    Conjugate (edgeShift !![1, k; k - 1, 1]) (edgeShift !![1, k * (k - 1); 1, 1]) := by
  have primitive {b c : ℕ} (hb : 0 < b) (hc : 0 < c) : Primitive !![1, b; c, 1] :=
    primitive_iff.2 ⟨1, le_rfl, by simp [hb, hc]⟩
  have hA : Primitive !![1, k; k - 1, 1] := primitive (by omega) (by omega)
  have step := IsShiftEquivalence.step !![(k : ℤ) - 1, k * (2 - k); 2 - k, (k - 1) ^ 2] !![(k : ℤ) - 1, k; 1, 1]
  refine conjugate_of_all_periods hA (primitive (Nat.mul_pos (by omega) (by omega)) one_pos)
    (R := !![(k : ℤ) - 1, k * (2 - k); 2 - k, (k - 1) ^ 2]) ⟨!![(k : ℤ) - 1, k; 1, 1], 1, ?_⟩ (periods_of_two_by_two hA)
  convert step <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_sub (show 1 ≤ k by omega)] <;> ring

end ShiftConjugacy
