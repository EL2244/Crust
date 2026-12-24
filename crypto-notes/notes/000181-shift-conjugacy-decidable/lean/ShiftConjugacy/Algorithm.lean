import ShiftConjugacy.Williams
import ShiftConjugacy.SmallConjugacies
import ShiftConjugacy.Algorithm.NonzeroClass
/-!
# The algorithm (Theorem 1.1)

It runs two searches side by side. The first looks for a sequence of steps RS → SR (`conjugate_iff_list`). The second
goes through the finitely many filtered shift equivalences within the bound of `exists_small_conjugacy`, and looks for
an obstruction to each of them (`not_conjugate_iff`). Exactly one of the searches succeeds.
-/
namespace ShiftConjugacy.Algorithm
open Complexity Finset

/-! ## What the two searches look for -/

/-- **When two shifts are conjugate, a list of steps shows it.** The search is for the list and for its product. -/
theorem conjugate_iff_list {n m : ℕ} (A : Mat n) (B : Mat m) : Conjugate (edgeShift A) (edgeShift B) ↔
    ∃ c : List StepData × List (List ℤ), follow false (toInt A) c.1 = some ⟨m, toInt B, tableMatrix n m c.2⟩ := by
  simp only [conjugate_iff_steps, positiveSteps_iff_list (nonneg_toInt A)]
  exact ⟨fun ⟨R, steps, h⟩ => let ⟨T, hT⟩ := exists_table R; ⟨(steps, T), hT ▸ h⟩, fun ⟨_, h⟩ => ⟨_, _, h⟩⟩

/-- A bound on the sizes and the entries of A and B. -/
def inputSize {n m : ℕ} (A : Mat n) (B : Mat m) : ℕ := n + m + ∑ i, ∑ j, A i j + ∑ i, ∑ j, B i j

theorem entriesLE_of_sum_le {n size : ℕ} {A : Mat n} (h : ∑ i, ∑ j, A i j ≤ size) : EntriesLE size (toInt A) := by
  intro i j
  have row : A i j ≤ ∑ j, A i j := single_le_sum (f := fun j => A i j) (by simp) (mem_univ j)
  have all : ∑ j, A i j ≤ ∑ i, ∑ j, A i j := single_le_sum (f := fun i => ∑ j, A i j) (by simp) (mem_univ i)
  rw [toInt_apply, abs_le]
  omega

/-- Every filtered shift equivalence whose entries and lag are at most `b` has a negative sign or a non-zero class on
some piece. -/
def AllObstructed {n m : ℕ} (A : IntMat n n) (B : IntMat m m) (b : ℕ) : Prop :=
  ∀ R, EntriesLE b R → ∀ S, EntriesLE b S → ∀ l : Fin (b + 1),
    IsShiftEquivalence A B R S l ∧ 0 < l.1 ∧ Filtered R S → Obstructed A B R S l

/-- **When two shifts are not conjugate, finitely many obstructions show it.** -/
theorem not_conjugate_iff : ∃ bound : ℕ → ℕ, Computable bound ∧ ∀ {n m : ℕ} (A : Mat n) (B : Mat m),
    ¬ Conjugate (edgeShift A) (edgeShift B) ↔ AllObstructed (toInt A) (toInt B) (bound (inputSize A B)) := by
  obtain ⟨bound, primrec, small⟩ := exists_small_conjugacy
  refine ⟨bound, primrec.to_comp, fun {n m} A B => ?_⟩
  rw [conjugate_iff_steps]
  constructor
  · rintro none R - S - l ⟨e, pos, filtered⟩
    exact (obstructed_iff (nonneg_toInt A) (nonneg_toInt B) e pos filtered).2 fun ⟨_, steps⟩ => none ⟨_, steps⟩
  · rintro all ⟨_, steps⟩
    have size : inputSize A B = n + m + ∑ i, ∑ j, A i j + ∑ i, ∑ j, B i j := rfl
    obtain ⟨R, S, l, hR, hS, hl, e, pos, filtered, realizable⟩ :=
      small (inputSize A B) (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
        (entriesLE_of_sum_le (by omega)) (entriesLE_of_sum_le (by omega)) steps
    exact (obstructed_iff (nonneg_toInt A) (nonneg_toInt B) e pos filtered).1
      (all R hR S hS ⟨l, by omega⟩ ⟨e, pos, filtered⟩) realizable

/-! ## A program can carry out the second search -/

section
variable {α : Type} {e : α → Tree} {n m l b : α → ℕ} {A : ∀ a, IntMat (n a) (n a)} {B : ∀ a, IntMat (m a) (m a)}
  {R : ∀ a, IntMat (n a) (m a)} {S : ∀ a, IntMat (m a) (n a)}

theorem semidecidable_listsPiece {v : ∀ a, Fin (n a)} {f : ∀ a, Fin (m a) → Fin (n a)} (hn : CTime e n) (hm : CTime e m)
    (hA : CTime e A) (hl : CTime e l) (hb : CTime e b) (hv : CTime e v) (hf : CTime e f) :
    Semidecidable e fun a => ListsPiece (A a) (l a) (b a) (v a) (f a) := by
  unfold ListsPiece Function.Injective
  refine .and (.search ?_) (.decidable ?_) <;> computable

theorem semidecidable_failsTest (hn : CTime e n) (hm : CTime e m) (hA : CTime e A) (hB : CTime e B) (hR : CTime e R) :
    Semidecidable e fun a => FailsTest (A a) (B a) (R a) := by
  refine .or (.search ?_) (semidecidable_nonzero_class hn hm hA hB hR)
  exact decidable_nonneg (by computable) (by computable) (by computable)

theorem semidecidable_obstructed (hn : CTime e n) (hm : CTime e m) (hA : CTime e A) (hB : CTime e B) (hR : CTime e R)
    (hS : CTime e S) (hl : CTime e l) : Semidecidable e fun a => Obstructed (A a) (B a) (R a) (S a) (l a) := by
  unfold Obstructed
  refine .exists_finite ?_ <| .exists_finite ?_ <| .exists_nat <| .exists_nat <| .exists_nat <|
    .exists_finite ?_ <| .exists_finite ?_ <| .and (.decidable ?_) <| .and (.decidable ?_) <| .and (.decidable ?_) <|
    .and (semidecidable_listsPiece ?_ ?_ ?_ ?_ ?_ ?_ ?_) <| .and (semidecidable_listsPiece ?_ ?_ ?_ ?_ ?_ ?_ ?_) <|
    semidecidable_failsTest ?_ ?_ ?_ ?_ ?_
  all_goals computable

/-- There are only finitely many matrices with bounded entries. -/
theorem semidecidable_forall_bounded {q : ∀ a, IntMat (n a) (m a) → Prop} (hn : CTime e n) (hm : CTime e m)
    (hb : CTime e b) (h : Semidecidable (ext e fun a => IntMat (n a) (m a)) fun x => q x.1 x.2) :
    Semidecidable e fun a => ∀ R, EntriesLE (b a) R → q a R := by
  refine .congr
    (p := fun a => ∀ f : Fin (n a) → Fin (m a) → Fin (2 * b a + 1), q a (.of fun i j => ((f i j).1 : ℤ) - b a))
    (.forall_finite (by computable) (h.substitute (by computable)))
    fun a => ⟨fun all f => all _ fun i j => ?_, fun all R hR => ?_⟩
  · rw [Matrix.of_apply, abs_le]; omega
  · replace hR := fun i j => abs_le.1 (hR i j)
    convert all fun i j => ⟨(R i j + b a).toNat, by have := hR i j; omega⟩
    ext i j
    have := hR i j
    simp only [Matrix.of_apply]; omega

theorem semidecidable_allObstructed (hn : CTime e n) (hm : CTime e m) (hA : CTime e A) (hB : CTime e B)
    (hb : CTime e b) : Semidecidable e fun a => AllObstructed (A a) (B a) (b a) := by
  unfold AllObstructed Filtered NoNewPaths
  refine semidecidable_forall_bounded ?_ ?_ ?_ <| semidecidable_forall_bounded ?_ ?_ ?_ <| .forall_finite ?_ <|
    .implies ?_ (semidecidable_obstructed ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals computable

end

/-! ## Side by side -/

/-- **Conjugacy of edge shifts is decidable.** -/
theorem computablePred_conjugate : ComputablePred fun input : (Σ n, Mat n) × (Σ m, Mat m) =>
    Conjugate (edgeShift input.1.2) (edgeShift input.2.2) := by
  obtain ⟨bound, computable_bound, not_conjugate⟩ := not_conjugate_iff
  replace computable_bound := computable_bound.turingComputable
  refine Semidecidable.computablePred (.congr (.search ?_) fun _ => conjugate_iff_list ..)
    (.congr (semidecidable_allObstructed ?_ ?_ ?_ ?_ ?_) fun _ => not_conjugate ..)
  all_goals (try unfold inputSize); computable

end ShiftConjugacy.Algorithm
