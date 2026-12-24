import ShiftConjugacy.Obstruction
import ShiftConjugacy.Obstruction.Enumeration
import Shared.Complexity.Computability.Rules
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Complexity.PolyTime.Tactic
/-!
# The residues of a step are computable

Reduce the entries modulo k^k, write down the edges of the two graphs, and run the program of `Enumeration` on them. A
Turing machine can do all of this.
-/
namespace ShiftConjugacy
open SignGyration Complexity

/-- The matrix with the given list of rows. Entries that the lists lack are 0. -/
def tableMatrix (n m : ℕ) (R : List (List ℤ)) : Matrix (Fin n) (Fin m) ℤ := .of fun i j => (R.getD i []).getD j 0

namespace SignGyration

/-- An edge as data: its source, its target and its name. -/
abbrev Arrow := ℕ × ℕ × ℕ

instance : Edges Arrow := ⟨(·.1), (·.2.1), (·.2.2), fun a b c => Prod.ext a (Prod.ext b c), inferInstance⟩

/-- The edges of the graph of `R`, once its entries are reduced modulo k^k. -/
def arrows (k n m : ℕ) (R : List (List ℤ)) : List Arrow :=
  (List.range n).flatMap fun i => (List.range m).flatMap fun j =>
    (List.range ((R.getD i []).getD j 0 % (k ^ k : ℕ)).toNat).map fun a => (i, j, a)

theorem nodup_arrows (k n m : ℕ) (R : List (List ℤ)) : (arrows k n m R).Nodup :=
  List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_flatMap.2
    ⟨fun _ _ => List.pairwise_map.2 (List.Pairwise.imp (by simp) List.nodup_range),
      List.Pairwise.imp (by grind) List.nodup_range⟩,
    List.Pairwise.imp (by grind) List.nodup_range⟩

theorem counts_arrows (k n m : ℕ) (R : List (List ℤ)) :
    Counts (number _) (number _) (reduce k (tableMatrix n m R)) (arrows k n m R).toFinset := fun f => by
  have sum (n) (g : ℕ → List Arrow) (φ : Arrow → ℕ) :
      (((List.range n).flatMap g).map φ).sum = ∑ i : Fin n, ((g i).map φ).sum := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, Fin.sum_univ_castSucc, ih]
  rw [List.sum_toFinset _ (nodup_arrows ..)]
  simp only [arrows, sum, number_fin]
  simp [Function.comp_def, src, tgt, reduce, tableMatrix]

/-- A machine that can compare letters can compare words. -/
theorem isDecidable_list_lt {α : Type} [Coded α] [LT α] (h : IsDecidable {p : α × α | p.1 < p.2}) :
    IsDecidable {p : List α × List α | p.1 < p.2} := by
  classical
  refine IsDecidable.congr (A := {p : List α × List α |
    (p.1.zip p.2).foldr (fun q b => decide (q.1 < q.2 ∨ q.1 = q.2 ∧ b = true))
      (decide (p.1.length < p.2.length)) = true})
    (by computable) ?_
  rintro ⟨l, l'⟩
  simp only [Set.mem_ofPred_eq]
  induction l generalizing l' with
  | nil => cases l' <;> simp
  | cons a l ih =>
    cases l' with
    | nil => simp
    | cons b l' =>
      simp only [List.cons_lt_cons_iff, ih, List.zip_cons_cons, List.foldr_cons, List.length_cons,
        Nat.add_lt_add_iff_right, decide_eq_true_eq]

/-- The parts of the program are computable, one after another. -/
theorem computable_listClass : TuringComputable fun x : ℕ × List Arrow × List Arrow => listClass x.1 x.2.1 x.2.2 := by
  have lt := isDecidable_list_lt (isDecidable_list_lt (α := ℕ) (by computable))
  have beq (a b : ℕ) : Nat.beq a b = decide (a = b) := Bool.eq_iff_iff.2 (by simp)
  have rotate : TuringComputable fun x : ℕ × List (List ℕ) × ℕ => rotation x.1 x.2.1 x.2.2 := by
    unfold rotation letter; computable
  have findStart : TuringComputable fun x : ℕ × List (List ℕ) => wordStart x.1 x.2 := by
    have : PolyTime fun l : List Bool => l.findIdx fun b => b := by polytime
    refine TuringComputable.congr (f := fun x : ℕ × List (List ℕ) => ((List.range x.1).map fun i =>
      (List.range x.1).all fun i' => ¬ rotation x.1 x.2 i' < rotation x.1 x.2 i).findIdx fun b => b) (by computable) ?_
    exact fun x => by rw [List.findIdx_map]; rfl
  have findNecklace : TuringComputable fun x : ℕ × List (List ℕ) => wordNecklace x.1 x.2 := by
    unfold wordNecklace; computable
  have spell : TuringComputable fun e : Arrow × Arrow => label name e := by
    simp only [label, src, tgt, name, Nat.pair]; computable
  have listCycles : TuringComputable fun x : List (Arrow × Arrow) × ℕ => cycleWords x.1 x.2 := by
    simp only [cycleWords, walks, letter, beq, src, tgt]; computable
  have listReadings : TuringComputable fun x : List Arrow × List Arrow × ℕ => readings x.1 x.2.1 x.2.2 := by
    simp only [readings, letter, beq, src, tgt]; computable
  unfold listClass
  computable

end SignGyration

/-- The program for the residue modulo k of the step RS → SR, where R has n rows and m columns. -/
def stepResidue (k n m : ℕ) (R S : List (List ℤ)) : ℕ := listClass k (arrows k n m R) (arrows k m n S)

/-- **It gives the right answer.** -/
theorem residue_eq_stepResidue (k n m : ℕ) (R S : List (List ℤ)) :
    residue (tableMatrix n m R * tableMatrix m n S) (tableMatrix m n S * tableMatrix n m R) (tableMatrix n m R) k =
      stepResidue k n m R S := by
  rw [residue_step, stepResidue, ← graphClass_toFinset (nodup_arrows ..) (nodup_arrows ..)]
  exact graphClass_congr (counts_graph.sameCounts (counts_arrows k n m R))
    (counts_graph.sameCounts (counts_arrows k m n S))

/-- **A Turing machine runs it.** -/
theorem computable_stepResidue : TuringComputable fun x : ℕ × ℕ × ℕ × List (List ℤ) × List (List ℤ) =>
    stepResidue x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have := computable_listClass
  unfold stepResidue arrows
  computable

end ShiftConjugacy
