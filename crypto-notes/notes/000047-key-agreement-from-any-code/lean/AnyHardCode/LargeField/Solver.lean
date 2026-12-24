import AnyHardCode.LargeField.Solver.OnStrings
import AnyHardCode.LargeField.Solver.Time

/-! # The solver

It refines the colors with the help of Eve, and hands the two colored graphs to graph isomorphism. On the side it tries one
random mask in each step. That is what succeeds if Eve's advantage is so small that the number of steps exceeds the number
of masks. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Cryptography LinearCode

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Coded F] {n v : ℕ} [NeZero n] {J : Type} [Fintype J] [DecidableEq J]
  [Nonempty J] (test : Finset (Edge F n) → J → Code F n × Pair F n → Law (List Word × F2)) (x x' : Mat F n) (N : ℕ)

/-- The state of the solver: the colors, the counters and a guess. -/
abbrev Memory (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (J : Type) (N : ℕ) : Type :=
  Poll.State (Coloring F n) (J × Place F n) (phaseLength F n N) × Mat F n

/-- The steps of the solver. -/
def solverMachine : Machine (Memory F n J N) :=
  ((refinement test (ofGenerator x) (ofGenerator x') (deviation F n J N)).machine (phaseLength F n N)).withGuesses 1
    (law (Mask.toMatrix (F := F) (n := n))) (Unmasks x x')

open Classical in
/-- Its output, given the guess and an isomorphism of the two graphs. -/
def answer (name : Fin v ≃ Vertex (Point F n)) (guess : Mat F n) (π : Equiv.Perm (Fin v)) : Mat F n :=
  if Unmasks x x' guess then guess else matrixOf (onPoints name π)

/-- There are enough steps either to guess the mask or to find the colors. -/
def Enough (E : Eve) : Prop :=
  7 * Nat.card (Mask F n) ≤ N ∨ ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ Splits test (ofGenerator x) E ε ∧ stepsNeeded F n J ≤ N * ε ^ 2

variable {test x x' N}

/-- With exact draws, the solver fails with probability at most 1/8. -/
theorem Enough.pr_fails {E : Eve} (enough : Enough test x N E) (copy : ∃ h, Unmasks x x' h) (two : 2 ≤ n)
    (name : Fin v ≃ Vertex (Point F n)) (iso : IsoFinder) :
    (((solverMachine test x x' N).run E N).pr fun s => ¬Unmasks x x' (answer x x' name s.2
      (iso.find (pairGraph name (s.1.1.side false)) (pairGraph name (s.1.1.side true))))) ≤ 1 / 8 := by
  obtain ⟨g, copy⟩ := exists_unmasks_iff.1 copy
  rcases enough with many | ⟨ε, pos, le, splits, steps⟩
  · have chance : 1 / (Nat.card (Mask F n) : ℝ) ≤ (law (Mask.toMatrix (F := F) (n := n))).pr (Unmasks x x') :=
      (mass_unif' g).ge.trans ((unif _).pr_mono fun _ eq => eq ▸ unmasks_toMatrix.2 copy)
    have often : (7 : ℝ) ≤ N * (1 / Nat.card (Mask F n)) := by
      rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos)]
      exact_mod_cast many
    refine le_trans (Law.pr_mono _ fun s fails (good : Unmasks x x' s.2) => fails (by rwa [answer, ite_eq_left good]))
      ((Machine.pr_no_good_guess _ E _ _ _ N).trans ?_)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [mul_le_mul_of_nonneg_left chance (Nat.cast_nonneg N)])
  · obtain ⟨k, many, likely⟩ := splits.pr_refined pos le steps g
    rw [copy, ← Machine.run_withGuesses _ E 1 (law (Mask.toMatrix (F := F) (n := n))) (Unmasks x x'), Law.pr_map] at likely
    refine le_trans (Law.pr_mono _ fun s fails (refined : Refined (ofGenerator x) g k s.1.1) => fails ?_) likely
    obtain ⟨z, found, unmasks⟩ := refined.unmasks many two name iso
    rw [answer, ← found]
    split_ifs with good
    exacts [good, unmasks_toMatrix.2 (unmasks.trans copy)]

end

/-! ## The solver runs in polynomial time -/

variable {I : Type} [Coded I] {F J : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  [∀ i, Coded (F i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (J i)] [∀ i, Coded (J i)] {n N : I → ℕ}
  [∀ i, NeZero (n i)] {x x' : ∀ i, Mat (F i) (n i)}
  (test : ∀ i, Finset (Edge (F i) (n i)) → J i → Code (F i) (n i) × Pair (F i) (n i) → Law (List Word × F2))
  (hF : PRing enc F) (hn : PTime enc n) (hJ : Listed enc J) (hN : BTime enc N) (hx : PTime enc x) (hx' : PTime enc x')
  (htest : PApprox (ext enc fun i => Finset (Edge (F i) (n i)) × J i × Code (F i) (n i) × Pair (F i) (n i))
    fun p => test p.1 p.2.1 p.2.2.1 p.2.2.2)
include hF hn hJ hN hx hx' htest

set_option synthInstance.maxSize 1024 in
private theorem papprox_step : PApprox (ext enc fun i => Memory (F i) (n i) (J i) (N i))
    fun p => (solverMachine (test p.1) (x p.1) (x' p.1) (N p.1)).step p.2 := by
  have places : Listed enc fun i => Place (F i) (n i) := by ptime
  let poll (i) := refinement (test i) (ofGenerator (x i)) (ofGenerator (x' i)) (deviation (F i) (n i) (J i) (N i))
  have phases := Poll.papprox_step (P := poll) (hJ.prod places) (btime_phaseLength hF hn hN)
    (by simp only [poll, refinement]; ptime) (by simp only [poll, refinement]; ptime)
  exact (Machine.papprox_withGuesses (M := fun i => (poll i).machine _) (first := fun _ => 1)
    (guess := fun i => law fun g : Mask (F i) (n i) => g.toMatrix) (good := fun i => Unmasks (x i) (x' i)) phases
    (by ptime) (by ptime) :)

/-- **From tests that split colors to a solver.** -/
theorem exists_solver_of_tests (two : ∀ i, 2 ≤ n i) :
    ∃ M : ∀ i, Solver (Mat (F i) (n i)), Solver.IsUniform M ∧
      (∀ i, (M i).vertices = Fintype.card (Vertex (Point (F i) (n i)))) ∧
      ∀ i E iso, Enough (test i) (x i) (N i) E → (∃ h, Unmasks (x i) (x' i) h) →
        2 / 3 ≤ ((M i).run E iso (N i)).pr (Unmasks (x i) (x' i)) := by
  have columns := Listed.fin hn
  have points : Listed enc fun i => Point (F i) (n i) := columns.prod (.units hF)
  have places : Listed enc fun i => Place (F i) (n i) := (Listed.const Bool).prod (points.prod points)
  have colors := Listed.fin (PTime.fintypeCard places)
  have length := btime_phaseLength hF hn hN
  have bounded : Bounded enc fun i => Memory (F i) (n i) (J i) (N i) :=
    (Poll.State.bounded (S := fun i => Coloring (F i) (n i)) (.pi places (colors.bounded.pull _ ptree_ext)) (hJ.prod places)
      length).prod (.matrix columns columns hF.listed.bounded)
  have recognized : Recognized enc fun i => Memory (F i) (n i) (J i) (N i) :=
    (Poll.State.recognized (S := fun i => Coloring (F i) (n i)) (.pi places ((Recognized.of_listed colors).pull _ ptree_ext))
      (hJ.prod places) length).prod (.matrix columns columns (.of_listed hF.listed))
  obtain ⟨name, hname⟩ :
      ∃ name : ∀ i, Fin (Fintype.card (Vertex (Point (F i) (n i)))) ≃ Vertex (Point (F i) (n i)), PTime enc name :=
    let ⟨number, _, inverse⟩ := (points.sum ((points.prod points).prod (.const Bool))).exists_equivFin
    ⟨fun i => (number i).symm, .equiv inverse⟩
  have start : PTime enc fun i => (solverMachine (test i) (x i) (x' i) (N i)).start := by
    obtain ⟨_, _, _⟩ := id hF
    simp only [solverMachine, Machine.withGuesses, Poll.machine, refinement]
    ptime
  have graphs : PTime (ext enc fun i => Memory (F i) (n i) (J i) (N i)) fun p =>
    (pairGraph (name p.1) (p.2.1.1.side false), pairGraph (name p.1) (p.2.1.1.side true)) := by ptime
  have finish : PTime (ext enc fun i =>
      Memory (F i) (n i) (J i) (N i) × Equiv.Perm (Fin (Fintype.card (Vertex (Point (F i) (n i))))))
      fun p => answer (x p.1) (x' p.1) (name p.1) p.2.1.2 p.2.2 := by unfold answer; ptime
  obtain ⟨M, uniform, vertices, close⟩ := Machine.exists_solver (N := N)
    (fun i => solverMachine (test i) (x i) (x' i) (N i))
    (fun i s => (pairGraph (name i) (s.1.1.side false), pairGraph (name i) (s.1.1.side true)))
    (fun i s => answer (x i) (x' i) (name i) s.2) bounded recognized start graphs finish
    (papprox_step test hF hn hJ hN hx hx' htest) hN.log2
  refine ⟨M, uniform, vertices, fun i E iso enough copy => ?_⟩
  have fair := ((close i E iso).pr_le fun h => ¬Unmasks (x i) (x' i) h).trans
    (add_le_add (enough.pr_fails copy (two i) (name i) iso) le_rfl)
  rw [Law.pr_not] at fair
  linarith

end AnyHardCode.LargeField
