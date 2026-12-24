import AnyHardCode.Calculus.Time
import AnyHardCode.LargeField.Circuits
import AnyHardCode.LargeField.Solver

/-! # From tests to the reduction

`exists_solver_of_tests` unmasks a copy, given tests that split colors and enough steps. Here we make that one machine for all
codes, and check that `poly(p) / η²` steps are enough. -/

set_option synthInstance.maxSize 1024

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Cryptography LinearCode

/-- A test takes a set of edges, its own number, and a code with a marked pair. -/
abbrev TestInput (s : Shape) : Type :=
  Finset (Edge (ZMod s.p) s.n) × (Edge (ZMod s.p) s.n × ZMod s.p) × Code (ZMod s.p) s.n × Pair (ZMod s.p) s.n

/-- There are efficient tests with which an eavesdropper on `P` splits colors, if her advantage is above the errors of the
parties' draws. They lose only a polynomial factor of it. -/
def GivesTests (P : (Σ s : Shape, s.Code) → BitAgreement) : Prop :=
  ∃ (test : ∀ x : Σ s : Shape, s.Code, TestInput x.1 → Law (List Word × F2)) (loss : (Σ s : Shape, s.Code) → ℕ),
    PApprox (ext enc fun x : Σ s : Shape, s.Code => TestInput x.1) (fun p => test p.1 p.2) ∧ PTime enc loss ∧
    ∀ x (E : Eve), ∀ ε ≥ 0, 1 / 2 ^ x.1.precision + loss x * ε < E.advantage (P x) →
      Splits (fun K j y => test x (K, j, y)) (ofGenerator x.2) E ε

theorem card_vertices (s : Shape) : Fintype.card (Vertex (Point (ZMod s.p) s.n)) ≤ 3 * (s.n * s.p) ^ 2 := by
  grw [Fintype.card_sum, Fintype.card_prod _ Bool, Fintype.card_bool, Fintype.card_prod (Point _ _) (Point _ _), s.card_points]
  linarith [Nat.le_mul_self (s.n * s.p)]

/-- One machine runs the tests of the code that it is given, and unmasks the copy if `N` is enough. -/
theorem exists_solver {test : ∀ x : Σ s : Shape, s.Code, TestInput x.1 → Law (List Word × F2)}
    (tests : PApprox (ext enc fun x : Σ s : Shape, s.Code => TestInput x.1) fun p => test p.1 p.2) :
    ∃ M : ∀ i : Challenge, Solver i.1.Code, Solver.IsUniform M ∧ (∀ i, (M i).vertices ≤ 3 * (i.1.n * i.1.p) ^ 2) ∧
      ∀ s x N E iso, Enough (fun K j y => test ⟨s, x⟩ (K, j, y)) x N E →
        Solves x fun x' => (M ⟨s, x, x', ⟨N⟩⟩).run E iso N := by
  have input : PTree enc fun i : Challenge => enc i := .self
  have shape : PTime enc fun i : Challenge => i.1 := input.fst
  have field := Shape.pring shape
  obtain ⟨M, solver, vertices, solves⟩ := exists_solver_of_tests (I := Challenge) (x := fun i => i.2.1)
    (x' := fun i => i.2.2.1) (N := fun i => i.2.2.2.val) (fun i K j y => test ⟨i.1, i.2.1⟩ (K, j, y)) field
    (Shape.ptime_n shape) (by by_parts) input.snd.snd.snd input.snd.fst input.snd.snd.fst
    (draw_pull tests (φ := fun i : Challenge => ⟨i.1, i.2.1⟩) (input.fst.node input.snd.fst) :) fun i => i.1.two_le_n
  exact ⟨M, solver, fun i => (vertices i).trans_le (card_vertices i.1),
    fun s x N E iso enough x' => solves ⟨s, x, x', ⟨N⟩⟩ E iso enough⟩

/-- Either `N` exceeds the number of masks, or else the advantage is well above the errors of the parties' draws. -/
theorem enough_of_advantage {s : Shape} {x : s.Code} {J : Type} [Fintype J] {test} {E : Eve} {η : ℝ} {loss N : ℕ}
    (pos : 0 < η) (le : η ≤ 1) (splits : ∀ ε ≥ 0, 1 / 2 ^ s.precision + loss * ε < η → Splits (J := J) test (ofGenerator x) E ε)
    (steps : (stepsNeeded (ZMod s.p) s.n J * (2 * loss + 1) ^ 2 + 1 : ℕ) ≤ N * η ^ 2) : Enough test x N E := by
  refine (le_or_gt _ N).imp_right fun few => ?_
  generalize stepsNeeded (ZMod s.p) s.n J = needed at steps
  push_cast at steps
  have noticeable : 1 / 2 ^ s.precision ≤ η / 2 := (div_le_iff₀ (by positivity)).2 <|
    have small : (2 * N : ℝ) ≤ 2 ^ s.precision := mod_cast le_trans (by omega) s.card_masks
    calc 1 ≤ N * (η * η) := sq η ▸ (le_add_of_nonneg_left (by positivity)).trans steps
      _ ≤ N * (η * 1) := by gcongr
      _ ≤ η / 2 * 2 ^ s.precision := by linear_combination η / 2 * small
  obtain ⟨ε, ε_pos, rfl⟩ : ∃ ε > 0, η = (2 * loss + 1) * ε := ⟨η / (2 * loss + 1), by positivity, by field⟩
  have : 0 ≤ loss * ε := by positivity
  exact ⟨ε, ε_pos, by linarith, splits ε ε_pos.le (by linarith),
    le_of_mul_le_mul_right (a := (2 * loss + 1 : ℝ) ^ 2) (by linarith) (by positivity)⟩

/-- The solver turns tests into the reduction of the main theorem. -/
theorem GivesTests.machineReduction {P} : GivesTests P → Statements.MachineReduction P := by
  intro ⟨test, loss, tests, hloss, splits⟩
  obtain ⟨M, solver, vertices, solves⟩ := exists_solver tests
  have field := Shape.pring_code
  have count : PTime enc fun x : Σ s : Shape, s.Code =>
    stepsNeeded (ZMod x.1.p) x.1.n (Edge (ZMod x.1.p) x.1.n × ZMod x.1.p) * (2 * loss x + 1) ^ 2 + 1 := by by_parts
  obtain ⟨C, polynomial⟩ := Shape.exists_le_pow_of_code count.pbound
  refine ⟨C, M, solver, vertices, fun s x E η pos advantage iso N steps => solves s x N E iso ?_⟩
  refine enough_of_advantage pos (advantage.trans (E.advantage_le _))
    (fun ε nonneg small => splits ⟨s, x⟩ E ε nonneg (small.trans_le advantage)) ?_
  grw [polynomial ⟨s, x⟩, Nat.cast_pow, ← div_le_iff₀ (by positivity), steps]

end AnyHardCode.LargeField
