import AnyHardCode.LargeField.Solver.Machines
import Shared.Complexity.Classes.Recognized
import Shared.Cryptography.Approximate
import Shared.Cryptography.Efficient

/-! # From a machine to a solver

The solver keeps the code of the machine's state in its memory, and imitates the machine's draws with fair coins. -/

noncomputable section
namespace AnyHardCode.LargeField.Machine
open Complexity Cryptography

section
variable {S O : Type} [Coded S] {v : ℕ} (M : Machine S) (graphs : S → ColoredGraph v × ColoredGraph v)
  (finish : S → Equiv.Perm (Fin v) → O) (E : Eve)

/-- The state that a memory stands for. The memory holds Eve's last answer and the state that goes with each answer. -/
def stateOf (start : S) (w : Word) : S :=
  w.head?.elim start fun b => (ofPrefix (F2 → S) w.tail).elim start fun state => state (cond b 1 0)

/-- The solver that runs a machine. -/
def toSolver : Solver O where
  step w := (M.step (stateOf M.start w)).map fun r => (encode r.1, r.2)
  vertices := v
  graphs w := graphs (stateOf M.start w)
  finish w := finish (stateOf M.start w)

theorem memory_toSolver (N : ℕ) : ((M.toSolver graphs finish).memory E N).map (stateOf M.start) = M.run E N := by
  have answer (b : F2) (state : F2 → S) : stateOf M.start (decide (b = 1) :: encode state) = state b := by
    simp only [stateOf, List.head?_cons, List.tail_cons, ofPrefix_encode, Option.elim_some]
    exact congrArg state (by revert b; decide)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [run_succ, ← ih]
    exact Law.bind_congr ((M.toSolver graphs finish).memory E N) fun w =>
      Law.bind_congr (M.step (stateOf M.start w)) fun r => Law.map_congr (E r.2) fun b => answer b r.1

omit [Coded S] in
/-- The errors of the steps add up. -/
theorem close_run {step : S → Law ((F2 → S) × List Word)} {ε : ℝ} (h : ∀ s, Close ε (step s) (M.step s)) (N : ℕ) :
    Close (N * ε) (run ⟨M.start, step⟩ E N) (M.run E N) := by
  induction N with
  | zero => exact .of_eq rfl (by simp)
  | succ N ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ih.bind_bind fun s => (h s).bind_left _

end

variable {I : Type} [Coded I] {S O : I → Type} [∀ i, Coded (S i)] [∀ i, Coded (O i)] {v N : I → ℕ}
  (M : ∀ i, Machine (S i)) (graphs : ∀ i, S i → ColoredGraph (v i) × ColoredGraph (v i))
  (finish : ∀ i, S i → Equiv.Perm (Fin (v i)) → O i)
  (bounded : Bounded enc S) (recognized : Recognized enc S) (hstart : PTime enc fun i => (M i).start)
  (hgraphs : PTime (ext enc S) fun p => graphs p.1 p.2)
  (hfinish : PTime (ext enc fun i => S i × Equiv.Perm (Fin (v i))) fun p => finish p.1 p.2.1 p.2.2)
include bounded recognized hstart hgraphs hfinish

theorem isUniform_toSolver (hstep : PSample (ext enc S) fun p => (M p.1).step p.2) :
    Solver.IsUniform fun i => (M i).toSolver (graphs i) (finish i) := by
  have state : PTime (ext enc fun _ : I => Word) fun p => stateOf (M p.1).start p.2 := by unfold stateOf; ptime
  have written : PSample (ext enc S) fun p => ((M p.1).step p.2).map fun r => (encode r.1, r.2) :=
    hstep.map ((PTime.fst .var).encode.pair (PTime.snd .var))
  refine ⟨ppt_iff.2 ?_, efficient_iff.2 ?_, efficient_iff.2 ?_, ?_⟩
  iterate 3 dsimp +instances only [toSolver, Function.uncurry]; ptime
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (f := fun i s => ((M i).step s).map fun r => (encode r.1, r.2)) written bounded
  obtain ⟨b, hb, le⟩ := hg.size.exists_forall_le (by ptime)
  obtain ⟨b', ⟨c, hc⟩, le'⟩ := hb.exists_forall_le bounded
  refine ⟨c, fun i w out mem => ?_⟩
  obtain ⟨coins, rfl⟩ := mem_support_law.1 ((congrArg (out ∈ ·.support) (eq i (stateOf (M i).start w))).mp mem)
  rw [codeLength_eq, codeLength_eq]
  exact ((le ⟨⟨i, _⟩, coins⟩).trans (le' _)).trans (hc i)

/-- An efficient machine gives a solver that behaves almost like it, even for exponentially many steps. -/
theorem exists_solver (hstep : PApprox (ext enc S) fun p => (M p.1).step p.2) (hN : PTime enc fun i => (N i).log2) :
    ∃ solver : ∀ i, Solver (O i), Solver.IsUniform solver ∧ (∀ i, (solver i).vertices = v i) ∧
      ∀ i E (iso : IsoFinder), Close (1 / 8) ((solver i).run E iso (N i))
        (((M i).run E (N i)).map fun s => finish i s (iso.find (graphs i s).1 (graphs i s).2)) := by
  obtain ⟨step, fair, close⟩ := hstep.exists_sample (k := fun p => (N p.1).log2 + 1 + 3)
    (hN.succ.addNat (.const 3)).weaken
  refine ⟨_, isUniform_toSolver (fun i => ⟨(M i).start, fun s => step ⟨i, s⟩⟩) graphs finish bounded recognized hstart
    hgraphs hfinish fair, fun _ => rfl, fun i E iso => ?_⟩
  have near := (M i).close_run E (step := fun s => step ⟨i, s⟩) (ε := 1 / 2 ^ ((N i).log2 + 1 + 3))
    (fun s => close ⟨i, s⟩) (N i)
  rw [← memory_toSolver _ (graphs i) (finish i)] at near
  refine (near.map fun s => finish i s (iso.find (graphs i s).1 (graphs i s).2)).mono ?_
  have few : (N i : ℝ) ≤ 2 ^ ((N i).log2 + 1) := by exact_mod_cast Nat.lt_log2_self.le
  rw [pow_add, mul_one_div, div_le_iff₀ (by positivity)]
  linarith

end AnyHardCode.LargeField.Machine
