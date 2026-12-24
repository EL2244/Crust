import ShannonKEM.Quantum.Programs.Basic
import ShannonKEM.Quantum.Simulation.Subroutines
import ShannonKEM.Quantum.Simulation.TranslationCosts
/-!
# One program after another

The second program receives the output of the first. Each has its own wires, memories and qubits,
and there is a restart between them. So their gates add up, but their depths do not.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Shared.Quantum Instruction
variable {W W' Q Q' ι ι' In Mid Out : Type}

/-- A program of the solver in a new place, with its queries as they are. -/
def moved (p : Placement W W' Q Q') : Translation solverQueries solverQueries W W' Q Q' :=
  ⟨p, fun k query answer => [.classical (.ask k (p.wire ∘ query) (answer.trans p.wire))],
    fun n registers => if n = 0 then [] else [.queries n (registers.trans p.qubit)]⟩

theorem mean_moved [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    (p : Placement W W' Q Q') (O : solverQueries.Oracles) {f : State W → ℝ} {f' : State W' → ℝ}
    (Ready : State W' → Prop) (l tail) (stable : ∀ s s', Ready s → p.SameOutside s s' → Ready s')
    (last : ∀ s ψ, Ready s → mean O f' tail s ψ = normSq ψ * f (p.pull s)) (s) (ready : Ready s) :
    mean O f' (List.flatMap (moved p).instruction l ++ tail) s zeroState =
      mean O f l (p.pull s) zeroState := by
  rw [← beside_zeroState p.qubit]
  refine (moved p).mean_eq Ready l tail stable (fun k query answer s ψ rest ready =>
    ⟨_, stable s _ ready (p.sameOutside_write s answer _), p.pull_write s answer _, rfl⟩)
    (fun n registers _ s ψ rest _ => ?_) last s _ ready
  cases n with
  | zero =>
    rw [show applyQueries (O ()) registers ψ = ψ from funext fun z => by
      rw [applyQueries, extend_of_isEmpty, add_zero]]
    rfl
  | succ n => exact congrArg (mean O f' rest s) (applyQueries_beside (isOutside_blank _) _ registers ψ)

/-- A query in superposition counts as the gates of the hash function. -/
theorem sum_gateCount {I : QuantumInterface} (l : List (Instruction I W Q)) :
    (l.map gateCount).sum = (l.map plainGates).sum + I.cost I.hash * (l.map queryCount).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases i <;> simp only [List.map_cons, List.sum_cons, ih, gateCount, plainGates, queryCount] <;> ring

theorem light_queries {I : QuantumInterface} (n registers) :
    Light [(.queries n registers : Instruction I W Q)] (I.cost I.hash * n) I.hashLayers n := by
  constructor <;> simp [gateCount, layers, classicalCost, Nat.mul_comm]

theorem costs_moved (p : Placement W W' Q Q') (l : List (Instruction solverQueries W Q)) :
    ((l.flatMap (moved p).instruction).map gateCount).sum ≤ (l.map gateCount).sum ∧
    ((l.flatMap (moved p).instruction).map classicalCost).sum ≤ (l.map classicalCost).sum ∧
    longestPhase layers 0 (l.flatMap (moved p).instruction) ≤ longestPhase layers 0 l := by
  obtain ⟨g, c, -, d⟩ := translation_costs (moved p) l (A := hashGates) (Lq := 194) (B := 0) (a := 0)
    le_rfl (fun _ _ _ => by constructor <;> simp [moved, gateCount, layers, classicalCost, Step.cost])
    fun n registers _ => by
      cases n with
      | zero => constructor <;> simp [moved]
      | succ n => simpa [moved] using light_queries (n + 1) (registers.trans p.qubit)
  exact ⟨sum_gateCount l ▸ g, by simpa using c, Nat.le_of_mul_le_mul_left d (by decide)⟩

theorem mean_output [Fintype (Bits Mid)] (M : QuantumProgram solverQueries In Mid) (O x)
    (F : Bits Mid → ℝ) :
    mean O (fun s => F (s.wires ∘ M.output)) M.instructions (.start x) zeroState =
      ∑ m, M.prob O x m * F m := by
  simp only [QuantumProgram.prob, mul_comm _ (F _), ← mean_const_mul, ← mean_sum]
  refine congrArg (mean O · _ _ _) (funext fun s => ?_)
  rw [Fintype.sum_eq_single (s.wires ∘ M.output) fun m h => by rw [ite_eq_right h.symm, mul_zero], ite_eq_left rfl,
    mul_one]

/-- Run `first` on some of the input bits and constants, and then `second` on some of the input bits and
results. -/
theorem exists_sequence [Fintype In] [Fintype Mid] [Fintype (Bits Mid)]
    (first : QuantumProgram solverQueries In Mid) (σ : In → ι ⊕ Bit)
    (second : QuantumProgram solverQueries ι' Out) (τ : ι' ↪ ι ⊕ Mid) :
    ∃ M : QuantumProgram solverQueries ι Out, M.gates ≤ first.gates + second.gates ∧
      M.classicalCost ≤
        Fintype.card In + Fintype.card Mid + 1 + first.classicalCost + second.classicalCost ∧
      M.depth ≤ max first.depth second.depth ∧ ∀ O x y,
      M.prob O x y = ∑ m, first.prob O ((x ⧺ id) ∘ σ) m * second.prob O ((x ⧺ m) ∘ τ) y := by
  let Wire := (In ⊕ first.Wire) ⊕ Mid ⊕ second.Wire
  let Qubit := first.Qubit ⊕ second.Qubit
  let p₁ : Placement (In ⊕ first.Wire) (ι ⊕ Wire) first.Qubit Qubit :=
    ⟨Embedding.inl.trans Embedding.inr, ⟨(0 :: ·), fun _ _ h => (List.cons.inj h).2⟩, .inl⟩
  let others : Placement ((ι ⊕ Mid) ⊕ second.Wire) (ι ⊕ Wire) second.Qubit Qubit :=
    ⟨⟨(inl ⧺ fun m => inr (inr (inl m))) ⧺ fun w => inr (inr (inr w)),
      by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl⟩,
      ⟨(1 :: ·), fun _ _ h => (List.cons.inj h).2⟩, .inr⟩
  let p₂ : Placement (ι' ⊕ second.Wire) (ι ⊕ Wire) second.Qubit Qubit :=
    ⟨(τ.sumMap (.refl _)).trans others.wire, others.memory, .inr⟩
  have apart (a b) : p₁.wire a ≠ others.wire b := by rcases b with (_ | _) | _ <;> intro h <;> cases h
  obtain ⟨copy, cost, copies⟩ := exists_copy (fun i => (σ i).map inl id) (p₁.wire ∘ inl)
    fun i j => by rcases σ i with _ | _ <;> intro h <;> cases h
  obtain ⟨pass, cost', passes⟩ := exists_copy (fun m => inl (p₁.wire (first.output m)))
    (others.wire ∘ inl ∘ inr) fun _ _ h => by cases h
  have start := light_steps (I := solverQueries) (Q := Qubit) cost
  have middle := light_steps (I := solverQueries) (Q := Qubit) cost'
  obtain ⟨g₁, c₁, d₁⟩ := costs_moved p₁ first.instructions
  obtain ⟨g₂, c₂, d₂⟩ := costs_moved p₂ second.instructions
  refine ⟨{ Wire, Qubit, output := p₂.wire ∘ second.output,
            instructions := copy.map .classical ++ (first.instructions.flatMap (moved p₁).instruction ++
              .restart :: (pass.map .classical ++ second.instructions.flatMap (moved p₂).instruction)) },
    ?_, ?_, ?_, fun O x y => ?_⟩
  · have := start.gates
    have := middle.gates
    simp only [QuantumProgram.gates, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    show _ + (_ + (0 + _)) ≤ _
    omega
  · have := start.steps
    have := middle.steps
    simp only [QuantumProgram.classicalCost, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    show _ + (_ + (1 + _)) ≤ _
    omega
  · simp only [QuantumProgram.depth, longestPhase_append start.coherent, Nat.le_zero.1 start.depth,
      longestPhase_append_restart, longestPhase_append middle.coherent, Nat.le_zero.1 middle.depth]
    exact max_le_max d₁ d₂
  -- While the first program runs, the other wires and memories stay as they were.
  let Ready (s : State (ι ⊕ Wire)) := others.pull s = .start (x ⧺ 0)
  have stable (s s') (ready : Ready s) (same : p₁.SameOutside s s') : Ready s' :=
    (congrArg₂ State.mk (funext fun b => same.1 _ (apart · b))
      (funext fun a => same.2 _ fun _ h => absurd (List.cons.inj h).1 (by decide))).trans ready
  have ready : Ready (.start x) :=
    congrArg (State.mk · _) (funext (by rintro ((_ | _) | _) <;> rfl))
  have given : p₁.pull (copy.run (O ()) (.start x)) = .start ((x ⧺ id) ∘ σ) := by
    rw [copies, p₁.pull_write]
    refine congrArg (State.mk · _) (funext fun | inl i => ?_ | inr _ => ?_)
    · exact (inl_injective.extend_apply _ _ i).trans
        (by dsimp only [Sum.elim_inl, comp_apply]; cases σ i <;> rfl)
    · exact extend_outside _ _ fun _ => inl_ne_inr
  rw [← mean_output first O _ fun m => second.prob O ((x ⧺ m) ∘ τ) y, ← given]
  refine (mean_steps ..).trans (mean_moved p₁ O Ready _ _ stable (fun s ψ ready => ?_)
    (copy.run (O ()) (.start x)) (by rw [copies]; exact stable _ _ ready (p₁.sameOutside_write ..)))
  have passed : others.pull (pass.run (O ()) s) = .start (x ⧺ (p₁.pull s).wires ∘ first.output) := by
    rw [passes, others.pull_write, show others.pull s = _ from ready]
    refine congrArg (State.mk · _) (funext ?_)
    rintro ((_ | m) | _)
    on_goal 2 => exact (inl_injective.comp inr_injective).extend_apply _ _ m
    all_goals exact extend_outside _ _ fun _ h => by cases h
  replace passed : p₂.pull (pass.run (O ()) s) = .start ((x ⧺ (p₁.pull s).wires ∘ first.output) ∘ τ) :=
    congrArg₂ State.mk (funext fun
      | inl i => congrArg (·.wires (inl (τ i))) passed
      | inr w => congrArg (·.wires (inr w)) passed) (congrArg State.memory passed)
  refine congrArg (normSq ψ * ·) (Eq.trans ?_ ((mean_moved p₂ O (fun _ => True) second.instructions []
    (fun _ _ _ _ => trivial) (fun _ _ _ => rfl) (pass.run (O ()) s) trivial).trans
    (congrArg (mean O _ _ · _) passed)))
  rw [List.append_nil]
  exact mean_steps ..

end ShannonKEM.KEM.Simulation
