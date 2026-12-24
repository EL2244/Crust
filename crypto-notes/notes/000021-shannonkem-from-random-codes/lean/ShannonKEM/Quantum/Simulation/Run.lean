import ShannonKEM.Quantum.Simulation.QueryLayer
import ShannonKEM.Quantum.Simulation.Preparation
import ShannonKEM.Quantum.Simulation.TranslationCosts
/-!
# One run of the attacker inside the solver

The solver prepares some classical data, among them the attacker's input and the table. It then runs
the attacker, with a subroutine in place of each classical query and a gadget in place of each query
in superposition.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Shared.Quantum
variable {I : QuantumInterface} {Given In Out : Type} [∀ k, Fintype (I.Query k)] [∀ k, Fintype (I.Answer k)]

/-- What a run depends on: the solver's random function, and the bits that it is given. -/
abbrev Situation (Given : Type) : Type := RandomFunction × Bits Given

/-- The same item, in a situation that has more to it. -/
def Item.pull {Ω Ω' : Type} (π : Ω' → Ω) : Item Ω → Item Ω'
  | .bit g => .bit fun ω => g (π ω)
  | .table a b T => .table a b fun ω => T (π ω)

theorem Item.pull_injective {Ω Ω' : Type} (e : Ω') : Injective (Item.pull (Prod.fst : Ω × Ω' → Ω)) :=
  LeftInverse.injective (g := Item.pull (·, e)) fun i => by cases i <;> rfl

/-- There are enough names of memories for all tables. -/
theorem Item.exists_names (Ω : Type) [Finite Ω] : Nonempty (Item Ω ↪ List ℕ) := by
  have number (α : Type) [Finite α] : ∃ f : α → ℕ, Injective f :=
    let ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    ⟨fun a => e a, fun _ _ h => e.injective (Fin.ext h)⟩
  obtain ⟨f, bits⟩ := number (Ω → Bit)
  choose g tables using fun a b => number (Ω → Bits (Fin a) → Bits (Fin b))
  refine ⟨⟨fun | .bit x => [f x] | .table a b T => [a, b, g a b T], ?_⟩⟩
  rintro (x | ⟨a, b, T⟩) (y | ⟨a', b', T'⟩) h
  · exact congrArg _ (bits (List.cons.inj h).1)
  · exact absurd (congrArg List.length h) (by simp)
  · exact absurd (congrArg List.length h) (by simp)
  · obtain ⟨rfl, rfl, same⟩ : a = a' ∧ b = b' ∧ g a b T = g a' b' T' := by simpa using h
    rw [tables a b same]

/-- The solver can supply the oracles `O` and the input `x`. It spends `setup` steps at the start,
`a` times the cost of each classical query, and `A` gates in `Lq` layers for each query in
superposition. -/
def CanSupply (O : Situation Given → I.Oracles) (x : Situation Given → Bits In) (setup a A Lq : ℕ) :
    Prop :=
  ∃ K : Set (Item (Situation Given)),
    Prepares Prod.fst (bitsOf Prod.snd) setup K ∧ bitsOf x ⊆ K ∧
    (∀ k, ∃ n, Fintype.card (I.Query k) + n + Fintype.card (I.Answer k) ≤ a * I.cost k ∧
      ∀ (Ω : Type) (π : Ω → Situation Given) (K' : Set (Item Ω)), (∀ i ∈ K, i.pull π ∈ K') →
        Evaluates (fun ω => (π ω).1) K' n fun ω => O (π ω) k) ∧
    ∃ φ, Signs (W := BitsIn K) (A - 2 * Fintype.card (I.Answer I.hash)) (Lq - 2) φ ∧
      ∀ ω q y, φ ω.1 (fun g => g.1 ω) (q ⧺ y) = ∑ o, y o * O ω I.hash q o

/-- The instructions for a layer of `n` queries. There are none if `n = 0`. -/
theorem Gadget.exists_layer {W X Y : Type} [Fintype Y] {A Lq : ℕ}
    {φ : RandomFunction → Bits W → Bits (X ⊕ Y) → Bit}
    (gadget : Signs (A - 2 * Fintype.card Y) (Lq - 2) φ) (Q W' : Type) [Fintype Q] [DecidableEq Q]
    (w : W → W') (width : ℕ) : ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (e : Q ↪ Q'),
    ∀ n (registers : Fin n × (X ⊕ Y) ↪ Q), ∃ l : List (Instruction solverQueries W' Q'), n ≤ width →
      Light l (A * n) (Lq * min n 1) (n + 2 ^ 15 * A * n) ∧
      ∀ (R : RandomFunction) (s : State W') (H : Bits X → Bits Y),
        (∀ x y, φ R (s.wires ∘ w) (x ⧺ y) = ∑ o, y o * H x o) → ∀ f rest ψ,
        mean (fun _ => R) f (l ++ rest) s (beside e (blank e) ψ) =
          mean (fun _ => R) f rest s (beside e (blank e) (applyQueries H registers ψ)) := by
  obtain ⟨Ancilla, _, _, answers⟩ := Gadget.answers_queries gadget
  refine ⟨Q ⊕ Fin width × Ancilla, inferInstance, inferInstance, Embedding.inl, fun n registers => ?_⟩
  by_cases room : n ≤ width
  swap
  · exact ⟨[], fun h => (room h).elim⟩
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · refine ⟨[], fun _ => ⟨by constructor <;> simp, fun R s H _ f rest ψ => ?_⟩⟩
    rw [show applyQueries H registers ψ = ψ from funext fun z => by
      rw [applyQueries, extend_of_isEmpty, add_zero]]
    rfl
  obtain ⟨U, ⟨l, performs⟩, spec⟩ := answers Q W' w width n room registers
  refine ⟨l, fun _ => ⟨⟨performs.coherent, ?_, ?_, ?_⟩, fun R s H signs f rest ψ => by
    rw [performs.mean_eq, spec R s.wires H signs]⟩⟩
  · exact (Nat.cast_le (α := ℝ)).1 (performs.gates.trans (by push_cast; linarith))
  · rw [min_eq_right (Nat.succ_le_of_lt positive)]
    exact (Nat.cast_le (α := ℝ)).1 (performs.depth.trans (by push_cast; linarith))
  · exact (Nat.cast_le (α := ℝ)).1
      (performs.steps.trans (by
        push_cast
        linarith [(by positivity : (0 : ℝ) ≤ n), (by positivity : (0 : ℝ) ≤ n * A),
          (by positivity : (0 : ℝ) ≤ n * Fintype.card Y)]))

theorem Layout.Holds.stable {Ω V W Q Q' : Type} {A : Layout Ω V W Q Q'} {ω K s s'} (h : A.Holds ω K s)
    (same : A.program.SameOutside s s') : A.Holds ω K s'
  | .bit _, known => (same.1 _ fun _ => (A.wire_apart _ _).symm).trans (h _ known)
  | .table .., known => fun x o => by
    rw [same.2 _ fun _ => (A.memory_apart _ _).symm]
    exact h _ known x o

/-- The setup reads what the run is given, prepares, and hands the attacker her input. -/
theorem Prepares.setup [Fintype Given] [Fintype In] {V W Q Q' : Type} {n : ℕ} {K}
    {x : Situation Given → Bits In} (h : Prepares Prod.fst (bitsOf Prod.snd) n K) (input : bitsOf x ⊆ K)
    (A : Layout (Situation Given) (In ⊕ V) (Given ⊕ W) Q Q') (apart : ∀ a i, A.wire a ≠ inl i) :
    ∃ l : Steps (Given ⊕ W), l.cost ≤ Fintype.card Given + n + Fintype.card In ∧
      ∀ ω, A.program.pull (.start ω.2) = ⟨0, fun _ => []⟩ → A.Holds ω K (l.run ω.1 (.start ω.2)) ∧
        A.program.pull (l.run ω.1 (.start ω.2)) = .start (x ω) := by
  obtain ⟨l₁, cost₁, reads⟩ := A.exists_read Prod.snd inl apart
  obtain ⟨l₂, cost₂, prepares⟩ := h.steps A
  obtain ⟨l₃, cost₃, delivers⟩ := (Known.given (R := Prod.fst) input).deliver A inl
  refine ⟨l₁ ++ l₂ ++ l₃, by simp only [Steps.cost_append]; omega, fun ω blank => ?_⟩
  obtain ⟨learns, given⟩ := reads ω.1 ω (.start ω.2) rfl
  obtain ⟨holds, -, program⟩ := prepares ω _ given fun _ _ _ => congrFun learns.memory _
  obtain ⟨holds, written⟩ := delivers ω _ holds
  rw [Steps.run_append, Steps.run_append, written, program, learns.program, blank]
  refine ⟨holds, congrArg (State.mk · _) (eq_extend (y := x ω ⧺ 0) inl_injective (fun _ => rfl) ?_).symm⟩
  rintro (i | _) h
  exacts [(h i rfl).elim, rfl]

/-- **The run as a program of the solver.** Empty layers are dropped. -/
theorem CanSupply.program [Finite I.Kind] [Fintype Given] [Fintype In] {O : Situation Given → I.Oracles}
    {x : Situation Given → Bits In} {setup a A Lq : ℕ} (supply : CanSupply O x setup a A Lq)
    (slower : I.hashLayers ≤ Lq) {E : QuantumProgram I In Out} {r : Resources} (within : E.Within r) :
    ∃ M : QuantumProgram solverQueries Given Out,
      (∀ (ω : Situation Given) y, M.prob (fun _ => ω.1) ω.2 y = E.prob (O ω) (x ω) y) ∧
      M.gates ≤ r.plainGates + A * r.queries ∧
      M.classicalCost ≤ (Fintype.card Given + setup + Fintype.card In : ℕ) +
        (r.steps + a * r.asked + 2 ^ 15 * A * r.queries) ∧
      M.depth ≤ ((E.instructions.map plainLayers).sum : ℕ) + Lq * r.queries ∧
      I.hashLayers * M.depth ≤ Lq * r.depth := by
  obtain ⟨K, prepare, input, evaluates, φ, gadget, signs⟩ := supply
  -- The situation of a subroutine includes the query that it answers.
  let Ω := Situation Given × ∀ k, Bits (I.Query k)
  let Wire := Given ⊕ (In ⊕ E.Wire) ⊕ Scratch Ω
  let wire : Scratch Ω ↪ Wire := Embedding.inr.trans Embedding.inr
  let K' : Set (Item Ω) := {j | ∃ i ∈ K, i.pull Prod.fst = j}
  let width := (E.instructions.map Instruction.queryCount).sum
  have room (n registers) (h : .queries n registers ∈ E.instructions) : n ≤ width :=
    List.le_sum_of_mem (List.mem_map.2 ⟨_, h, rfl⟩)
  obtain ⟨Q', _, _, e, layers⟩ := Gadget.exists_layer gadget E.Qubit Wire
    (fun g => wire (inl fun ω => g.1 ω.1)) width
  choose layer layer_spec using layers
  obtain ⟨name⟩ := Item.exists_names (Situation Given × ∀ k, Bits (I.Query k))
  let p : Placement (In ⊕ E.Wire) Wire E.Qubit Q' :=
    ⟨Embedding.inl.trans Embedding.inr, ⟨(0 :: ·), fun _ _ h => (List.cons.inj h).2⟩, e⟩
  let during : Layout Ω _ _ _ _ :=
    ⟨p, wire, ⟨(1 :: name ·), fun _ _ h => name.injective (List.cons.inj h).2⟩,
      fun _ _ h => inr_ne_inl (inr.inj h), fun _ _ h => absurd (List.cons.inj h).1 Nat.one_ne_zero⟩
  let before : Layout (Situation Given) _ _ _ _ :=
    ⟨p, (Embedding.sumMap ⟨fun g (ω : Ω) => g ω.1, fun _ _ h => funext fun ω => congrFun h (ω, 0)⟩
      (.refl _)).trans wire, Embedding.trans ⟨_, Item.pull_injective 0⟩ during.memory,
      fun _ => during.wire_apart _, fun _ => during.memory_apart _⟩
  have held (ω : Ω) (s) (i : Item (Situation Given)) :
      during.Has ω s (i.pull Prod.fst) ↔ before.Has ω.1 s i := by cases i <;> rfl
  choose n cheap evaluates using evaluates
  choose ask ask_cost ask_spec using fun k (query : I.Query k → In ⊕ E.Wire)
      (answer : I.Answer k ↪ In ⊕ E.Wire) =>
    Known.subroutine (K := K') (u := fun ω : Ω => ω.2 k)
      (evaluates k Ω Prod.fst K' (fun i hi => ⟨i, hi, rfl⟩) (fun _ => .inl)
        (Known.given (u := fun ω : Ω => ω.2 k) fun _ => .inr)) during query answer
  obtain ⟨first, setup_cost, setup_spec⟩ := prepare.setup input before fun _ _ => inr_ne_inl
  let T : Translation I solverQueries (In ⊕ E.Wire) Wire E.Qubit Q' :=
    ⟨p, fun k query answer => (ask k query answer).map .classical, layer⟩
  refine ⟨{ Wire := (In ⊕ E.Wire) ⊕ Scratch Ω, Qubit := Q', output := p.wire ∘ E.output,
            instructions := first.map .classical ++ E.instructions.flatMap T.instruction },
    fun ω y => ?_, ?_⟩
  · obtain ⟨ready, start⟩ := setup_spec ω rfl
    have same := T.mean_eq (O := O ω) (O' := fun _ => ω.1)
      (f := fun s => if s.wires ∘ E.output = y then 1 else 0)
      (f' := fun s => if s.wires ∘ p.wire ∘ E.output = y then 1 else 0)
      (before.Holds ω K) E.instructions [] (fun _ _ => Layout.Holds.stable)
      (fun k query answer s ψ rest ready => by
        obtain ⟨queries, asked⟩ : ∃ q : ∀ k, Bits (I.Query k), (p.pull s).wires ∘ query = q k :=
          ⟨update 0 k ((p.pull s).wires ∘ query), by rw [update_self]⟩
        obtain ⟨holds, pull⟩ := ask_spec k query answer (ω, queries) s
          (by rintro _ ⟨i, hi, rfl⟩; exact (held _ _ i).2 (ready i hi)) asked
        exact ⟨_, fun i hi => (held (ω, queries) _ i).1 (holds _ ⟨i, hi, rfl⟩),
          pull.trans (congrArg (fun q => (p.pull s).write answer (O ω k q)) asked.symm), mean_steps ..⟩)
      (fun n registers h s ψ rest ready => (layer_spec n registers (room n registers h)).2 ω.1 s _
        (fun q y => (congrArg (φ ω.1 · _) (funext fun g => ready _ g.2)).trans (signs ω q y)) _ _ _)
      (fun _ _ _ => rfl) _ zeroState ready
    rw [List.append_nil, beside_zeroState, show T.pull _ = _ from start] at same
    exact (mean_steps ..).trans same
  · obtain ⟨gates, steps, depth, depth'⟩ := translation_costs T E.instructions (B := 2 ^ 15 * A) slower
      (fun k query answer => light_steps ((ask_cost k query answer).trans
        ((cheap k).trans (Nat.le_add_left _ _))))
      fun n registers h => (layer_spec n registers (room n registers h)).1
    have start := light_steps (I := solverQueries) (Q := Q') setup_cost
    simp only [QuantumProgram.gates, QuantumProgram.classicalCost, QuantumProgram.depth,
      List.map_append, List.sum_append, longestPhase_append start.coherent,
      Nat.le_zero.1 start.gates, Nat.le_zero.1 start.depth, Nat.zero_add]
    have times (c : ℕ) {u v : ℝ} (h : u ≤ v) : c * u ≤ c * v :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg c)
    refine ⟨(Nat.cast_le.2 gates).trans ?_, (Nat.cast_le.2 (Nat.add_le_add start.steps steps)).trans ?_,
      (Nat.cast_le.2 depth).trans ?_, le_trans (by exact_mod_cast depth') (times Lq within.depth)⟩ <;>
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    · exact add_le_add within.plainGates (times A within.queries)
    · have := within.steps
      unfold QuantumProgram.classicalCost at this
      linarith [times a within.asked, times A within.queries]
    · exact add_le_add le_rfl (times Lq within.queries)

end ShannonKEM.KEM.Simulation
