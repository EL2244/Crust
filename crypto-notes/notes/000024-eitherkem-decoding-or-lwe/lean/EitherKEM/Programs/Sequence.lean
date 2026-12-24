import EitherKEM.Programs.Classical
/-!
# One program after another

Let the last input bit of a program `M` come from a gate, or from another program that reads some of the other input
bits. The whole is again a program, and the costs add.
-/
noncomputable section
namespace EitherKEM.Sequence
open Classical Function Sum ShannonKEM.KEM Shared.Quantum
open ShannonKEM (Bit Bits)
variable {I : QuantumInterface} {W W' Q Q' U V ι κ Out : Type}

/-! ## Moving a program to other wires, memories and qubits -/

def moving (p : Placement W W' Q Q') : Translation I I W W' Q Q' where
  toPlacement := p
  ask k query answer := [.classical (.ask k (p.wire ∘ query) (answer.trans p.wire))]
  queries n registers := [.queries n (registers.trans p.qubit)]

def moved (p : Placement W W' Q Q') (l : List (Instruction I W Q)) : List (Instruction I W' Q') :=
  l.flatMap (moving p).instruction

theorem moved_classicalCost (p : Placement W W' Q Q') (l : List (Instruction I W Q)) :
    ((moved p l).map Instruction.classicalCost).sum ≤ (l.map Instruction.classicalCost).sum := by
  refine sum_flatMap_le fun i _ => ?_
  rcases i with (_ | _ | _ | _) | ⟨_ | _, _⟩ | _ | ⟨_ | _, _, _⟩ | _ | _ <;>
    simp [Translation.instruction, moving, Instruction.classicalCost, Step.cost, Placement.layer, comp_def]

theorem moved_gates (p : Placement W W' Q Q') (l : List (Instruction I W Q)) :
    ((moved p l).map Instruction.gateCount).sum ≤ (l.map Instruction.gateCount).sum := by
  refine sum_flatMap_le fun i _ => ?_
  rcases i with (_ | _ | _ | _) | ⟨_ | _, _⟩ | _ | ⟨_ | _, _, _⟩ | _ | _ <;>
    simp [Translation.instruction, moving, Instruction.gateCount, Placement.layer]

theorem mean_moved [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] (p : Placement W W' Q Q') {O : I.Oracles}
    {f : State W → ℝ} {f' : State W' → ℝ} (l) {tail} {s : State W'}
    (last : ∀ s' ψ, p.SameOutside s s' → mean O f' tail s' ψ = normSq (ι := Bits Q') ψ * f (p.pull s')) :
    mean O f' (moved p l ++ tail) s zeroState = mean O f l (p.pull s) zeroState := by
  have stable (s₁ s₂) (h₁ : p.SameOutside s s₁) (h₂ : p.SameOutside s₁ s₂) : p.SameOutside s s₂ :=
    ⟨fun w out => (h₂.1 w out).trans (h₁.1 w out), fun a out => (h₂.2 a out).trans (h₁.2 a out)⟩
  rw [← beside_zeroState p.qubit]
  exact (moving p).mean_eq (p.SameOutside s) l tail stable
    (fun _ _ answer s₁ _ _ same =>
      ⟨_, stable _ _ same (p.sameOutside_write s₁ answer _), p.pull_write s₁ answer _, rfl⟩)
    (fun _ registers _ s₁ ψ rest _ =>
      congrArg (mean O f' rest s₁) (applyQueries_beside (isOutside_blank p.qubit) _ registers ψ))
    last s zeroState ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Two places -/

/-- The input, the bit that is passed on, and the other wires of the later and the earlier program. -/
abbrev JointWire (ι U V : Type) : Type := ι ⊕ (Unit ⊕ U) ⊕ V

def later (V Q' : Type) : Placement ((ι ⊕ Unit) ⊕ U) (JointWire ι U V) Q (Q ⊕ Q') where
  wire := ⟨(inl ⧺ inr ∘ inl ∘ inl) ⧺ inr ∘ inl ∘ inr, by rintro ((_ | _) | _) ((_ | _) | _) <;> simp⟩
  memory := ⟨(0 :: ·), fun _ _ same => (List.cons.inj same).2⟩
  qubit := .inl

def earlier (ι U Q : Type) : Placement V (JointWire ι U V) Q' (Q ⊕ Q') where
  wire := Embedding.inr.trans .inr
  memory := ⟨(1 :: ·), fun _ _ same => (List.cons.inj same).2⟩
  qubit := .inr

/-- The earlier program does not disturb the later one. -/
theorem undisturbed {s s' : State (JointWire ι U V)} (same : (earlier (Q' := Q') ι U Q).SameOutside s s') :
    (later (Q := Q) V Q').pull s' = (later (Q := Q) V Q').pull s :=
  congrArg₂ State.mk (funext fun
      | inl (inl _) => same.1 _ fun _ => inr_ne_inl
      | inl (inr _) | inr _ => same.1 _ fun _ wrong => inr_ne_inl (inr_injective wrong))
    (funext fun a => same.2 (0 :: a.1, a.2) fun _ wrong => Nat.one_ne_zero (List.cons.inj wrong).1)

theorem later_start (x : Bits ι) : (later (U := U) (Q := Q) V Q').pull (.start x) = .start (x ⧺ 0) :=
  congrArg (State.mk · _) (funext fun | inl (inl _) | inl (inr _) | inr _ => rfl)

/-- A gate writes the last input bit of `M`, and `M` runs. -/
def ending (M : QuantumProgram I (ι ⊕ Unit) Out) (Q' : Type) (op : Bit → Bit → Bit) (a b : JointWire ι M.Wire V) :
    List (Instruction I (JointWire ι M.Wire V) (M.Qubit ⊕ Q')) :=
  .classical (.gate op a b (inr (inl (inl ())))) :: moved (later V Q') M.instructions

theorem mean_ending [Fintype Q'] [DecidableEq Q'] (M : QuantumProgram I (ι ⊕ Unit) Out) (O op a b y) {x : Bits ι}
    {s : State (JointWire ι M.Wire V)} (untouched : (later (Q := M.Qubit) V Q').pull s = .start (x ⧺ 0)) :
    mean O (fun s => if s.wires ∘ (later (Q := M.Qubit) V Q').wire ∘ M.output = y then 1 else 0)
      (ending M Q' op a b) s zeroState = M.prob O (x ⧺ fun _ => op (s.wires a) (s.wires b)) y := by
  rw [ending, mean_classical, ← List.append_nil (moved ..)]
  refine (mean_moved _ (f := fun s => if s.wires ∘ M.output = y then 1 else 0) _ fun _ _ _ => by rfl).trans
    (congrArg (mean O _ _ · _) ?_)
  refine ((later V Q').pull_write s (fun _ : Unit => inl (inr ())) fun _ => op (s.wires a) (s.wires b)).trans ?_
  rw [untouched]
  refine congrArg (State.mk · _) (funext ?_)
  rintro ((_ | _) | _)
  exacts [extend_outside _ _ (by simp), Injective.extend_apply (fun _ _ _ => rfl) _ _ (), extend_outside _ _ (by simp)]

end EitherKEM.Sequence

/-! ## The two sequences -/

namespace EitherKEM
open Classical Function Sum Sequence ShannonKEM.KEM
open ShannonKEM (Bit)
variable {I : QuantumInterface} {ι κ Out : Type}

theorem exists_after_gate (M : QuantumProgram I (ι ⊕ Unit) Out) (op : Bit → Bit → Bit) (a b : ι) :
    ∃ M' : QuantumProgram I ι Out, M'.classicalCost ≤ 1 + M.classicalCost ∧ M'.gates ≤ M.gates ∧
      ∀ O x, M'.prob O x = M.prob O (x ⧺ fun _ => op (x a) (x b)) :=
  ⟨{ Wire := (Unit ⊕ M.Wire) ⊕ Unit, Qubit := M.Qubit ⊕ Unit, instructions := ending M Unit op (inl a) (inl b)
     output := (later (Q := M.Qubit) Unit Unit).wire ∘ M.output },
    Nat.add_le_add_left (moved_classicalCost ..) 1, (Nat.zero_add _).trans_le (moved_gates ..),
    fun O x => funext fun y => mean_ending M O op _ _ y (later_start x)⟩

theorem exists_after_program [Fintype κ] (M : QuantumProgram I (ι ⊕ Unit) Out) (T : QuantumProgram I κ Unit)
    (source : κ → ι) : ∃ M' : QuantumProgram I ι Out,
      M'.classicalCost ≤ Fintype.card κ + (T.classicalCost + (1 + (1 + M.classicalCost))) ∧
      M'.gates ≤ T.gates + M.gates ∧ ∀ O x y, M'.prob O x y =
        M.prob O (x ⧺ 0) y + (M.prob O (x ⧺ 1) y - M.prob O (x ⧺ 0) y) * T.accepts O (x ∘ source) := by
  let p : Placement (κ ⊕ T.Wire) _ T.Qubit _ := earlier ι M.Wire M.Qubit
  obtain ⟨copy, cost, copies⟩ := exists_copy I (inl ∘ source) (Embedding.inl.trans p.wire) fun _ _ => inr_ne_inl
  let last := ending M T.Qubit (fun a _ => a) (p.wire (T.output ())) (p.wire (T.output ()))
  have total {α : Type} {a b c : List α} (w : α → ℕ) :
      ((a ++ (b ++ c)).map w).sum = (a.map w).sum + ((b.map w).sum + (c.map w).sum) := by
    simp only [List.map_append, List.sum_append]
  refine ⟨{ Wire := (Unit ⊕ M.Wire) ⊕ κ ⊕ T.Wire, Qubit := M.Qubit ⊕ T.Qubit
            instructions := copy.map .classical ++ (moved p T.instructions ++ .restart :: last)
            output := (later (Q := M.Qubit) _ T.Qubit).wire ∘ M.output }, ?_, ?_, fun O x y => ?_⟩
  · exact (total _).trans_le (Nat.add_le_add (classicalCost_steps cost) (Nat.add_le_add (moved_classicalCost ..)
      (Nat.add_le_add_left (Nat.add_le_add_left (moved_classicalCost ..) 1) 1)))
  · refine (total _).trans_le ?_
    rw [count_quantum (fun _ => rfl), Nat.zero_add]
    exact Nat.add_le_add (moved_gates ..) (((Nat.zero_add _).trans (Nat.zero_add _)).trans_le (moved_gates ..))
  let s : State (JointWire ι M.Wire _) := (State.start x).write (p.wire ∘ inl) (x ∘ source)
  have starts : p.pull s = .start (x ∘ source) := (p.pull_write ..).trans <| congrArg (State.mk · _) <|
    funext fun | inl k => inl_injective.extend_apply _ _ k | inr _ => extend_outside _ _ fun _ => inl_ne_inr
  have either : ∀ b : Bit, M.prob O (x ⧺ fun _ => b) y =
      M.prob O (x ⧺ 0) y + (M.prob O (x ⧺ 1) y - M.prob O (x ⧺ 0) y) * if b = 1 then 1 else 0
    | 0 => by rw [ite_eq_right (by decide), mul_zero, add_zero]; rfl
    | 1 => by rw [ite_eq_left rfl, mul_one, add_sub_cancel]; rfl
  calc _ = mean O _ (moved p T.instructions ++ .restart :: last) s zeroState :=
        (mean_steps ..).trans (congrArg (mean O _ _ · _) (copies O _))
    _ = mean O (fun s => M.prob O (x ⧺ fun _ => s.wires (T.output ())) y) T.instructions (p.pull s) zeroState :=
        mean_moved p _ fun s' ψ same => congrArg (_ * ·) <| mean_ending M O _ _ _ y <|
          (undisturbed same).trans ((undisturbed (p.sameOutside_write ..)).trans (later_start x))
    _ = _ := by
      simp only [starts, either]
      rw [mean_add, mean_const, mean_const_mul, normSq_zeroState, one_mul, accepts_eq_mean]

end EitherKEM
