import EKEM.Definitions.Assumption

/-! # Flowcharts with exits

Programs are put together from flowcharts that have several exits. We reason about them as Floyd did: a claim is
attached to every line, and the claim at a line follows from those at its successors. A claim has two parts, one about
the number of steps and one about the probability of the result. -/

noncomputable section
namespace EKEM
open Matrix Shared.Quantum

variable {Query Line Array Qubit Exit Exit' : Type}

/-! ## One instruction

An instruction has at most two outcomes. It saves cases to give every instruction two, which may be the same. -/

namespace Instr

def jumps (M : Memory Array) : Instr Query Line Array Qubit → Bool
  | .jump c _ => M c
  | _ => false

def outcome (H : Hash) (M : Memory Array) (b : Bool) : Instr Query Line Array Qubit → ℕ → Bool
  | .coin _ | .measure .. => padded [b]
  | .hash question _ => H (question.read M)
  | _ => padded []

/-- What happens to the qubits. -/
def act [Fintype Qubit] [DecidableEq Qubit] (H : Hash) (b : Bool) (ψ : Ket (Qubit → Bool)) :
    Instr Query Line Array Qubit → Ket (Qubit → Bool)
  | .gate g => g.op *ᵥ ψ
  | .measure q _ => proj (· q = b) *ᵥ ψ
  | .superposedHash _ _ wires => onWires wires (xorOracle fun x j => H (.ofFn x) j) *ᵥ ψ
  | _ => ψ

def weight : Instr Query Line Array Qubit → ℝ
  | .measure .. => 1
  | _ => 1 / 2

end Instr

namespace Machine

/-- An instruction of a solver, without the target of its jump. -/
abbrev Step (Array Qubit : Type) : Type := Instr Empty Empty Array Qubit

def price (o : Step Array Qubit) : ℕ := solverSteps o.operation

def Fits (o : Step Array Qubit) : Prop := ∀ s a b, o.operation = .query s a b → a ≤ 2 * maxQuery ∧ b ≤ 2 * maxQuery

/-- What is claimed about the rest of a run from some line on. -/
structure Claim (Array Qubit : Type) where
  /-- From this memory it takes at most so many steps. -/
  halts : Memory Array → ℕ → Prop
  mono : ∀ {M t u}, halts M t → t ≤ u → halts M u
  /-- From this memory and these qubits it succeeds with this probability. -/
  yields : Memory Array → Ket (Qubit → Bool) → ℝ → Prop

variable [Fintype Qubit] [DecidableEq Qubit]

/-- The claim `V₀` before the instruction follows from the claims after it, without and with a jump. -/
structure Follows (o : Step Array Qubit) (H : Hash) (input : ℕ → Bool) (V₀ : Claim Array Qubit)
    (V : Bool → Claim Array Qubit) : Prop where
  halts : ∀ M t, (∀ y, (V (o.jumps M)).halts (o.effect input y M) t) → V₀.halts M (price o + t)
  yields : ∀ M ψ (r : Bool → ℝ),
    (∀ b, (V (o.jumps M)).yields (o.effect input (o.outcome H M b) M) (o.act H b ψ) (r b)) →
      V₀.yields M ψ (o.weight * (r true + r false))

structure Chart (Array Qubit Exit : Type) : Type 1 where
  Line : Type
  [fintype : Fintype Line]
  step : Line → Step Array Qubit
  start : Line ⊕ Exit
  next : Line → Bool → Line ⊕ Exit

attribute [instance] Chart.fintype

/-- A relation between the claim at the entry and the claims at the exits, for each hash function and input. -/
abbrev Spec (Array Qubit Exit : Type) : Type :=
  Hash → (ℕ → Bool) → Claim Array Qubit → (Exit → Claim Array Qubit) → Prop

/-- Some flowchart of at most this size meets the specification. -/
def HasChart (size : ℕ) (spec : Spec Array Qubit Exit) : Prop :=
  ∃ C : Chart Array Qubit Exit, ∑ l, price (C.step l) ≤ size ∧ (∀ l, Fits (C.step l)) ∧
    ∀ H input (V : C.Line ⊕ Exit → Claim Array Qubit),
      (∀ l, Follows (C.step l) H input (V (.inl l)) fun b => V (C.next l b)) →
        spec H input (V C.start) fun e => V (.inr e)

namespace HasChart
variable {s t : ℕ} {P Q : Spec Array Qubit Exit}

theorem mono (h : HasChart s P) (le : s ≤ t) (imp : ∀ H input V₀ V, P H input V₀ V → Q H input V₀ V) : HasChart t Q :=
  let ⟨C, size, fits, spec⟩ := h
  ⟨C, size.trans le, fits, fun H input V hV => imp _ _ _ _ (spec H input V hV)⟩

theorem goto (e : Exit) : HasChart 0 fun _ _ (V₀ : Claim Array Qubit) V => V₀ = V e :=
  ⟨⟨Fin 0, Fin.elim0, .inr e, Fin.elim0⟩, le_of_eq rfl, fun l => l.elim0, fun _ _ _ _ => rfl⟩

theorem step (o : Step Array Qubit) (fits : Fits o) (exit : Bool → Exit) :
    HasChart (price o) fun H input V₀ V => Follows o H input V₀ fun b => V (exit b) :=
  ⟨⟨Fin 1, fun _ => o, .inl 0, fun _ b => .inr (exit b)⟩, (Fin.sum_univ_one _).le, fun _ => fits,
    fun _ _ _ h => h (0 : Fin 1)⟩

/-- The exits of the first chart that `wire` sends to `none` lead into the second. -/
theorem seq {P : Spec Array Qubit Exit'} (hP : HasChart s P) (wire : Exit' → Option Exit) (hQ : HasChart t Q) :
    HasChart (s + t) fun H input V₀ V => ∃ V', P H input V₀ (fun e => (wire e).elim V' V) ∧ Q H input V' V := by
  obtain ⟨C, sizeC, fitsC, specC⟩ := hP
  obtain ⟨D, sizeD, fitsD, specD⟩ := hQ
  let right : D.Line ⊕ Exit → (C.Line ⊕ D.Line) ⊕ Exit := Sum.map .inr id
  let left : C.Line ⊕ Exit' → (C.Line ⊕ D.Line) ⊕ Exit :=
    Sum.elim (fun l => .inl (.inl l)) fun e => (wire e).elim (right D.start) .inr
  refine ⟨⟨C.Line ⊕ D.Line, Sum.elim C.step D.step, left C.start,
    Sum.elim (fun l b => left (C.next l b)) fun l b => right (D.next l b)⟩,
    (Fintype.sum_sum_type _).trans_le (Nat.add_le_add sizeC sizeD), Sum.rec fitsC fitsD, fun H input V hV =>
    ⟨V (right D.start), ?_, specD H input (fun l => V (right l)) fun l => hV (.inr l)⟩⟩
  have := specC H input (fun l => V (left l)) fun l => hV (.inl l)
  refine (congrArg (P H input _) (funext fun e => ?_)).mp this
  change V ((wire e).elim _ _) = _
  cases wire e <;> rfl

/-- A flowchart each of whose lines is an instruction followed by a smaller chart. -/
theorem flowchart [Fintype Line] (head : Line → Step Array Qubit) (fits : ∀ l, Fits (head l))
    (start : Option Line) (target : Line → Option Line) {size : Line → ℕ} {P : Line → Spec Array Qubit (Option Line)}
    (h : ∀ l, HasChart (size l) (P l)) :
    HasChart (∑ l, (price (head l) + size l)) fun H input V₀ (V₁ : Unit → Claim Array Qubit) =>
      ∃ V : Option Line → Claim Array Qubit, V start = V₀ ∧ V none = V₁ () ∧ ∀ l, ∃ V',
        Follows (head l) H input (V (some l)) (fun b => bif b then V (target l) else V') ∧ P l H input V' V := by
  choose C sizeC fitsC specC using h
  let All := Line ⊕ Σ l, (C l).Line
  let entry (l : Option Line) : All ⊕ Unit := l.elim (.inr ()) fun l => .inl (.inl l)
  let inner (l : Line) : (C l).Line ⊕ Option Line → All ⊕ Unit := Sum.elim (fun k => .inl (.inr ⟨l, k⟩)) entry
  refine ⟨⟨All, Sum.elim head fun k => (C k.1).step k.2, entry start,
    Sum.elim (fun l b => bif b then entry (target l) else inner l (C l).start)
      fun k b => inner k.1 ((C k.1).next k.2 b)⟩, ?_, Sum.rec fits fun k => fitsC k.1 k.2, fun H input V hV =>
    ⟨fun l => V (entry l), rfl, rfl, fun l => ⟨V (inner l (C l).start), ?_,
      specC l H input (fun k => V (inner l k)) fun k => hV (.inr ⟨l, k⟩)⟩⟩⟩
  · refine (Fintype.sum_sum_type _).trans_le ?_
    rw [Fintype.sum_sigma, Finset.sum_add_distrib]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun l _ => sizeC l) _
  · exact (congrArg (Follows _ H input _) (funext fun b => by cases b <;> rfl)).mp (hV (.inl l))

end HasChart

end Machine
end EKEM
