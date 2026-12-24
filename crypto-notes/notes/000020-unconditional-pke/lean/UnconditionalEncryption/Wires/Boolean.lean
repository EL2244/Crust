import UnconditionalEncryption.Statements.Wires
import UnconditionalEncryption.Security.Boolean
import UnconditionalEncryption.Security.Quantum
import Superlinear.Wires.Boolean

/-!
# A Boolean adversary is a wired adversary

This tests the definition: the division into phases leaves the adversary all that she should have. The gates of her two Boolean
circuits are listed one after the other, all wires are classical, and a gate writes its value on both of its outputs.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Function Shared.Quantum Superlinear.Wires
open Superlinear (QWire WiredCircuit)

/-- A place for a Boolean circuit, with inputs `ι` and `s` gates, among the `n` gates of a wired circuit. -/
structure Wiring (ι : Type) (s : ℕ) (In : Type) (n : ℕ) : Type where
  input : ι → QWire In 0 n
  gate : Fin s → Fin n

namespace Wiring
variable {ι κ In : Type} {s n : ℕ} (W : Wiring ι s In n) (C : Gates ι κ s)

/-- Where a wire of the Boolean circuit is found when `t` of its gates have run. The later gates count as 0. -/
def wire (t : ℕ) : ι ⊕ F2 ⊕ Fin s → QWire In 0 n :=
  Sum.elim W.input (Sum.elim (.constant ∘ F2.toBool) fun g => if g.val < t then .gate (W.gate g) 0 else .constant false)

def reads (g : Fin s) (i : Fin 2) : QWire In 0 n := W.wire g (if i = 0 then C.left g else C.right g)

def output (k : κ) : QWire In 0 n := W.wire s (C.out k)

theorem wire_cases {t : ℕ} (P : QWire In 0 n → Prop) (input : ∀ i, P (W.input i)) (constant : ∀ b, P (.constant b))
    (gate : ∀ g, g.val < t → P (.gate (W.gate g) 0)) : ∀ v, P (W.wire t v)
  | .inl i => input i
  | .inr (.inl _) => constant _
  | .inr (.inr g) => iteInduction (gate g) fun _ => constant _

/-- The wires carry the values of the Boolean circuit on the input `x`. -/
structure Carries (x : ι → F2) (value : QWire In 0 n → Bool) : Prop where
  input : ∀ i, value (W.input i) = F2.toBool (x i)
  constant : ∀ b, value (.constant b) = b
  gate : ∀ g j, value (.gate (W.gate g) j) = F2.toBool (C.value x g)

namespace Carries
variable {W C} {x : ι → F2} {value : QWire In 0 n → Bool} (h : W.Carries C x value)
include h

theorem wire (t : ℕ) : ∀ v, value (W.wire t v) = F2.toBool (v.elim x (Sum.elim id fun g => if g.val < t then C.value x g else 0))
  | .inl i => h.input i
  | .inr (.inl _) => h.constant _
  | .inr (.inr g) => by
    simp only [Wiring.wire, Sum.elim_inr]
    split_ifs
    exacts [h.gate g 0, h.constant _]

theorem output (k : κ) : value (W.output C k) = F2.toBool (C.run x k) := by
  simp only [Wiring.output, h.wire, Fin.is_lt, ite_true, C.run_apply]

theorem reads (g : Fin s) (j : Fin 2) :
    F2.toBool (C.op g (F2.ofBool (value (W.reads C g 0))) (F2.ofBool (value (W.reads C g 1)))) = value (.gate (W.gate g) j) := by
  simp only [Wiring.reads, h.wire, F2.ofBool_toBool]
  rw [h.gate, C.value_eq x g]
  rfl

end Carries
end Wiring

variable {ℓ : ℕ} {S : Scheme ℓ}

namespace BooleanAdversary
variable (A : BooleanAdversary S)

/-- The first circuit reads the public key. -/
def firstWiring : Wiring (Fin S.pkLength) A.choose.1 (Fin S.pkLength ⊕ Fin S.ctLength) (A.choose.1 + A.guess.1) :=
  ⟨fun i => .input (.inl i), Fin.castAdd _⟩

/-- The second circuit comes after it, and reads its state and the ciphertext. -/
def secondWiring :
    Wiring (Fin A.stateLength ⊕ Fin S.ctLength) A.guess.1 (Fin S.pkLength ⊕ Fin S.ctLength) (A.choose.1 + A.guess.1) :=
  ⟨Sum.elim (fun i => A.firstWiring.output A.choose.2 (.inr i)) fun i => .input (.inr i), Fin.natAdd _⟩

theorem first_isEarly (t v) : IsEarly A.choose.1 (A.firstWiring.wire t v) :=
  A.firstWiring.wire_cases (IsEarly A.choose.1) (fun _ => trivial) (fun _ => trivial) (fun g _ => g.is_lt) v

theorem first_earlier (t v) : ∀ g j, A.firstWiring.wire t v = .gate g j → g.val < t :=
  A.firstWiring.wire_cases (fun w => ∀ g j, w = .gate g j → g.val < t) (by rintro _ _ _ ⟨⟩) nofun
    (by rintro g early _ _ ⟨⟩; exact early) v

theorem second_earlier (t v) : ∀ g j, A.secondWiring.wire t v = .gate g j → g.val < A.choose.1 + t := by
  refine A.secondWiring.wire_cases (fun w => ∀ g j, w = .gate g j → g.val < A.choose.1 + t) ?_ nofun ?_ v
  · rintro (i | i) g j same
    exacts [Nat.lt_add_right _ (A.first_earlier _ _ g j same), by cases same]
  · rintro g early _ _ ⟨⟩
    exact Nat.add_lt_add_left early _

end BooleanAdversary

/-- Every Boolean adversary is a wired adversary, with the same size and advantage. -/
theorem wires_simulate_boolean (A : BooleanAdversary S) :
    ∃ Q : WiredAdversary S, Q.size = A.size ∧ Q.advantage = A.advantage := by
  choose channel isChannel acts using fun op : F2 → F2 → F2 => exists_classical_channel
    (fun (u : Fin 2 → Bool) (_ : Fin 2) => F2.toBool (op (F2.ofBool (u 0)) (F2.ofBool (u 1)))) id fun _ _ _ => id
  let C : WiredCircuit (Fin S.pkLength ⊕ Fin S.ctLength) (F2 × Fin ℓ ⊕ Unit) :=
    { size := A.choose.1 + A.guess.1
      adviceQubits := 0, advice := dyad (fun _ => false) fun _ => false, isDensity := (isState_ket _).isDensity
      reads := Fin.addCases (A.firstWiring.reads A.choose.2) (A.secondWiring.reads A.guess.2)
      channel g := channel (Fin.addCases A.choose.2.op A.guess.2.op g), isChannel _ := isChannel _
      output := Sum.elim (A.firstWiring.output A.choose.2 ∘ .inl) (A.secondWiring.output A.guess.2)
      reads_earlier g i := by
        induction g using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]
        exacts [A.first_earlier _ _, A.second_earlier _ _]
      IsClassical _ := True, reads_once _ _ _ _ _ quantum := (quantum trivial).elim
      input_classical _ := trivial, constant_classical _ := trivial, output_classical _ := trivial }
  have early (g : Fin (A.choose.1 + A.guess.1)) (i) (first : g.val < A.choose.1) : IsEarly A.choose.1 (C.reads g i) := by
    obtain ⟨g, rfl⟩ : ∃ g', Fin.castAdd _ g' = g := ⟨⟨g, first⟩, rfl⟩
    simp only [C, Fin.addCases_left]
    exact A.first_isEarly _ _
  let Q : WiredAdversary S := ⟨C, A.choose.1, Nat.le_add_right _ _, early, fun _ _ => A.first_isEarly _ _⟩
  refine ⟨Q, rfl, ?_⟩
  suffices same : ∀ pk m c β, Q.prob pk m c β = A.strategy.prob pk m c β by
    rw [← A.advantage_strategy]
    simp only [WiredAdversary.advantage, Strategy.advantage, same]
  intro pk m c β
  -- Every wire has a certain value.
  let state := Sum.elim (fun i => A.choose.run pk (.inr i)) c
  let value : QWire (Fin S.pkLength ⊕ Fin S.ctLength) 0 (A.choose.1 + A.guess.1) → Bool
    | .input i => Sum.elim (F2.toBool ∘ pk) (F2.toBool ∘ c) i
    | .constant b => b
    | .advice _ => false
    | .gate g _ => F2.toBool (Fin.addCases (A.choose.2.value pk) (A.guess.2.value state) g)
  have first : A.firstWiring.Carries A.choose.2 pk value :=
    ⟨fun _ => rfl, fun _ => rfl, fun g _ => congrArg F2.toBool (Fin.addCases_left g)⟩
  have second : A.secondWiring.Carries A.guess.2 state value :=
    ⟨fun | .inl _ => first.output _ | .inr _ => rfl, fun _ => rfl, fun g _ => congrArg F2.toBool (Fin.addCases_right g)⟩
  refine (C.prob_of_values value rfl rfl (fun g => (acts _ _ _ rfl).trans (congrArg (fun u => dyad u u) ?_)) _).trans ?_
  · induction g using Fin.addCases <;> simp only [C, comp_apply, Fin.addCases_left, Fin.addCases_right]
    exacts [funext (first.reads _), funext (second.reads _)]
  · classical
    rw [Law.pr_pure]
    simp only [C, comp_apply, Sum.elim_inl, Sum.elim_inr, first.output, second.output, eq_toBool_iff, F2.ofBool_toBool,
      BooleanAdversary.strategy, ← ite_and]
    exact if_congr (and_congr_left' (by simp only [funext_iff, BooleanAdversary.message, Netlist.run, eq_comm])) rfl rfl

end UnconditionalEncryption
