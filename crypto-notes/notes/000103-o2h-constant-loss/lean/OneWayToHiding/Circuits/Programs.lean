import OneWayToHiding.Definitions.Extractors
import OneWayToHiding.Circuits.Operations
import Shared.Probability.Basic

/-! # Running a program

A program that has not stopped has applied a linear operator to its state. So programs compose, and `Program.outputs` is a
distribution of total weight at most one. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q Q' : Type}

/-! ## Costs -/

section Costs
variable (p : Prices) (i : Instruction a b Q) (P P' : Program a b Q)

@[simp] theorem Program.cost_nil : Program.cost p ([] : Program a b Q) = 0 := rfl
@[simp] theorem Program.cost_cons : Program.cost p (i :: P) = i.cost p + P.cost p := by simp [Program.cost]
@[simp] theorem Program.cost_append : Program.cost p (P ++ P') = P.cost p + P'.cost p := by simp [Program.cost]

/-- The memory of a program is at most the total length of any family of arrays that includes its own. -/
theorem Program.memory_le_sum {ι : Type} (s : Finset ι) (m : ι → Access Q)
    (h : ∀ m', .apply (.access m') ∈ P → ∃ i ∈ s, m i = m') : P.memory ≤ ∑ i ∈ s, 2 ^ (m i).bits := by
  classical
  unfold Program.memory Circuit.memory
  refine le_trans (b := ∑ m' ∈ s.image m, 2 ^ m'.bits) (Finset.sum_le_sum_of_subset fun m' hm => ?_)
    (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
  simp only [List.mem_toFinset, List.mem_filterMap] at hm
  obtain ⟨o, ⟨i, hi, io⟩, om⟩ := hm
  cases i <;> cases o <;> simp_all

/-- The program makes no memory accesses except those of the circuit `C`, which is placed on the qubits `e`. -/
def Program.AccessesOf (P : Program a b Q') (e : Q ↪ Q') (C : Circuit a b Q) : Prop :=
  ∀ m', .apply (.access m') ∈ P → ∃ m, .access m ∈ C ∧ m.map e = m'

theorem Program.AccessesOf.append {P P' : Program a b Q'} {e : Q ↪ Q'} {C : Circuit a b Q} (h : P.AccessesOf e C)
    (h' : P'.AccessesOf e C) : Program.AccessesOf (P ++ P') e C := fun m hm => (List.mem_append.1 hm).elim (h m) (h' m)

theorem Program.AccessesOf.mono {P : Program a b Q'} {e : Q ↪ Q'} {C C' : Circuit a b Q} (h : P.AccessesOf e C)
    (sub : ∀ m, .access m ∈ C → .access m ∈ C') : P.AccessesOf e C' := fun m' hm =>
  let ⟨m, mem, eq⟩ := h m' hm
  ⟨m, sub m mem, eq⟩

theorem Program.AccessesOf.memory_le {P : Program a b Q'} {e : Q ↪ Q'} {C : Circuit a b Q} (h : P.AccessesOf e C) :
    P.memory ≤ C.memory := by
  refine Program.memory_le_sum P _ (Access.map e) fun m' hm => ?_
  obtain ⟨m, mem, eq⟩ := h m' hm
  exact ⟨m, by simp only [List.mem_toFinset, List.mem_filterMap]; exact ⟨_, mem, rfl⟩, eq⟩

end Costs

/-! ## The state of a program that has not stopped -/

variable [Fintype Q] [DecidableEq Q] (O side : Oracle a b) (S goal : Set (Bits a))

open Classical in
/-- What an instruction does to the state if the program goes on. -/
def Instruction.op : Instruction a b Q → Op (Q → Bool)
  | .apply o => o.op O side
  | .test w => onWires w (xorOracle fun x _ => decide (x ∈ S))
  | .outputIf q _ | .giveUpIf q => proj (· q = false)

/-- The probability that this instruction outputs an element of `goal`. -/
def Instruction.outputs (ψ : Ket (Q → Bool)) : Instruction a b Q → ℝ
  | .outputIf q register => outcomeProb ψ fun z => z q = true ∧ z ∘ register ∈ goal
  | _ => 0

def Program.op : Program a b Q → Op (Q → Bool)
  | [] => 1
  | i :: P => Program.op P * i.op O side S

@[simp] theorem Program.op_nil : Program.op O side S ([] : Program a b Q) = 1 := rfl

theorem Program.op_cons (i : Instruction a b Q) (P : Program a b Q) :
    Program.op O side S (i :: P) = P.op O side S * i.op O side S := rfl

theorem Program.op_append (P P' : Program a b Q) : Program.op O side S (P ++ P') = P'.op O side S * P.op O side S := by
  induction P with
  | nil => simp
  | cons i P ih => rw [List.cons_append, op_cons, ih, op_cons, Matrix.mul_assoc]

@[simp] theorem Program.outputs_nil (ψ : Ket (Q → Bool)) : Program.outputs O side S goal [] ψ = 0 := rfl

theorem Program.outputs_cons (i : Instruction a b Q) (P : Program a b Q) (ψ : Ket (Q → Bool)) :
    Program.outputs O side S goal (i :: P) ψ = i.outputs goal ψ + P.outputs O side S goal (i.op O side S *ᵥ ψ) := by
  cases i <;> simp only [Program.outputs, Instruction.outputs, Instruction.op, zero_add]

theorem Program.outputs_append (P P' : Program a b Q) (ψ : Ket (Q → Bool)) :
    Program.outputs O side S goal (P ++ P') ψ =
      P.outputs O side S goal ψ + P'.outputs O side S goal (P.op O side S *ᵥ ψ) := by
  induction P generalizing ψ with
  | nil => simp
  | cons i P ih => rw [List.cons_append, outputs_cons, ih, outputs_cons, op_cons, ← mulVec_mulVec, add_assoc]

/-- A program without tests does not know `S`. -/
theorem Program.outputs_of_no_test {P : Program a b Q} (noTest : ∀ w, .test w ∉ P) (ψ : Ket (Q → Bool)) :
    P.outputs O side S goal ψ = P.outputs O side ∅ goal ψ := by
  induction P generalizing ψ with
  | nil => rfl
  | cons i P ih =>
    rw [outputs_cons, outputs_cons, ih fun w mem => noTest w (.tail _ mem)]
    cases i with
    | test w => exact (noTest w (.head _)).elim
    | _ => rfl

/-! ## The output is a distribution -/

theorem Program.outputs_mono {goal goal' : Set (Bits a)} (h : goal ⊆ goal') (P : Program a b Q) (ψ : Ket (Q → Bool)) :
    P.outputs O side S goal ψ ≤ P.outputs O side S goal' ψ := by
  induction P generalizing ψ with
  | nil => rfl
  | cons i P ih =>
    rw [outputs_cons, outputs_cons]
    refine add_le_add ?_ (ih _)
    cases i with
    | outputIf q r => exact outcomeProb_mono ψ fun z hz => ⟨hz.1, h hz.2⟩
    | _ => rfl

theorem Program.outputs_union {goal goal' : Set (Bits a)} (h : Disjoint goal goal') (P : Program a b Q)
    (ψ : Ket (Q → Bool)) :
    P.outputs O side S (goal ∪ goal') ψ = P.outputs O side S goal ψ + P.outputs O side S goal' ψ := by
  induction P generalizing ψ with
  | nil => simp
  | cons i P ih =>
    have : i.outputs (goal ∪ goal') ψ = i.outputs goal ψ + i.outputs goal' ψ := by
      cases i with
      | outputIf q r =>
        simp only [Instruction.outputs, outcomeProb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        have (mem : z ∘ r ∈ goal) := Set.disjoint_left.1 h mem
        by_cases z q = true <;> by_cases z ∘ r ∈ goal <;> by_cases z ∘ r ∈ goal' <;> simp_all
      | _ => exact (add_zero _).symm
    simp only [outputs_cons, ih, this]; ring

theorem Program.outputs_nonneg (P : Program a b Q) (ψ : Ket (Q → Bool)) : 0 ≤ P.outputs O side S goal ψ := by
  induction P generalizing ψ with
  | nil => rfl
  | cons i P ih =>
    rw [outputs_cons]
    refine add_nonneg ?_ (ih _)
    cases i with
    | outputIf q r => exact outcomeProb_nonneg ..
    | _ => rfl

theorem Instruction.outputs_add_normSq_le (i : Instruction a b Q) (ψ : Ket (Q → Bool)) :
    i.outputs goal ψ + normSq (i.op O side S *ᵥ ψ) ≤ normSq ψ := by
  cases i <;> simp only [Instruction.outputs, Instruction.op, zero_add, ← outcomeProb_eq_normSq]
  case apply o => exact (IsIsometry.normSq_mulVec (o.isUnitary_op O side) ψ).le
  case test w =>
    rw [onWires_xorOracle_eq]
    exact ((isIsometry_basisMap (answer_involutive w _).injective).normSq_mulVec ψ).le
  case outputIf q r =>
    rw [← outcomeProb_add_not ψ (· q = false), add_comm]
    exact add_le_add le_rfl (outcomeProb_mono ψ fun z hz => by simp [hz.1])
  case giveUpIf q => exact outcomeProb_le_normSq ..

theorem Program.outputs_le_normSq (P : Program a b Q) (ψ : Ket (Q → Bool)) : P.outputs O side S goal ψ ≤ normSq ψ := by
  induction P generalizing ψ with
  | nil => exact normSq_nonneg ψ
  | cons i P ih =>
    rw [outputs_cons]
    exact (add_le_add le_rfl (ih _)).trans (i.outputs_add_normSq_le O side S goal ψ)

namespace Extractor
variable {A : Attacker a b} (E : Extractor A) (e : Environment A)

theorem outputs_eq : E.outputs e goal = E.program.ex fun P => P.outputs e.O e.side e.S goal (sideBySide e.start zeros) := rfl

theorem outputs_nonneg : 0 ≤ E.outputs e goal := E.program.ex_nonneg _ fun _ => Program.outputs_nonneg ..

theorem outputs_le_one : E.outputs e goal ≤ 1 :=
  (E.program.ex_mono fun _ => (Program.outputs_le_normSq ..).trans (e.start_isState.sideBySide (isState_ket _)).le).trans
    (E.program.ex_const 1).le

theorem outputs_mono {goal goal' : Set (Bits a)} (h : goal ⊆ goal') : E.outputs e goal ≤ E.outputs e goal' :=
  E.program.ex_mono fun _ => Program.outputs_mono _ _ _ h ..

theorem finds_le_detects (μ : Law (Setting A)) : E.finds μ ≤ E.detects μ :=
  μ.ex_mono fun _ => E.outputs_mono _ (Set.subset_univ _)

end Extractor
end OneWayToHiding
