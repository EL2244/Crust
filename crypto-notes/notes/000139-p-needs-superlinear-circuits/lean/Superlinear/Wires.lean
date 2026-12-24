import Superlinear.Main
import Superlinear.Statements.Wires
import Superlinear.Wires.FourQubits
import Superlinear.Wires.TwoQubits
import Superlinear.Wires.Boolean

/-! # The bounds for the circuits of Definition 7.2

With a qubit for each wire, a gate is a channel on the two wires that it reads and the two that it writes
(`Wires/FourQubits.lean`). A channel on four qubits is a unitary on twelve, so the bounds of `Main.lean` apply with no
loss.

The other two comparisons (`Wires/TwoQubits.lean` and `Wires/Boolean.lean`) are not needed for this. They test the
definition, and show that it leaves out no circuit that it should allow. -/

noncomputable section
namespace Superlinear
open Complexity Function

variable {α β : Type} [Bits α] [Bits β]

theorem HasWiredCirc.hasChannelCirc {f : α → Law β} {s : ℕ} (h : HasWiredCirc f s) : HasChannelCirc 4 f s := by
  classical
  letI := Fintype.ofFinite (Idx α)
  obtain ⟨C, size, outcome⟩ := h
  obtain ⟨a, advice, gates, output, density, small, length, same⟩ := C.exists_channels
  exact ⟨a, advice, gates, output, density, small, length.trans_le size, fun x E => (outcome x E).trans (same _ E)⟩

theorem wires_add_nothing : WiresAddNothing := fun _ _ _ _ _ =>
  ⟨fun _ => .of_hasCirc, fun _ => HasChannelCirc.hasWiredCirc, fun _ => HasWiredCirc.hasChannelCirc⟩

/-- The numbers `C.prob x E` are the probabilities of a distribution, which as many unitaries on twelve qubits
produce. -/
theorem WiredCircuit.exists_law {β : Type} [Strings β] (C : WiredCircuit (Idx α) (Idx β)) :
    ∃ f : α → Law β, HasQuantumCirc 12 f C.size ∧ ∀ x E, (f x).pr (fun y => E (bitsOf y)) = C.prob (bitsOf x) E := by
  classical
  letI := Fintype.ofFinite (Idx α)
  have onto : Surjective (bitsOf : β → _) := fun output =>
    (Strings.bijective.2 fun i => if output i then 1 else 0).imp fun y same => funext fun i => by
      rw [bitsOf, show bit i y = _ from congrFun same i]
      cases output i <;> rfl
  obtain ⟨a, advice, gates, output, density, small, length, same⟩ := C.exists_channels
  obtain ⟨f, outcome⟩ := Sanity.every_circuit_counts (α := α) onto density gates small output
  exact ⟨f, HasChannelCirc.hasQuantumCirc ⟨a, advice, gates, output, density, small, length.le, outcome⟩,
    fun x E => (outcome x E).trans (same _ E).symm⟩

/-- A bound for unitaries on twelve qubits is a bound for wired circuits. -/
theorem NeedsMoreThan.wired {β : Type} [Strings β] {task : α → β → Prop} {bound : ℝ} (h : NeedsMoreThan 12 task bound)
    (C : WiredCircuit (Idx α) (Idx β)) (solves : C.Solves task) : bound < C.size := by
  obtain ⟨f, circuit, outcome⟩ := C.exists_law
  have faithful : Injective (bitsOf : β → _) := fun y z same => Strings.bijective.1 <| funext fun i =>
    (by decide : ∀ b c : F2, decide (b = 1) = decide (c = 1) → b = c) _ _ (congrFun same i)
  refine h.quantum f _ circuit fun x => (solves x).trans ?_
  rw [← outcome]
  exact (f x).pr_mono fun y ⟨_, right, same⟩ => faithful same ▸ right

theorem NoPredictor.wired {t w κ : ℕ} {ε : ℝ} (h : NoPredictor 12 t w κ ε) (labels : Lists t w (2 * w))
    (C : WiredCircuit _ _) (small : C.size ≤ κ * (t * w * 2 ^ w)) : meanCorrelation labels C.bias < ε := by
  obtain ⟨guess, circuit, outcome⟩ := C.exists_law (β := F2)
  have bias : C.bias = fun x => (guess x).ex bitSign := funext fun x => by
    refine (congrArg₂ (· - ·) (outcome x (· () = false)) (outcome x (· () = true))).symm.trans ?_
    rw [Law.pr, Law.pr, ← Law.ex_sub]
    refine congrArg _ (funext fun b => ?_)
    obtain rfl | rfl := F2.eq_zero_or_one b <;> simp [bitsOf, bit]
  exact bias ▸ h.quantum labels guess (circuit.mono small)

/-- **Theorems 1.1, 1.2, 1.3 and 7.4, in the paper's own model of quantum circuits.** -/
theorem wired_bounds : WiredBounds := by
  refine ⟨?language, ?sorting, ?solving, ?guessing⟩
  case language =>
    have ⟨explicit, c, pos, hard⟩ := lookupParity_is_hard
    exact ⟨explicit, c, pos, (hard 12).mono fun _ needs => needs.wired⟩
  case sorting =>
    have ⟨c, pos, hard⟩ := sorting_is_hard
    exact ⟨c, pos, (hard 12).mono fun _ needs => needs.wired⟩
  case solving =>
    have ⟨A, explicit, sparse, c, pos, hard⟩ := solving_is_hard
    exact ⟨A, explicit, sparse, c, pos, (hard 12).mono fun _ needs => needs.wired⟩
  case guessing =>
    have ⟨δ, pos, hard⟩ := guessing_is_hard 3
    exact ⟨δ, pos, (hard 12).mono fun _ ⟨d, w, hd, hw, long, hdw, short, noPredictor⟩ =>
      ⟨d, w, hd, hw, long, hdw, short, fun t ht => (noPredictor t ht).wired⟩⟩

end Superlinear
