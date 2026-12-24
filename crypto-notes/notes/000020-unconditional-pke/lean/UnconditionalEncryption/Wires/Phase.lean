import UnconditionalEncryption.Statements.Channels
import Superlinear.Wires.FourQubits

/-!
# Some consecutive gates of a wired circuit, as channels

The companion note 000139 runs a whole wired circuit on a register with a qubit for each wire. At every time, the register holds a view
of the circuit's `history`. An adversary needs a little more: her first phase runs on a register that lacks the ciphertext, and her
second phase runs after a measurement. So here we run any stretch of the gates, on any register that has their wires, given the
outcome of measuring some earlier wires.
-/

noncomputable section
namespace UnconditionalEncryption
open Function Matrix Shared.Quantum Superlinear.Wires
open Superlinear (WiredCircuit IsChannelOn)

/-! ## The outcome of a measurement -/

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- What is left of `ρ` when a measurement has found that `F` holds. -/
def given (F : X → Prop) (ρ : Op X) : Op X := proj F * ρ * proj F

open Classical in
theorem given_apply (F : X → Prop) (ρ : Op X) (y z : X) : given F ρ y z = if F y ∧ F z then ρ y z else 0 := by
  by_cases hy : F y <;> by_cases hz : F z <;> simp [given, proj, diagonal_mul, mul_diagonal, hy, hz]

theorem ne_zero_of_given {F : X → Prop} {ρ : Op X} {y z : X} (occurs : given F ρ y z ≠ 0) : ρ y z ≠ 0 :=
  fun zero => occurs (by simp [given_apply, zero])

theorem given_true (ρ : Op X) : given (fun _ => True) ρ = ρ := by
  ext y z
  simp [given_apply]

/-- To test `G` after a map is to test `F` before it, if the map never changes the answer. -/
theorem given_expand {F : X → Prop} {G : Y → Prop} (ρ : Op X) {M : X → X → Op Y}
    (keeps : ∀ y z u v, M y z u v ≠ 0 → (G u ∧ G v ↔ F y ∧ F z)) : given G (expand ρ M) = expand (given F ρ) M := by
  classical
  ext u v
  have term (y z) : given F ρ y z * M y z u v = if G u ∧ G v then ρ y z * M y z u v else 0 := by
    by_cases zero : M y z u v = 0
    · simp [zero]
    · simp [given_apply, keeps y z u v zero]
  rw [given_apply]
  simp only [expand_apply, term]
  split_ifs <;> simp

theorem given_relabel (G : Y → Prop) (f : X → Y) (ρ : Op X) : given G (relabel f ρ) = relabel f (given (G ∘ f) ρ) :=
  given_expand ρ fun y z u v occurs => by
    rw [dyad_apply, ite_ne_right_iff] at occurs
    rw [occurs.1.1, occurs.1.2, Function.comp_apply, Function.comp_apply]

theorem expectation_relabel (G : Y → Prop) [DecidablePred G] (f : X → Y) (ρ : Op X) :
    expectation (proj G) (relabel f ρ) = (∑ y, ∑ z, if G (f y) ∧ f y = f z then ρ y z else 0).re := by
  have diagonal (a b) : (proj G * dyad a b).trace = if G a ∧ a = b then 1 else 0 := by
    by_cases same : a = b <;> simp [Matrix.trace, proj, dyad_apply, ite_and, same]
  simp only [expectation, relabel, expand, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, diagonal, mul_ite,
    mul_one, mul_zero]

end

/-! ## A register for some of the wires -/

variable {In Out ι : Type} {C : WiredCircuit In Out} (wire : ι ↪ C.Wire)

/-- What the register holds when `t` gates have run and the wires carry `y`. Its qubit `i` stands for `wire i`. -/
def view (t : ℕ) (y : C.Wire → Bool) : ι → Bool := C.remaining t y ∘ wire

/-- A classical wire is never used up. -/
theorem view_of_classical {i : ι} {w : C.Wire} (stands : wire i = w) (classical : C.IsClassical w) (t y) :
    view wire t y i = y w := by
  rw [view, Function.comp_apply, stands]
  exact ite_eq_right fun ⟨_, _, quantum, _⟩ => quantum classical

variable [Fintype ι] [DecidableEq ι]

/-- One channel on four qubits keeps the register in step with a gate whose wires it has. -/
theorem exists_step (g : Fin C.size) (has : ∀ i, C.reads g i ∈ Set.range wire ∧ C.writes g i ∈ Set.range wire) :
    ∃ gate, IsChannelOn 4 gate ∧ C.KeepsStep (view wire) g gate := by
  choose r reads using fun i => (has i).1
  obtain ⟨o, writes⟩ : ∃ o : Fin 2 ↪ ι, o.trans wire = C.writes g := by
    choose o writes using fun i => (has i).2
    exact ⟨⟨o, fun i j same => (C.writes g).injective (by rw [← writes, same, writes])⟩, Embedding.ext writes⟩
  obtain ⟨gate, small, acts⟩ := exists_local_readsAndWrites (C.isChannel g) r o (used := C.UsesUp g ∘ wire)
    fun _ used => used.2.imp fun j same => wire.injective ((reads j).trans same)
  have intact (y) : view wire g y ∘ r = y ∘ C.reads g := by
    rw [← C.remaining_reads g y, ← funext reads]
    rfl
  have next (p y) : view wire (g + 1) (overwrite (C.writes g) p y) = overwrite o p (reset (C.UsesUp g ∘ wire) (view wire g y)) := by
    rw [view, C.remaining_succ, ← writes, overwrite_trans_comp]
    rfl
  refine ⟨gate, small, fun y z blank => ?_⟩
  have fresh : view wire g y ∘ o = view wire g z ∘ o := funext fun j => by
    simp only [view, WiredCircuit.remaining, Function.comp_apply, reset_eq_iff]
    exact fun _ => congrFun (writes ▸ blank : y ∘ o.trans wire = z ∘ o.trans wire) j
  simp only [acts _ _ fresh, written, intact, next]

variable [Fintype In]

/-- In every term of the history, the input wires carry the input. -/
theorem inputs_eq {x t y z} (occurs : C.history x t y z ≠ 0) : y ∘ .input = x ∧ z ∘ .input = x :=
  (ite_ne_right_iff.1 (left_ne_zero_of_mul occurs)).1.imp And.left And.left

variable [DecidableEq In]

/-- **The gates from `s` to `t` are as many channels on four qubits.** These take the history at the time `s` to the history at the
time `t`, also given an outcome `F` that concerns only the wires written before. -/
theorem exists_phase {s t : ℕ} (later : s ≤ t) (le : t ≤ C.size)
    (has : ∀ g i, g.val < t → C.reads g i ∈ Set.range wire ∧ C.writes g i ∈ Set.range wire) :
    ∃ phase : ChannelCircuit 4 ι, s + phase.length = t ∧ ∀ x (F : (C.Wire → Bool) → Prop),
      (∀ g p y, s ≤ g.val → (F (overwrite (C.writes g) p y) ↔ F y)) →
      phase.run (relabel (view wire s) (given F (C.history x s))) = relabel (view wire t) (given F (C.history x t)) := by
  classical
  induction t, later using Nat.le_induction with
  | base => exact ⟨[], rfl, fun _ _ _ => rfl⟩
  | succ t later ih =>
    let g : Fin C.size := ⟨t, le⟩
    obtain ⟨phase, length, runs⟩ := ih (by omega) fun g i early => has g i (by omega)
    obtain ⟨gate, small, step⟩ := exists_step wire g fun i => has g i t.lt_succ_self
    refine ⟨phase ++ [⟨gate, small⟩], by rw [List.length_append, ← length]; rfl, fun x F old => ?_⟩
    -- The gate does not change the outcome.
    have history := (congrArg (given F) (C.history_succ x g)).trans <| given_expand (F := F) _ fun y z u v occurs => by
      rw [written_apply, ite_ne_right_iff] at occurs
      have kept {y u} (same : AgreeOutside (C.writes g) u y) : F u ↔ F y := by
        rw [(eq_overwrite_iff (C.writes g) _ u y).2 ⟨same, rfl⟩]
        exact old g _ y later
      rw [kept occurs.1.1, kept occurs.1.2]
    have last (ρ) : ChannelCircuit.run (phase ++ [⟨gate, small⟩]) ρ = gate (phase.run ρ) := List.foldl_append
    rw [last, runs x F old, history]
    simp only [relabel, written, map_expand (Superlinear.Sanity.isChannel_gate small).hasKraus, expand_expand, dyad_expand]
    refine expand_congr fun y z occurs => step y z ?_
    -- It finds its output wires blank.
    have blank := C.factor_ne_zero (ne_zero_of_given occurs) g
    rw [WiredCircuit.factor, ite_eq_right (Nat.lt_irrefl _), dyad_apply, ite_ne_right_iff] at blank
    exact blank.1.1.trans blank.1.2.symm

end UnconditionalEncryption
