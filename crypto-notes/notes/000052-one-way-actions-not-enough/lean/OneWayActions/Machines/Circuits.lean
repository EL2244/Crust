import OneWayActions.Machines.Compile
import Shared.Complexity.Boolean.Compose

/-!
# From straight-line programs to circuits

Each instruction is one gate. So whatever unrolls into a program has circuits of polynomial size.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

variable {O : Oracle} {α ι : Type}

/-- An instruction is one gate, whose number of inputs is less than the length of the instruction. -/
theorem Instruction.exists_gate (i : Instruction) {S : ℕ} (short : (enc i).size ≤ S) :
    ∃ g : (ℕ → Bool) → Bool, InSize (.oracle O S) g 1 ∧ ∀ w : List Bool, i.value O w = g (w.getD · false) := by
  obtain ⟨f, i, j⟩ | wires := i
  · exact ⟨_, (InSizeDepth.gate (g := ⟨2, fun x => f (x 0) (x 1)⟩) (.inl le_rfl)).size.rename
      fun a => if a.val = 0 then i else j, fun _ => rfl⟩
  · change 3 + (enc wires).size + 1 ≤ S at short
    have few : wires.length ≤ S := (length_lt_size_enc wires).le.trans (by omega)
    have ask : GateSet.oracle O S ⟨wires.length, fun x => O (List.ofFn x)⟩ := .inr ⟨few, fun _ => rfl⟩
    refine ⟨_, (InSizeDepth.gate ask).size.rename wires.get,
      fun w => congrArg O (List.ext_getElem ?_ ?_)⟩ <;> simp

theorem StraightLine.mapInSize_run (P : StraightLine) {S s : ℕ} (short : (enc P).size ≤ S) {wires : (ι → Bool) → List Bool}
    (h : MapInSize (.oracle O S) (fun x j => (wires x).getD j false) s) :
    MapInSize (.oracle O S) (fun x j => (P.run O (wires x)).getD j false) (s + P.length) := by
  induction P generalizing wires s with
  | nil => exact h
  | cons i P ih =>
    rw [size_enc_cons] at short
    obtain ⟨g, gate, value⟩ := i.exists_gate (O := O) (S := S) (by omega)
    have push := ((MapInSize.sumElim gate (.wiring (s := 0) Sum.inl)).comp h).reindex
      fun j : ℕ => match j with | 0 => .inl () | j + 1 => .inr j
    refine (ih (wires := fun x => i.value O (wires x) :: wires x) (by omega) (push.congr fun x j => ?_)).mono ?_
    · cases j
      exacts [value _, rfl]
    · rw [List.length_cons]
      omega

theorem Unrolls.hasCircuit {e : α → Tree} {k : α → ℕ} {f : α → List Bool → List Bool} (h : Unrolls O e k f) :
    ∃ size : α → ℕ, PBound e size ∧ ∀ a (S : ℝ), size a ≤ S → ∃ A : (Fin (k a) → Bool) → ℕ → Bool, O.HasCircuit S A ∧
      ∀ x j (lt : j < (f a (List.ofFn x)).length), A x j = (f a (List.ofFn x))[j] := by
  obtain ⟨P, hP, turns⟩ := h
  refine ⟨fun a => (enc (P a)).size, hP.size, fun a S large => ⟨fun x j => ((P a).run O (List.ofFn x)).getD j false, ?_, ?_⟩⟩
  · have short : (enc (P a)).size ≤ ⌊S⌋₊ := Nat.le_floor large
    have inputs : MapInSize (.oracle O ⌊S⌋₊) (fun (x : Fin (k a) → Bool) j => (List.ofFn x).getD j false) 0 :=
      (MapInSize.wiring fun j => if lt : j < k a then .inl ⟨j, lt⟩ else .inr false).congr fun x j => by
        split_ifs with lt <;> simp [lt]
    exact ((P a).mapInSize_run short inputs).mono (by have := length_lt_size_enc (P a); omega)
  · intro x j lt
    simp [List.prefix_iff_getElem?.1 (turns a _ List.length_ofFn _ List.prefix_rfl) j lt]

end OneWayActions
