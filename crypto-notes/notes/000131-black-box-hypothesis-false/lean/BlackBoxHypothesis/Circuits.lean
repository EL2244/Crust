import BlackBoxHypothesis.Definitions
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Calculus.Strings
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Elementary facts about functions, circuits and their sizes

From here on, running times are proved in the library's calculus. There a parameter `a` is given to the algorithm as a code `e a`,
which is usually `enc a`, and `ext e β` is that code together with a further variable of type `β`.

* `PTime e f` says that `f a` is computed from `e a` in polynomial time. `PDec` is the same for a predicate, and `PTree` for a code.
* `OTime e f O` also allows queries to the oracle `O a`.
* `PBound e n` says that the number `n a` is polynomial in the length of `e a`, and `PSize e f` says so of the length of `f a`.
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography

namespace BoolFun

variable {h : BoolFun} {s s' : ℕ}

@[simp] theorem onString_ofFn (h : BoolFun) (x : Str h.inputs) : h.onString (List.ofFn x) = h.eval x := by
  simp [onString]

theorem onString_ofFn_of_le {m : ℕ} (fits : h.inputs ≤ m) (x : Str m) :
    h.onString (List.ofFn x) = h.eval fun i => x (i.castLE fits) :=
  congrArg h.eval (funext fun i => by simp [i.2.trans_le fits, Fin.castLE])

/-- The size in terms of the number of gates. -/
theorem hasSize_iff : h.HasSize s ↔ ∃ gates, HasCirc h.eval gates ∧ h.inputs + gates + 1 ≤ s := by
  constructor
  · rintro ⟨C, rfl, le⟩
    exact ⟨C.2.1, IsProj.comp_circ (g := fun y : Unit → F2 => y ()) (by fun_prop) C.2.hasCirc_run, le⟩
  · rintro ⟨gates, circ, le⟩
    obtain ⟨C, run⟩ := hasCirc_iff_run.1 (IsProj.comp_circ (g := fun (b : F2) (_ : Unit) => b) (by fun_prop) circ)
    exact ⟨⟨h.inputs, gates, C⟩, by simp only [BoolCircuit.fn, Netlist.run, run], le⟩

theorem HasSize.mono (small : h.HasSize s) (le : s ≤ s') : h.HasSize s' :=
  small.imp fun _ hC => ⟨hC.1, hC.2.trans le⟩

theorem HasSize.inputs_lt (small : h.HasSize s) : h.inputs < s := by
  obtain ⟨gates, -, le⟩ := hasSize_iff.1 small
  omega

/-- Every function has a circuit. -/
theorem exists_hasSize (h : BoolFun) : ∃ s, h.HasSize s := ⟨_, hasSize_iff.2 ⟨_, HasCirc.table h.eval, le_rfl⟩⟩

end BoolFun

namespace BoolCircuit

theorem hasSize (C : BoolCircuit) : C.fn.HasSize C.size := ⟨C, rfl, le_rfl⟩

/-- A circuit can be padded with idle gates to any larger size. -/
theorem exists_of_hasSize {h : BoolFun} {s : ℕ} (small : h.HasSize s) : ∃ C : BoolCircuit, C.fn = h ∧ C.size = s := by
  obtain ⟨gates, circ, le⟩ := BoolFun.hasSize_iff.1 small
  obtain ⟨C, run⟩ := hasCirc_iff_run.1 <| IsProj.comp_circ (g := fun (b : F2) (_ : Unit) => b) (by fun_prop)
    (circ.mono (show gates ≤ s - h.inputs - 1 by omega))
  exact ⟨⟨h.inputs, _, C⟩, by simp only [fn, Netlist.run, run], by simp only [size]; omega⟩

variable {α : Type} {e : α → Tree} {C : α → BoolCircuit}

@[ptime] theorem ptime_size (hC : PTime e C) : PTime e fun a => (C a).size := by
  unfold size
  ptime

/-- Running a circuit. -/
theorem ptime_onString {x : α → List F2} (hC : PTime e C) (hx : PTime e x) : PTime e fun a => (C a).fn.onString (x a) := by
  have run : PTime e fun a => (C a).2.run fun i => (x a).getD i 0 := by ptime
  exact run.app _ _ (.const ())

end BoolCircuit

theorem isSemantic_circuitsWith (property : Set BoolFun) : IsSemantic (circuitsWith property) :=
  fun C C' same => show C.fn ∈ property ↔ C'.fn ∈ property by rw [same]

end BlackBoxHypothesis
