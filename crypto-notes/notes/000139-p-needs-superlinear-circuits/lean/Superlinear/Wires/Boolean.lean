import Superlinear.Wires.History
import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Circuit.Gates

/-! # A Boolean circuit is a wired circuit of the same size

All wires are classical, and a gate writes its value on both of its outputs. Of the sum that defines the probabilities,
only the term with the true values of the wires is left. -/

noncomputable section
namespace Superlinear
open Complexity Shared.Quantum Wires Function

/-- If the advice is a basis state and every gate turns basis states into basis states, the output is certain. -/
theorem WiredCircuit.prob_of_values {In Out : Type} [Finite In] (C : WiredCircuit In Out) (value : C.Wire → Bool)
    (constants : value ∘ .constant = id) (advice : C.advice = dyad (value ∘ .advice) (value ∘ .advice))
    (gates : ∀ g, C.channel g (dyad (value ∘ C.reads g) (value ∘ C.reads g)) = dyad (value ∘ .gate g) (value ∘ .gate g))
    (E : (Out → Bool) → Prop) : C.prob (value ∘ .input) E = (Law.pure (value ∘ C.output)).pr E := by
  classical
  letI := Fintype.ofFinite In
  let after (t : ℕ) : C.Wire → Bool
    | .gate g j => if g < t then value (.gate g j) else false
    | w => value w
  have history (t) (ht : t ≤ C.size) : C.history (value ∘ .input) t = dyad (after t) (after t) := by
    induction t with
    | zero =>
      have start : C.initial (value ∘ .input) (value ∘ .advice) = after 0 := by
        funext w
        cases w
        exacts [rfl, (congrFun constants _).symm, rfl, rfl]
      rw [history_zero, relabel, advice, dyad_expand, start]
    | succ t ih =>
      have ready : after t ∘ C.reads ⟨t, ht⟩ = value ∘ C.reads ⟨t, ht⟩ := funext fun i => by
        rw [comp_apply, comp_apply]
        cases read : C.reads ⟨t, ht⟩ i
        exacts [rfl, rfl, rfl, ite_eq_left (C.reads_earlier _ _ _ _ read)]
      have next : overwrite (C.writes ⟨t, ht⟩) (value ∘ .gate ⟨t, ht⟩) (after t) = after (t + 1) := by
        refine (overwrite_eq_iff ..).2 ⟨fun w outside => ?_, funext fun _ => (ite_eq_left (Nat.lt_succ_self t)).symm⟩
        obtain _ | _ | _ | ⟨g, j⟩ := w <;> try rfl
        have : g.val ≠ t := fun same => outside ⟨j, by subst same; rfl⟩
        exact if_congr (by omega) rfl rfl
      rw [C.history_succ _ ⟨t, ht⟩, ih (by omega), dyad_expand, ready, gates, written, dyad_expand, next]
  have final : after C.size = value := by
    funext w
    cases w
    exacts [rfl, rfl, rfl, ite_eq_left (Fin.is_lt _)]
  rw [prob_eq_sum_history, history _ le_rfl, final,
    Fintype.sum_eq_single value fun y other => by simp [dyad_apply, other],
    Fintype.sum_eq_single value fun z other => by simp [dyad_apply, other]]
  by_cases happens : E (value ∘ C.output) <;> simp [Law.pr, Law.pure, dyad_apply, Agree, happens]

theorem HasWiredCirc.of_hasCirc {α β : Type} [Bits α] [Bits β] {f : α → β} {s : ℕ} (h : HasCirc f s) :
    HasWiredCirc (fun x => .pure (f x)) s := by
  obtain ⟨n, size, S, circuit, outputs⟩ := h
  obtain ⟨result, wires, gates⟩ := circuit.exists_seq
  let value : QWire (Idx α) 0 n → α → F2
    | .input i => bit i
    | .constant b => fun _ => F2.ofBool b
    | .advice _ => 0
    | .gate g _ => result g
  -- Find the wire that carries each function of the input.
  have find {t} (ht : t ≤ n) {u} (known : u ∈ inputs α ∪ result '' Set.Iio t) :
      ∃ w, value w = u ∧ ∀ g j, w = .gate g j → g.val < t := by
    obtain (⟨i, rfl⟩ | ⟨c, rfl⟩) | ⟨g, early, rfl⟩ := known
    · exact ⟨.input i, rfl, nofun⟩
    · exact ⟨.constant (F2.toBool c), funext fun _ => F2.ofBool_toBool c, nofun⟩
    · exact ⟨.gate ⟨g, Nat.lt_of_lt_of_le early ht⟩ 0, rfl, fun _ _ same => by cases same; exact early⟩
  choose op left known₀ right known₁ computes using fun g : Fin n => gates g g.is_lt
  choose reads carries earlier using fun (g : Fin n) (i : Fin 2) =>
    find g.is_lt.le (u := ![left g, right g] i) (by fin_cases i; exacts [known₀ g, known₁ g])
  choose output shows _ using fun o => find le_rfl (wires (outputs o))
  choose channel isChannel acts using fun g => exists_classical_channel
    (fun (u : Fin 2 → Bool) (_ : Fin 2) => F2.toBool (op g (F2.ofBool (u 0)) (F2.ofBool (u 1)))) id fun _ _ _ => id
  let C : WiredCircuit (Idx α) (Idx β) :=
    { size := n, adviceQubits := 0, advice := dyad (fun _ => false) fun _ => false, reads, channel, output, isChannel
      IsClassical := fun _ => True, isDensity := (isState_ket _).isDensity, reads_earlier := earlier
      reads_once := fun _ _ _ _ _ quantum => (quantum trivial).elim
      input_classical := fun _ => trivial, constant_classical := fun _ => trivial
      output_classical := fun _ => trivial }
  refine ⟨C, size, fun x E => Eq.trans ?_ (C.prob_of_values (F2.toBool <| value · x) ?_ rfl (fun g => ?_) E).symm⟩
  · simp only [comp_def, C, shows]
    rfl
  · exact funext fun b => by cases b <;> rfl
  · refine (acts g _ _ rfl).trans ?_
    simp only [comp_def, C, F2.ofBool_toBool, carries]
    simp only [value, computes]
    rfl

end Superlinear
