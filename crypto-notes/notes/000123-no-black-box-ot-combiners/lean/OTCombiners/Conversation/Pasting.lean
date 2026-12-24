import OTCombiners.Conversation.Execution
/-!
# Cutting and pasting runs

This is the induction in the proof of Lemma 6.5. Take Alice from one run and Bob from another with the same history. If
the values agree with everything that the two have seen, then the new run has that history too.
-/
noncomputable section
namespace OTCombiners
open Cryptography

variable {Item Val Msg Ann A B : Type}

/-- The history without its last step. -/
def History.previous : History Item Val Msg Ann → History Item Val Msg Ann
  | .start a => .start a
  | .next σ _ _ => σ

theorem dependsOn_agrees (l : Memory Item Val) : DependsOn (Agrees · l) (items l) :=
  dependsOn_of_imp fun _ _ same h e mem => (same e.1 ⟨e.2, mem⟩).trans (h e mem)

theorem mem_items_trace {ω : Item → Val} {alg : QueryAlg Item Val Msg} {x : Item} :
    x ∈ items (alg.trace ω) ↔ x ∈ alg.asked ω := by
  simp [items, QueryAlg.mem_trace]

namespace Conversation
variable {C : Conversation Item Val Msg Ann A B} {σ : History Item Val Msg Ann} {w' : Run Item Val A B}

/-- A move depends only on the history, on the mover's secret and memory, and on the values that it reads. -/
theorem move_congr {memory memory' : Party → Memory Item Val} {w : Run Item Val A B} {p : Party}
    (same : memory' p = memory p) (secret : C.move w'.1 p = C.move w.1 p)
    (agrees : Agrees w'.2 (C.afterMove ⟨σ, memory⟩ w p)) :
    C.afterMove ⟨σ, memory'⟩ w' p = C.afterMove ⟨σ, memory⟩ w p ∧
      (p = C.mover σ → (C.nextMove ⟨σ, memory'⟩ w'.1).run w'.2 = (C.nextMove ⟨σ, memory⟩ w.1).run w.2) := by
  by_cases h : p = C.mover σ
  · have program : C.nextMove ⟨σ, memory'⟩ w'.1 = C.nextMove ⟨σ, memory⟩ w.1 := by
      simp only [nextMove, ← h, same, secret]
    simp only [afterMove, ite_eq_left h] at agrees ⊢
    have trace := QueryAlg.trace_eq_iff.2 (agrees_append.1 agrees).2
    rw [program, same, trace]
    exact ⟨rfl, fun _ => QueryAlg.run_eq_of_trace_eq trace⟩
  · simp [afterMove, h, same]

/-- Pasting commutes with one step. -/
theorem Admissible.advance_paste (hC : C.Admissible) {σ₀ : History Item Val Msg Ann} {s : Step Item}
    {memory : Party → Party → Memory Item Val} {w : Party → Run Item Val A B}
    (same : ∀ p, (C.advance ⟨σ₀, memory p⟩ (w p) s).history = σ) (secrets : ∀ p, C.move w'.1 p = C.move (w p).1 p)
    (common : Agrees w'.2 σ.published) (own : ∀ p, Agrees w'.2 ((C.advance ⟨σ₀, memory p⟩ (w p) s).memory p)) :
    C.advance ⟨σ₀, fun p => memory p p⟩ w' s = ⟨σ, fun p => (C.advance ⟨σ₀, memory p⟩ (w p) s).memory p⟩ := by
  obtain rfl := same (C.mover σ₀)
  cases s with
  | publish x =>
    simp only [advance, History.next.injEq, Event.publish.injEq, true_and] at same
    have value : w'.2 x = (w (C.mover σ₀)).2 x := (agrees_cons.1 common).1
    simp only [advance, value]
    rw [hC.rectangle _ memory _ fun p => (same p).1 ▸ (same p).2]
  | move =>
    simp only [advance, History.next.injEq, true_and] at same
    have moved (p : Party) := move_congr (memory := memory p) (memory' := fun p => memory p p) rfl (secrets p) (own p)
    simp only [advance, (moved _).2 rfl, funext fun p => (moved p).1]
    rw [hC.rectangle _ (fun p => C.afterMove ⟨σ₀, memory p⟩ (w p)) _ fun p => (same p).2]
  | wait =>
    simp only [advance, History.next.injEq, true_and] at same
    simp only [advance]
    rw [hC.rectangle _ memory _ same]

/-- **Cut and paste.** The run `w'` takes each party `p` from the run `w p`. -/
theorem Admissible.paste (hC : C.Admissible) {i : ℕ} (w : Party → Run Item Val A B)
    (same : ∀ p, (C.state i (w p)).history = σ) (secrets : ∀ p, C.move w'.1 p = C.move (w p).1 p)
    (common : Agrees w'.2 σ.published) (own : ∀ p, Agrees w'.2 ((C.state i (w p)).memory p)) :
    C.state i w' = ⟨σ, fun p => (C.state i (w p)).memory p⟩ := by
  induction i generalizing σ with
  | zero => rw [← same .alice]; rfl
  | succ i ih =>
    have before (p : Party) : (C.state i (w p)).history = σ.previous := by
      rw [← same p, state_succ]
      cases C.step i (w p) <;> rfl
    have common' : Agrees w'.2 σ.previous.published := by
      rcases σ with _ | ⟨σ, _ | _ | _, _⟩
      exacts [common, (agrees_cons.1 common).2, common, common]
    have own' (p : Party) : Agrees w'.2 ((C.state i (w p)).memory p) := fun e mem => own p e <| by
      rw [state_succ]
      cases C.step i (w p)
      exacts [mem, by simp only [advance, afterMove]; split_ifs <;> simp [mem], mem]
    have next (p : Party) : C.state (i + 1) (w p) =
        C.advance ⟨σ.previous, (C.state i (w p)).memory⟩ (w p) (C.rule (C.state i) σ.previous) := by
      rw [← before p]; rfl
    simp only [next] at same own ⊢
    rw [state_succ, step, ih before common' own']
    exact hC.advance_paste (memory := fun p => (C.state i (w p)).memory) same secrets common own

/-- The state depends only on the values that have been seen. -/
theorem Admissible.dependsOn_state (hC : C.Admissible) (i : ℕ) (secrets : A × B) (st : State Item Val Msg Ann) :
    DependsOn (fun ω => C.state i (secrets, ω) = st) (seen st.history.published st.memory) := by
  refine dependsOn_of_imp ?_
  rintro ω ω' same rfl
  exact hC.paste (w' := (secrets, ω')) (fun _ => (secrets, ω)) (fun _ => rfl) (fun _ => rfl)
    ((dependsOn_agrees _ fun x hx => same x (.inl hx)).mpr (C.agrees_published i (secrets, ω)))
    fun p => (dependsOn_agrees _ fun x hx => same x (.inr ⟨p, hx⟩)).mpr (C.agrees_memory i (secrets, ω) p)

end Conversation
end OTCombiners
