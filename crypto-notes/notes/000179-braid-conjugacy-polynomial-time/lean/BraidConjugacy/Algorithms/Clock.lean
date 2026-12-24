import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Machine.PolyBd

/-!
# Algorithms with a promise

Several algorithms are known to be fast only on the inputs for which they are meant, such as codes of simple loops.
With a clock they are fast on all inputs, and can be called without any precaution. The file also has the two facts
about iteration that the algorithms use: it is fast while its state is short, and it ends if it raises a bounded number.
-/

noncomputable section

namespace BraidConjugacy

open Complexity

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ] {P : α → Prop} {f : α → β}

/-- Some polynomial-time function agrees with `f` on the inputs that satisfy `P`. -/
def PolyTimeOn (P : α → Prop) (f : α → β) : Prop := ∃ g : α → β, PolyTime g ∧ ∀ a, P a → g a = f a

open Classical in
/-- The function `f`, computed with a clock that does not run out on the inputs that satisfy `P`. Formally, it is any
polynomial-time function that agrees with `f` there. Nothing is known of its values until `PolyTimeOn P f` is proved. -/
def clocked [Inhabited β] (P : α → Prop) (f : α → β) : α → β :=
  if h : PolyTimeOn P f then h.choose else fun _ => default

theorem polyTime_clocked [Inhabited β] (P : α → Prop) (f : α → β) : PolyTime (clocked P f) := by
  unfold clocked
  split
  next h => exact h.choose_spec.1
  next => exact (PTime.const _).polyTime

theorem PolyTimeOn.clocked_eq [Inhabited β] (h : PolyTimeOn P f) {a : α} (ha : P a) : clocked P f a = f a := by
  rw [clocked, dite_eq_left h]
  exact h.choose_spec.2 a ha

theorem PolyTimeOn.comp {g : β → γ} (h : PolyTimeOn P f) (hg : PolyTime g) : PolyTimeOn P fun a => g (f a) :=
  let ⟨f', hf', eq⟩ := h
  ⟨fun a => g (f' a), (hg.call hf'.ptime).polyTime, fun a ha => congrArg g (eq a ha)⟩

/-- A loop takes polynomial time on the inputs for which its state stays short. -/
theorem polyTimeOn_iterate {step : α → β → β} {count bound : α → ℕ} {start : α → β}
    (hstep : PolyTime fun p : α × β => step p.1 p.2) (hcount : PolyTime count) (hstart : PolyTime start)
    (hbound : PolyTime bound) (short : ∀ a, P a → ∀ i ≤ count a, codeLength ((step a)^[i] (start a)) ≤ bound a) :
    PolyTimeOn P fun a => (step a)^[count a] (start a) := by
  let capped (a : α) (x : β) : β := if codeLength (step a x) ≤ bound a then step a x else x
  refine ⟨fun a => (capped a)^[count a] (start a), PTime.polyTime ?_, fun a ha => ?_⟩
  · have next : PTime (ext (enc : α → Tree) fun _ => β) fun p => step p.1 p.2 := by polytime
    refine PTime.iterate_of_small (b := fun a => bound a + codeLength (start a))
      (PTime.ite (PDec.leNat next.codeLength (by polytime)) next (by polytime)) hcount.ptime hstart.ptime
      (PTime.pbound (by polytime)) fun a i hi => ?_
    clear hi
    rw [← codeLength_eq]
    induction i with
    | zero => exact Nat.le_add_left ..
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (capped a)^[i] (start a) = x at ih
      simp only [capped]
      split <;> omega
  · suffices ∀ i ≤ count a, (capped a)^[i] (start a) = (step a)^[i] (start a) from this _ le_rfl
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have := short a ha _ hi
      rw [Function.iterate_succ_apply'] at this
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact ite_eq_left this

/-- A loop takes polynomial time if its state is a short list of short items. -/
theorem polyTime_iterate_list {step : α → List β → List β} {count length size : α → ℕ} {start : α → List β}
    (hstep : PolyTime fun p : α × List β => step p.1 p.2) (hcount : PolyTime count) (hstart : PolyTime start)
    (hlength : PolyTime length) (hsize : PolyTime size)
    (short : ∀ a, ∀ i ≤ count a,
      ((step a)^[i] (start a)).length ≤ length a ∧ ∀ x ∈ (step a)^[i] (start a), codeLength x ≤ size a) :
    PolyTime fun a => (step a)^[count a] (start a) := by
  obtain ⟨g, fast, eq⟩ := polyTimeOn_iterate (P := fun _ => True) (bound := fun a => length a * (size a + 1) + 1)
    hstep hcount hstart (by polytime) fun a _ i le => by
      obtain ⟨few, small⟩ := short a i le
      simp only [codeLength_eq] at small ⊢
      exact (size_enc_list_le small).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ few))
  rwa [funext fun a => eq a trivial] at fast

/-- A process that raises a number at every step until it is done, and can raise it by at most `n`, is done after `n`
steps. All its states are `Good`. -/
theorem done_iterate {α : Type*} (step : α → α) (a : α) (n : ℕ) (Good Done : α → Prop) (rank : α → ℕ)
    (good : ∀ i, Good (step^[i] a)) (bounded : ∀ x, Good x → rank x ≤ rank a + n)
    (progress : ∀ x, Good x → Done x ∧ step x = x ∨ rank x < rank (step x)) : Done (step^[n] a) := by
  have all (i : ℕ) :
      Done (step^[i] a) ∧ step (step^[i] a) = step^[i] a ∨ rank a + i < rank (step (step^[i] a)) := by
    induction i with
    | zero => exact progress _ (good 0)
    | succ i ih =>
      have next := progress _ (good (i + 1))
      rw [Function.iterate_succ_apply'] at next ⊢
      rcases ih with rest | lt
      exacts [.inl (by rwa [rest.2]), next.imp_right fun _ => by omega]
  exact ((all n).resolve_right (Function.iterate_succ_apply' step n a ▸ (bounded _ (good (n + 1))).not_gt)).1

end BraidConjugacy
