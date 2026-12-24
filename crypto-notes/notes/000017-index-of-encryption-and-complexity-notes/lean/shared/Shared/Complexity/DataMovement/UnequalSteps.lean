import Shared.Complexity.PolyTime.Circuit.Sized

/-! # Loops whose steps have different sizes -/

noncomputable section
namespace Complexity

variable {α : Type} {e : α → Tree} {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
  [∀ a, Coded (Idx (Y a))]

/-- The circuits of the steps are put one after the other, and their sizes add up. -/
theorem UCirc.iterate_sum {n : α → ℕ} (hn : PTime e n) (hY : Listed e fun a => Idx (Y a)) (state : ∀ a, ℕ → Y a → Y a)
    {step : ∀ p : Σ a, Fin (n a), Y p.1 → Y p.1} {s : (Σ a, Fin (n a)) → ℕ} (hstep : UCirc (ext e fun a => Fin (n a)) step s)
    (zero : ∀ a x, state a 0 x = x) (succ : ∀ a (i : Fin (n a)) x, state a (i + 1) x = step ⟨a, i⟩ (state a i x)) :
    UCirc e (fun a => state a (n a)) fun a => ∑ i, s ⟨a, i⟩ := by
  obtain ⟨m, C, hC, run⟩ := hstep.comp_proj (f := fun (p : Σ a, Fin (n a)) (x : Unit × Y p.1) => x.2) UProj.id.snd
  -- The bits of the state after some steps.
  let wires (a) (i : ℕ) (z : Idx Unit ⊕ Idx (Y a) → F2) : Idx (Y a) → F2 := i.rec (fun j => z (.inr j)) fun i y =>
    if h : i < n a then (C ⟨a, ⟨i, h⟩⟩).run (Sum.elim (fun v => z (.inl v)) y) else y
  have same (a i) (x : Unit × Y a) (le : i ≤ n a) : wires a i (bits x) = bits (state a i x.2) := by
    induction i with
    | zero => rw [zero]; rfl
    | succ i ih =>
      have lt : i < n a := le
      simp only [wires] at ih ⊢
      rw [dite_eq_left lt, ih lt.le, succ a ⟨i, lt⟩, ← (run ⟨a, ⟨i, lt⟩⟩).2 ((), state a i x.2)]
      exact congrArg _ (funext fun j => by cases j <;> rfl)
  have size := hC.size
  have steps : UCirc e (fun a (x : Unit × Y a) => state a (n a) x.2) fun a => ∑ i, s ⟨a, i⟩ := by
    refine .of_graph (UGateGraph.chain (N := fun a i => (C ⟨a, i⟩).toGraph) hn hY hC.toGraph) ?_
      (fun a => .chain (b := ∑ i, m ⟨a, i⟩) (st := wires a) (fun i => (C ⟨a, i⟩).computes_toGraph)
        (fun i v => v.2.trans_le (Finset.single_le_sum (f := fun i => m ⟨a, i⟩) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))) (fun _ _ => rfl) fun i _ => dite_eq_left i.2) (fun a => ?_) fun a x => same a _ x le_rfl
    · ptime
    · simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (run ⟨a, i⟩).1
  exact steps.comp_proj (f := fun _ x => ((), x)) (by ptime)

end Complexity
