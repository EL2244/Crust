import LogDepthKeys.Circuits.Bridge

/-!
# A circuit is an iterated map

Let every gate of a circuit recompute its value from the present values of its arguments, all at once. This map has
depth 1, and after as many rounds as the circuit is deep all the values are right. Cutting the circuit into slices, as
in Lemmas 9.2 and 9.3, is then a matter of grouping the rounds.
-/

noncomputable section

namespace LogDepthKeys

open Complexity

variable {X ι W : Type} {F : (W → F2) → W → F2} {d : ℕ}

theorem HasDepth.iterate (hF : ∀ w, HasDepth (coords W) d (F · w)) (t : ℕ) (w : W) :
    HasDepth (coords W) (t * d) (F^[t] · w) := by
  induction t generalizing w with
  | zero => exact .coord w
  | succ t ih => simpa only [Function.iterate_succ_apply', Nat.succ_mul] using (hF w).apply ih

variable [Fintype W]

/-- A circuit is an iterated map of depth 1, on any set `W` that has room for its wires. -/
theorem HasCircuit.exists_iterate [Fintype ι] {f : (ι → F2) → F2} {s : ℕ} {d : ℝ} (h : HasCircuit f s d)
    (room : s + 2 ≤ Fintype.card W) (out : W) :
    ∃ (round : (W → F2) → W → F2) (start : W → ι ⊕ F2), (∀ w, HasDepth (coords W) 1 (round · w)) ∧
      ∀ t : ℕ, d ≤ t → ∀ z, f z = round^[t] (fun w => (start w).elim z id) out := by
  classical
  obtain ⟨C, binary, size, depth, eval⟩ := h
  obtain ⟨place, rfl⟩ : ∃ place : Source ι C.size ↪ W, place (C.out ()) = out := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      ((Source.card (ι := ι) C.size).trans_le (le_trans (by omega) room))
    exact ⟨_, e.setValue_eq _ out⟩
  have : Nonempty (Source ι C.size) := ⟨.const false⟩
  obtain ⟨wire, inverse⟩ := place.injective.hasLeftInverse
  let round (x : W → F2) (w : W) : F2 := match wire w with
    | .gate j => onBits (C.gate j).fn fun a => x (place (C.arg j a))
    | _ => x w
  let start (w : W) : ι ⊕ F2 := match wire w with
    | .input i => .inl i
    | .const b => .inr (F2.ofBool b)
    | .gate _ => .inr 0
  refine ⟨round, start, fun w => ?_, fun t ht z => ?_⟩
  · simp only [round]
    split
    exacts [HasDepth.of_inSizeDepth (e := 0) (.gate (binary _)) fun _ => .coord _, .coord w]
  have stays {w : W} (h : ∀ x, round x w = x w) (t x) : round^[t] x w = x w :=
    congrFun (Function.iterate_invariant (f := round) (g := Function.eval w) (funext h) t) x
  rw [← eval, run_eq, onBits, Circuit.eval_eq]
  refine (depth.mono (Nat.floor_le_of_le ht)).induction (P := fun t w =>
    F2.ofBool (C.wire (fun i => F2.toBool (z i)) w) = round^[t] (fun w => (start w).elim z id) (place w))
      (fun t i => ?_) (fun t b => ?_) (fun t j ih => ?_) _
  · rw [stays fun x => by simp only [round, inverse _]]
    simp [start, inverse _]
  · rw [stays fun x => by simp only [round, inverse _]]
    simp [start, inverse _]
  · rw [Function.iterate_succ_apply']
    generalize round^[t] _ = x at ih
    simp only [round, inverse _, ← ih, onBits, F2.toBool_ofBool]
    exact congrArg _ (C.value_eq _ j)

/-- A sequence of strings, each of depth `d` in the inputs and the string before it, is a circuit. -/
theorem circ_of_layers {S : Set (X → F2)} (x : ℕ → X → W → F2) (start : bitsOf (x 0) ⊆ S)
    (next : ∀ t w, HasDepth (S ∪ bitsOf (x t)) d (x (t + 1) · w)) (k : ℕ) :
    Circ S (k * Fintype.card W * 2 ^ d) (k * d) (bitsOf (x k)) := by
  refine Computes.circ (kind := formula d) ?_ fun _ _ h => h
  induction k with
  | zero => exact .of_subset start
  | succ k ih => exact Nat.succ_mul .. ▸ ih.trans (.layer (next k))

theorem HasDepth.hasCircuit_iterate (hF : ∀ w, HasDepth (coords W) d (F · w)) (t : ℕ) (w : W) :
    HasCircuit (F^[t] · w) (Fintype.card W + t * Fintype.card W * 2 ^ d) (t * d : ℕ) := by
  refine (circ_of_layers (fun t => F^[t]) subset_rfl (fun t w => ?_) t).hasCircuit (mem_bitsOf _ w)
  simp only [Function.iterate_succ_apply']
  exact (hF w).comap F^[t] (Set.forall_mem_range.2 fun w => .inr (mem_bitsOf _ w))

end LogDepthKeys
