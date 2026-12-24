import QuantumIdealCipher.Square.Memory

/-! # Moving the spare words into the pool

The empty cells of a compressed oracle hold fresh words, while a program expects empty cells to hold zero. Before the
map between the worlds touches the oracles' tables, it moves these words to the pool. -/

noncomputable section
namespace QuantumIdealCipher.Joint
open Classical
variable {net : Network} {J : Joint net} {V : Type} [AddCommGroup V] {l : List J.Register} {w : J.Register}

/-- If `w` is a spare word, exchanges it with the last zero in the pool. -/
def drainWord (w : J.Register) : Step J.Control J.Register :=
  .ofPerms
    { toFun c := { c with pool := (if c.Spare w then Pool.lowering else 1) c.pool }
      invFun c := { c with pool := (if c.Spare w then Pool.lowering else 1).symm c.pool }
      left_inv _ := Control.ext rfl rfl rfl (Equiv.symm_apply_apply _ _) rfl rfl
      right_inv _ := Control.ext rfl rfl rfl (Equiv.apply_symm_apply _ _) rfl rfl }
    fun c => if c.Spare w then (Pool.lastZero c.pool).elim 1 fun p => .swap w (.pool p) else 1

/-- Drains the listed words, from the last to the first. -/
def drain : List J.Register → J.Circuit
  | [] => []
  | w :: l => drain l ++ [drainWord w]

/-- Of the control register, draining changes only the flags of the pool. -/
theorem drain_preserves {A : Set J.Control} (h : ∀ c ∈ A, ∀ pool, { c with pool } ∈ A) : (drain l).Preserves A := by
  induction l with
  | nil => nofun
  | cons w l ih => exact ih.append (List.forall_mem_singleton.2 fun c hc _ => h c hc _)

theorem drain_cost (kind : TestKind) : (drain l).cost kind = 0 := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [drain, TestCircuit.cost_append, ih, zero_add]
    exact TestCircuit.cost_linear ..

namespace Contents
variable (X : J.Contents V) (passed : Criterion → Bool)

/-- The same tables, with the pool at the height `h`. -/
abbrev atHeight (h : ℤ) : J.Contents V := { X with height := h }

/-- The memory with the pool at the height `h`, and with zeros in place of the spare words in `l`. -/
def drained (l : List J.Register) (h : ℤ) : Sketch J.Control J.Register V :=
  ((X.atHeight h).control passed, fun w => if w ∈ l ∧ X.control.Spare w then some 0 else (X.atHeight h).words w)

variable [Module F2 V] {K : Submodule F2 V}

theorem drainWord_of_not_spare (other : ¬X.control.Spare w) (h : ℤ) :
    TestCircuit.Moves [drainWord w] K (X.drained passed l h) (X.drained passed (w :: l) h) := by
  refine Sketch.moves_ofPerms _ _ (Control.ext rfl rfl rfl (DFunLike.congr_fun (ite_eq_right other) _) rfl rfl) fun v => ?_
  change _ = (X.drained passed l h).2 ((if X.control.Spare w then _ else 1 : Equiv.Perm J.Register) v)
  by_cases same : v = w <;> simp [drained, other, same]

theorem drainWord_of_spare (spare : X.control.Spare w) (new : w ∉ l) (p : Pool J.pool) :
    TestCircuit.Moves [drainWord w] K (X.drained passed l (p.position + 1)) (X.drained passed (w :: l) p.position) := by
  refine Sketch.moves_ofPerms _ _ (Control.ext rfl rfl rfl ?_ rfl rfl) fun v => ?_
  · exact (DFunLike.congr_fun (ite_eq_left spare) _).trans (Pool.lowering_flags p)
  change _ = (X.drained passed l _).2 ((if X.control.Spare w then
    (Pool.lastZero (Pool.flags J.pool (p.position + 1))).elim 1 fun p => Equiv.swap w (.pool p) else 1) v)
  rw [ite_eq_left spare, Pool.lastZero_flags, Option.elim_some]
  have notPool (q) : ¬X.control.Spare (.pool q) := id
  by_cases atWord : v = w
  · simp [drained, atWord, spare, notPool, words, Pool.words]
  by_cases atPool : v = .pool p
  · simp only [drained, atPool, Equiv.swap_apply_right, notPool, new, and_false, false_and, ite_false]
    exact (ite_eq_left le_rfl).trans ((words_eq_none (X := X.atHeight (p.position + 1))).2 (.inl spare)).symm
  simp only [drained, Equiv.swap_apply_of_ne_of_ne atWord atPool, List.mem_cons, atWord, false_or]
  cases v with
  | pool q =>
    have : q.position ≠ p.position := fun same => atPool (congrArg _ (Pool.position_eq_iff.1 same))
    simp only [words, Pool.words, show p.position + 1 ≤ q.position ↔ p.position ≤ q.position by omega]
  | _ => rfl

/-- Draining lowers the pool by a number `k` that does not depend on its height. -/
theorem drain_moves (K : Submodule F2 V) (nodup : l.Nodup) : ∃ k ≤ l.length, ∀ (passed) (h h' : ℤ), h = h' + k →
    -J.pool ≤ h' → h ≤ J.pool → (drain l).Moves K ((X.atHeight h).sketch passed) (X.drained passed l h') := by
  induction l with
  | nil =>
    refine ⟨0, le_rfl, fun passed h h' same _ _ => ?_⟩
    simp only [drained, List.not_mem_nil, false_and, ite_false, same, Nat.cast_zero, add_zero]
    exact .refl _
  | cons w l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨k, le, moves⟩ := ih nodup
    by_cases spare : X.control.Spare w
    · refine ⟨k + 1, Nat.succ_le_succ le, fun passed h h' same low high => ?_⟩
      obtain ⟨p, rfl⟩ := Pool.exists_at_position low (by omega)
      exact (moves passed h _ (by omega) (by omega) high).append (X.drainWord_of_spare passed spare new p)
    · exact ⟨k, le.trans (Nat.le_succ _), fun passed h h' same low high =>
        (moves passed h h' same low high).append (X.drainWord_of_not_spare passed spare h')⟩

end Contents
end QuantumIdealCipher.Joint
