import Vrf.Transparency.Witness.Cascade
import Vrf.Transparency.Witness.Salted
/-! # Pins of the games for a cascade of VRFs and for salted labels -/
noncomputable section
namespace Vrf.Transparency.Cascade.Small
open Classical Vrf.Core Vrf.Math Function Toy Merkle Vrf.Core.System
open Common hiding right
/-- **Privacy returns.** The present key is handed out and then bars challenges. After a rotation a challenge is served, also on a
name that was looked up before it. -/
theorem returns (v asked k b) : Leaves (·.1) (run (N := 2) asked (fun _ => id) k b (fun _ => do
    let l ← call (Call.lookup 1 fun _ => ()); let _ ← call (Call.steal 0); let c ← call (Call.challenge 2 3)
    let r ← call (Call.rotate fun _ => ()); let y ← call (Call.challenge 0 1)
    pure (l ≠ none ∧ c = none ∧ r ≠ none ∧ y ≠ none) : Attacker (known v) 2 Unit)) := by
  simp [run, front, chain, step, ask, Core.left, Core.right, call, Prog.serve, Prog.via, Prog.bind_eq, Prog.bind, Prog.map_eq, Leaves]
/-- **What the simulator hears.** After a lookup, a theft and a rotation, the insertion of that name comes with no name, and no call
brings news. -/
theorem untold (v) : Law.Calls (fun | .insert _ (some _) => true | .lookup _ _ _ (_ :: _) | .steal _ (_ :: _) => true | _ => false)
    (((do let _ ← call (Call.lookup 1 fun _ => ()); let _ ← call (Call.steal 0); let _ ← call (Call.rotate fun _ => ())
          let _ ← call (Call.insert 1); let _ ← call (Call.lookup 2 fun _ => ()); let _ ← call (Call.steal 0); pure ()) :
      Prog (Calls (known v) 2 Unit) (Reply (known v) 2) Unit).serve leaks ⟨0, [], [], [], []⟩) 0 := by
  simp [leaks, call, Prog.serve, Prog.bind_eq, Prog.bind, Prog.map_eq, Law.Calls]
/-- An epoch that adds a leaf passes, and the lookups show a vacancy and then the entry. -/
theorem growth : let o : Run (sum false) Bool (Free (List F8) F8 Bool) := ⟨fun _ => [1], fun i => if i = 0 then [] else [(3, true)], fun _ => none,
      2, 0, 1, ([(1, 3, 3)], T.path 3 T.bits []), ([(1, 3, 3)], T.path 3 T.bits [(3, true)])⟩
    o.Passes (·.2.2) T ∧ o.a.2.leaf = none ∧ o.a'.2.leaf = some true := by
  have p (l nd) := Merkle.complete _ _ _ _ T [1] l 3 free_apart nd
  refine ⟨⟨⟨fun i _ => by dsimp only; split <;> simp, fun i h _ => by rw [Nat.lt_one_iff.1 h]; simp, nofun⟩, zero_le_one,
    ⟨(p [] (by simp)).2.1, (p [] (by simp)).1⟩, (p [(3, true)] (by simp)).2.1, (p [(3, true)] (by simp)).1⟩,
    (leaf _ _ (by simp)).trans rfl, (leaf _ _ (by simp)).trans (by decide +kernel)⟩
/-- A tree whose root hashes the last key alone. -/
def T₁ : Tree (List F8) F8 Bool (Free (List F8) F8 Bool) :=
  { T with hash := fun | .root l h => T.hash (.root l.getLast?.toList h) | a => T.hash a }
/-- **Every key must be in the root.** With a unique VRF and the last key alone in the root, one name is present and absent under it. -/
theorem last_key_only : let o : Run (sum false) Bool (Free (List F8) F8 Bool) := ⟨fun _ => [1, 2], fun _ => [(3, true)], fun _ => none, 0, 0, 0,
      ([(1, 1, 1), (2, 3, 3)], T₁.path 3 T₁.bits [(3, true)]), ([(5, 5, 5), (2, 7, 7)], T₁.path 7 T₁.bits [(3, true)])⟩
    o.Passes (·.2.2) T₁ ∧ (∀ c ∈ o.claims (·.2.2), (sum false).verify c.1.1 c.1.2.1 c.2 = pure (some c.1.2.2)) ∧ ¬ o.Agrees := by
  have p (y) := Merkle.complete _ _ _ _ T₁ [1, 2] [(3, true)] y (free_apart (Pk := List F8) (D := Bool)) (by simp)
  refine ⟨⟨⟨fun i _ => by simp, nofun, nofun⟩, le_rfl, ⟨(p 3).2.1, (p 3).1⟩, (p 7).2.1, (p 7).1⟩,
    fun c m => congrArg (fun v => pure (some v)) ?_, fun h => ?_⟩
  · revert c; simp only [Run.claims, walk, List.range_zero]; simp; decide +kernel
  · have := h.1 true (((p 3).2.2.trans (find_eq ..)).trans (by decide +kernel))
    exact absurd (((p 7).2.2.trans (find_eq ..)).symm.trans this) (by decide +kernel)
end Vrf.Transparency.Cascade.Small

namespace Vrf.Transparency.Salted.Small
open Classical Common Function
/-- After two different updates a third name is still answered, and a name is hidden again from its second update after a lookup. -/
theorem others (b) : Leaves (·.1) ((do
      let _ ← call (Call.lookup 0); let _ ← call (Call.put ((0, ()), 0, ())); let r ← call (Call.put ((0, ()), 1, ()))
      let l ← call (Call.lookup 2); pure (r ≠ none ∧ l ≠ none) : Prog (Call (Fin 3) Unit Unit ((Fin 3 × Unit) × Fin 3 × Unit)) (Reply F F Option) Prop).serve (picks b) (∅, ∅)) := by
  simp [picks, Prog.serve, call, Prog.bind_eq, Prog.bind, Prog.map_eq, Leaves, Prog.pure_eq]
end Vrf.Transparency.Salted.Small
