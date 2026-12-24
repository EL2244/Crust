import Superlinear.Gates.Rules

/-! # Translating an array by an offset that is part of the input -/

noncomputable section
namespace Superlinear
open Complexity

/-- The obvious circuit has a layer of switches for each of the `v` bits of the offset, so it takes `3v` gates for each
bit of the array. -/
theorem Circ.translate (v : ℕ) (α : Type) [Bits α] :
    HasCirc (fun (p : Word v × (Word v → α)) f => p.2 (f + p.1)) (v * (3 * (2 ^ v * len α))) := by
  -- After `i` layers, the array has been translated by the first `i` bits of the offset.
  let after (i : ℕ) (p : Word v × (Word v → α)) (f : Word v) : α := p.2 (f + fun j => if j.val < i then p.1 j else 0)
  let layer (i : ℕ) (q : (Word v × (Word v → α)) × (Word v → α)) : Word v → α :=
    if h : i < v then
      if q.1.1 ⟨i, h⟩ = 1 then fun f => q.2 (f + fun j => if j.val = i then 1 else 0) else q.2
    else q.2
  have start : HasCirc (after 0) 0 :=
    (Circ.snd Circ.id).congr fun p => funext fun f => congrArg p.2 (funext fun j => by simp)
  have switches (i : ℕ) : HasCirc (layer i) (3 * (2 ^ v * len α)) := by unfold layer; gates
  refine ((HasCirc.iterate (st := after) (step := layer) (n := v) start (fun i _ => switches i)
    fun i hi p => ?_).congr (by simp [after])).mono (by omega)
  simp only [layer, after, dite_eq_left hi]
  funext f
  rcases F2.eq_zero_or_one (p.1 ⟨i, hi⟩) with bit | bit
  all_goals
    simp only [bit, ite_true, zero_ne_one, ite_false]
    refine congrArg p.2 (funext fun j => ?_)
    rcases lt_trichotomy j.val i with h | rfl | h <;> simp only [Pi.add_apply] <;> grind

end Superlinear
