import NashFromLpn.Boxes.CoPaths

/-!
# Making room for a welded box (Section 8.1)

The proof of hardness needs a state that rejects every input below one node `p`, and that knows only the co-path of `p`. This is
the paper's `Punct(p, L)`. Such states can be added to any program in which `0` is a dead state.
-/

noncomputable section
namespace NashFromLpn.Weldable
open Complexity Cryptography PathHiding

variable {X Out : Type} [AddCommGroup X] {D : ℕ}

/-- A state of the original program, what is left of the path to `p`, and the states at the siblings of that path. -/
abbrev State (X : Type) (D : ℕ) : Type := X × Str D × (Fin D → X)

/-- An ordinary state has no use for the two new registers. -/
def intact (a : X) : State X D := (a, 0)

/-- This state follows the path `p`, and is dead at its end. An input that leaves the path at step `j` goes on from `L j`. -/
def welded (p : List F2) (L : Fin D → X) : State X D := (0, register D p, L)

/-- One rule serves both kinds of states, because one term of the sum is always 0. In an ordinary state `L` is empty, and in a
welded one `a` is dead. -/
def program (P : TreeProgram X Out) (D : ℕ) : TreeProgram (State X D) Out where
  next := fun (a, p, L) b => if b = front p then (P.next a b, shiftIn p 0, shiftIn L 0) else intact (P.next a b + front L)
  out := fun (a, _) => P.out a

variable (P : TreeProgram X Out)

/-! ## Ordinary states behave as before -/

theorem walk_intact (a : X) (q : List F2) : (program P D).walk (intact a) q = intact (P.walk a q) := by
  have step (a : X) (b : F2) : (program P D).next (intact a) b = intact (P.next a b) := by simp [program, intact]
  induction q generalizing a <;> simp [*]

theorem value_intact (a : X) (z : Str D) : (program P D).value (intact a) z = P.value a z :=
  congrArg (program P D).out (walk_intact P a _)

theorem coPath_intact (a : X) (z : Str D) : (program P D).coPath (intact a) z = fun j => intact (P.coPath a z j) :=
  funext fun _ => walk_intact P a _

/-! ## Welded states (Lemma 8.1(d)) -/

variable {P} (dead : ∀ b, P.next 0 b = 0) {p q : List F2} {L : List X}
include dead

theorem along_welded (same : L.length = p.length) (fits : p.length ≤ D) :
    (program P D).walk (welded p (register D L)) p = 0 ∧ Co (program P D) (welded p (register D L)) p = L.map intact := by
  induction p generalizing L with
  | nil => rw [List.length_eq_zero_iff.1 same]; exact ⟨rfl, rfl⟩
  | cons c p ih =>
    obtain _ | ⟨a, L⟩ := L
    · cases same
    have room : L.length < D := same.trans_le fits
    have step (b : F2) : (program P D).next (welded (c :: p) (register D (a :: L))) b =
        if b = c then welded p (register D L) else intact a := by
      simp [program, welded, dead, front_register fits, shiftIn_register fits, front_register room, shiftIn_register room]
    simp [Co, step, ih (Nat.succ.inj same) (Nat.le_of_succ_le fits)]

/-- All the leaves below `p` have the same co-path, and the value of the dead state. -/
theorem below_welded (same : L.length = p.length) {z : Str D} (below : List.ofFn z = p ++ q) :
    (program P D).coPath (welded p (register D L)) z = (fun j => intact (register D L j)) ∧
      (program P D).value (welded p (register D L)) z = P.out 0 := by
  obtain ⟨walk, siblings⟩ := along_welded (D := D) dead same (by have := congrArg List.length below; simp at this; omega)
  have stays (b : F2) : (program P D).next 0 b = 0 := by simp [program, intact, dead, Prod.mk_zero_zero]
  constructor
  · rw [coPath_eq_register, below, Co_append, walk, siblings, Co_dead stays, register_append_zeros, register_map rfl]
  · rw [TreeProgram.value, below, TreeProgram.walk_append, walk, walk_dead stays]
    rfl

end NashFromLpn.Weldable
