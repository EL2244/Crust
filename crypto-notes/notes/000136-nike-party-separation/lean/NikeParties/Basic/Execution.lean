import NikeParties.Basic.Reads

/-! # A whole execution of a protocol as one algorithm -/

noncomputable section

namespace NikeParties

open Cryptography.QueryAlg

variable {m N : ℕ} (P : OracleProtocol m)

/-- The transcript of an execution, and the lists of all the parties. -/
abbrev Outcome (m : ℕ) : Type := Transcript m × (Fin m → List Word)

/-- Random tapes for the trusted party and for all the others. -/
def allTapes : Law (Word × (Fin m → Word)) := (randomWord P.coins).prod ((randomWord P.coins).iid (Fin m))

/-- Run both phases of the protocol. -/
def execute (tapes : Word × (Fin m → Word)) : Alg (Outcome m) :=
  (P.setup tapes.1).bind fun crs => (each fun i => P.gen i crs (tapes.2 i)).bind fun first =>
    let τ : Transcript m := (crs, fun i => (first i).1)
    (each fun i => P.derive i (first i).2 τ).map (τ, ·)

theorem execution_eq_execute (T : Table) :
    (P.withTable T).execution = (allTapes P).map fun tapes => (execute P tapes).run T.answer := by
  simp [Protocol.execution, OracleProtocol.withTable, allTapes, execute, Law.pi_map, Law.prod, Law.map_bind,
    Law.bind_map, Law.map_map]

variable {P}

theorem atMost_execute (h : P.AsksAtMost N) (tapes : Word × (Fin m → Word)) : (execute P tapes).AtMost N := by
  obtain ⟨a, b, c, total, setup, gen, derive⟩ := h
  rw [Finset.sum_add_distrib] at total
  exact ((setup _).bind fun _ => (atMost_each fun i => gen i _ _).bind fun _ =>
    (atMost_each fun i => derive i _ _).map _).mono total

end NikeParties
