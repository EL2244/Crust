import QuantumOracleQueries.Background.QuantumSampling
import QuantumOracleQueries.Fakes.Attacks

/-!
# Attacks that can be run on fakes efficiently

Eve's two experiments are to run the attack on a fake, and to see where it looks. Her running time is analyzed for any attack
that allows both in polynomial time. `Fakes/Circuits` and `Fakes/Machines` show that circuits and oracle machines do.

Running times are proved in the shared library's calculus. There `a` is the whole input of an algorithm, and `PTime e f` says that
`f a` can be computed in polynomial time from the code `e a`. The usual code is `enc`, and `ext` adds one more input. Likewise
`QSample e μ` says that a quantum computer can sample `μ a` exactly, and `QApprox e μ` that it can do so to any inverse polynomial
precision.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity

variable {α Out Out' : Type} [Coded α] [Coded Out] [Coded Out'] {n m : α → ℕ}

/-- Given `a` and a partial assignment `ρ`, a quantum computer with no oracle can run the attack `A a` on a fake of `ρ`, and
see where it looks, in polynomial time and to any inverse polynomial precision. -/
structure Fakeable (A : ∀ a, Attack (BitString (n a)) (BitString (m a)) Out) : Prop where
  positions : PTime enc n
  values : PTime enc m
  queries : PTime enc fun a => (A a).queries
  run : QApprox (ext enc fun a => List (BitString (n a) × BitString (m a))) fun p => (A p.1).fakeRun p.2
  look : QApprox (ext enc fun a => List (BitString (n a) × BitString (m a))) fun p => (A p.1).fakeLook p.2

/-- A classical computation may follow the attack. -/
protected theorem Fakeable.map {A : ∀ a, Attack (BitString (n a)) (BitString (m a)) Out} (h : Fakeable A) {f : α → Out → Out'}
    (hf : PTime (ext enc fun _ => Out) fun p => f p.1 p.2) : Fakeable fun a => (A a).map (f a) := by
  have run := h.run.map (Y := fun _ => Out') (f := fun p => f p.1) (by ptime)
  exact ⟨h.positions, h.values, h.queries, run.congr fun _ => rfl, h.look⟩

end QuantumOracleQueries
