import QuantumIdealCipher.TestCircuits.Frame
import QuantumIdealCipher.Programs.Language

/-! # The registers of a compiled program

A test circuit can neither prepare nor discard a uniform word, so a compiled program keeps a *pool* of them. The paper
has a stack for this, which starts empty and takes the spare words of the cells that a completion fills. The registers
of the pool have the positions `-L, …, L - 1`. At height `h`, those from position `h` on hold fresh words and the others
hold zero, and a flag on each register says which. The pool starts at height 0, and can be enlarged at any time.

Besides the pool there are a scratch control register `S` and a second copy of each word register, which are blank
between instructions. -/

noncomputable section
namespace QuantumIdealCipher
variable {σ : Shape} {C W S V E : Type} {L : ℕ}

/-- The registers of the pool, in its lower half (`false`) and its upper half (`true`), counted from the middle. -/
abbrev Pool (L : ℕ) : Type := Bool × Fin L

/-- The position of a register, from `-L` to `L - 1`. -/
def Pool.position (p : Pool L) : ℤ := if p.1 then p.2.val else -(p.2.val + 1)

/-- The flags at height `h`, which mark the fresh words. -/
def Pool.flags (L : ℕ) (h : ℤ) : Pool L → Bool := fun p => h ≤ p.position

/-- The words at height `h`. -/
def Pool.words [Zero V] (L : ℕ) (h : ℤ) : Pool L → Option V := fun p => if h ≤ p.position then none else some 0

/-- The program's control value, the flags of the pool, and the scratch register. -/
abbrev Machine.Control (C : Type) (L : ℕ) (S : Type) : Type := (C × (Pool L → Bool)) × S

/-- The program's words, the pool, and the second copy of the program's words. -/
abbrev Machine.Words (W : Type) (L : ℕ) : Type := W ⊕ Pool L ⊕ W

/-- The program's registers hold `s`, the pool has height `h`, and the port and everything else are blank. -/
def Machine.state [Zero V] (σ : Shape) (L : ℕ) (blank : S) (s : C × (W → V)) (h : ℤ) :
    Sketch (σ.Request × Machine.Control C L S) (σ.Port ⊕ Machine.Words W L) V :=
  (((false, default), (s.1, Pool.flags L h), blank),
    Sum.elim (fun _ => some 0) (Sum.elim (fun i => some (s.2 i)) (Sum.elim (Pool.words L h) fun _ => some 0)))

/-- The circuits `T` do what the program `p` does, at its cost, as long as the pool has room. -/
structure Program.Implemented [Fintype C] [Fintype S] [Fintype W] [DecidableEq W] (p : Program σ C W E) (blank : S)
    (T : CircuitFamily σ (Machine.Control C L S) (Machine.Words W L) E) : Prop where
  /-- Each query is made twice, the second time to erase the answer from the port. -/
  queries : T.queries = 2 * p.queries
  cost : ∀ e kind, (T.given e).steps.cost kind ≤ p.cost kind
  /-- A run of the program changes the height of the pool by some `δ`. -/
  moves : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {O : Oracle σ V} {K : Submodule F2 V} {e s t}, p.Runs O K e s t →
    ∃ δ : ℤ, |δ| ≤ p.draws ∧ ∀ h : ℤ, |h| + p.draws ≤ L ∨ |h + δ| + p.draws ≤ L →
      (T.given e).Moves O K (Machine.state σ L blank s h) (Machine.state σ L blank t (h + δ))

end QuantumIdealCipher
