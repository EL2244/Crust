import QuantumIdealCipher.Square.OneCall
import QuantumIdealCipher.TestCircuits
import QuantumIdealCipher.Worlds.Servers

/-! # From sketches to symbolic states

The circuits are verified on sketches, in which fresh words have no names. The theorem on symbolic execution asks about
actual symbolic states. This file carries the one to the other. -/

noncomputable section
namespace QuantumIdealCipher
variable {C W P V : Type} {m m' m'' : Sketch C W V} {z z' : C × (W → V)}

namespace Sketch

/-- The state has the control value and the named words of the sketch. -/
structure Has (m : Sketch C W V) (z : C × (W → V)) : Prop where
  control : z.1 = m.1
  word : ∀ i v, m.2 i = some v → z.2 i = v

variable [Fintype W] [AddCommGroup V] [Module F2 V] {K : Submodule F2 V}

/-- The state is that of the sketch, up to a change of variables that fixes `K`. -/
def Describes (K : Submodule F2 V) (m : Sketch C W V) (z : C × (W → V)) : Prop := (named z).known K = m.known K

theorem Describes.control (h : m.Describes K z) : z.1 = m.1 := congrArg Prod.fst h

variable [DecidableEq W]

/-- A sketch describes a state that has its named words, if the other words pass their uniformity tests. -/
theorem Has.describes (h : m.Has z) (fresh : ∀ i, m.2 i = none → Passes K .uniformity z.2 (.reg i)) :
    m.Describes K z := by
  refine Prod.ext h.control (knowledge_eq_of_names fun i => ?_).symm
  cases hi : m.2 i with
  | none => exact .inr ⟨rfl, (congrFun (passes_knowledge K _ z.2) _).mpr (fresh i hi)⟩
  | some v => exact .inl (congrArg some (h.word i v hi).symm)

theorem moves_ofPerms (π : Equiv.Perm C) (τ : C → Equiv.Perm W) (control : π m.1 = m'.1)
    (words : ∀ i, m'.2 i = m.2 (τ m.1 i)) : TestCircuit.Moves [.ofPerms π τ] K m m' := by
  obtain ⟨_, y⟩ := m'
  subst control
  refine TestCircuit.Moves.linear π (fun i v h => .reg ((words i).symm.trans h)) fun i v h => ?_
  rw [matrixOfPerm_inv_val]
  exact .reg ((words _).trans (by simpa using h))

/-- If two sketches differ by a permutation of the words, nobody outside can tell their states apart once it is
undone. -/
theorem Describes.fixes (h : m.Describes K z) (h' : m'.Describes K z') {τ : Equiv.Perm W} (words : m'.2 = m.2 ∘ τ) :
    Fixes K z.2 (z'.2 ∘ τ.symm) := by
  intro a known
  have undo : TestCircuit.Moves [.ofPerms 1 fun _ => τ.symm] K m' (m'.1, m.2) :=
    moves_ofPerms _ _ rfl fun i => by simp [words]
  have back := undo.known_run h'
  rw [TestCircuit.run_cons, Step.run_ofPerms] at back
  have same := congrFun₂ ((congrArg Prod.snd back).trans (congrArg Prod.snd h).symm) a (combine z.2 a)
  exact sums_some.1 (same.mpr ⟨sums_some.2 rfl, known⟩).1

/-- Some circuit leads from one sketch to the other. -/
def Linked (K : Submodule F2 V) (m m' : Sketch C W V) : Prop := ∃ T : TestCircuit C W, T.Moves K m m'

theorem Linked.symm [Finite C] : Linked K m m' → Linked K m' m := fun ⟨_, h⟩ => ⟨_, h.inv⟩

theorem Linked.trans : Linked K m m' → Linked K m' m'' → Linked K m m'' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.append h'⟩

end Sketch

/-! ## Guards on sketches -/

variable [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V] {K : Submodule F2 V} {g : Guard C W}

/-- The guard accepts the states that the sketch describes. -/
def Guard.Admits (g : Guard C W) (K : Submodule F2 V) (m : Sketch C W V) : Prop :=
  g.verdict (g.circuit.foldl (fun state S => S.runKnowledge state) (m.known K)).1

/-- A run on sketches shows that the guard accepts. -/
def Guard.Approves (g : Guard C W) (K : Submodule F2 V) (m : Sketch C W V) : Prop :=
  ∃ m', g.circuit.Moves K m m' ∧ g.verdict m'.1

theorem Guard.admits_iff (h : g.circuit.Moves K m m') : g.Admits K m ↔ g.verdict m'.1 := by
  rw [Admits, h]
  rfl

theorem Sketch.Describes.accepts_iff (h : m.Describes K z) (g : Guard C W) : g.accepts K z ↔ g.Admits K m :=
  (Guard.admits_iff ((TestCircuit.Moves.run g.circuit K z).congr (Eq.symm h) rfl)).symm

theorem Guard.accepts_iff_admits : g.accepts K z ↔ g.Admits K (.named z) :=
  Sketch.Describes.accepts_iff (m := .named z) rfl g

/-! ## Beside a query -/

variable [Fintype P] [DecidableEq P] {x : P → V}

theorem TestCircuit.Moves.besideQuery {T : TestCircuit C W} (h : T.Moves (withWords K x) m m') :
    (T.place (besideQuery P)).Moves K (.called x m) (.called x m') := by
  rw [Sketch.called, Sketch.called, ← besideQuery_join, ← besideQuery_join]
  exact TestCircuit.Moves.place (QuantumIdealCipher.besideQuery P) _ (by rwa [namedSpan_some])

theorem Sketch.Describes.besideQuery (h : m.Describes (withWords K x) z) :
    (Sketch.called x m).Describes K (z.1, Sum.elim x z.2) := by
  have named : Sketch.called x (.named z) = .named (z.1, Sum.elim x z.2) :=
    Prod.ext rfl (funext fun i => by cases i <;> rfl)
  have same := TestCircuit.Moves.besideQuery (show TestCircuit.Moves [] _ (.named z) m from h)
  rwa [named] at same

theorem Guard.Approves.besideQuery (h : g.Approves (withWords K x) m) : (g.besideQuery P).Admits K (.called x m) :=
  have ⟨_, moves, verdict⟩ := h
  (Guard.admits_iff (g := g.besideQuery P) moves.besideQuery).2 verdict

end QuantumIdealCipher
