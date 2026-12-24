import QuantumIdealCipher.Square.Views
import QuantumIdealCipher.Square.Tables
import QuantumIdealCipher.Square.Pools
import QuantumIdealCipher.Chains.Network

/-! # One memory for both worlds

The parts of the memory correspond to the registers of Section 12.1 of the paper, in which one round table serves both worlds. Here they are the table of
the real world's compressed oracle, the simulator's table, the table of the cipher's compressed oracle, and the pool of
fresh words. Everything else is work space.

The main result is that fresh words are neither created nor destroyed (`Holds.height_eq`). It saves us from counting
how many of them each circuit takes from the pool and gives back. -/

noncomputable section
namespace QuantumIdealCipher

/-- Registers that are only used during a query. Between queries their words are zero. Their control value is then one
of a whole set of idle values, because it includes the dice of further tables. -/
structure Workspace : Type 1 where
  (Control Words : Type)
  [fintypeControl : Fintype Control]
  [fintypeWords : Fintype Words]
  idle : Set Control
  nonempty : idle.Nonempty

attribute [instance] Workspace.fintypeControl Workspace.fintypeWords

/-- The dimensions of the joint memory. -/
structure Joint (net : Network) : Type 1 where
  /-- The number of cells in the real world's table, and in the simulator's. The paper calls it `s`. -/
  cells : ℕ
  /-- The number of cells in the cipher's table. The paper calls it `s'`. -/
  cipherCells : ℕ
  /-- How far the pool can move in either direction. -/
  pool : ℕ
  work : Workspace

/-- What a guard can check: that the real database is proper, that it is reduced, and, for the universal simulator, that
the ideal database has a small rank. -/
inductive Criterion : Type
  | proper
  | reduced
  | ranked
  deriving DecidableEq

instance : Fintype Criterion := ⟨{.proper, .reduced, .ranked}, fun criterion => by cases criterion <;> simp⟩

namespace Joint
variable {net : Network} (J : Joint net) {V : Type}

/-- The control register. -/
@[ext] structure Control : Type where
  real : Hidden net.roundShape J.cells
  rounds : Labels net.roundShape J.cells
  ciphers : Hidden net.cipherShape J.cipherCells
  pool : Pool J.pool → Bool
  work : J.work.Control
  /-- Where a guard records its findings. -/
  passed : Criterion → Bool

/-- The word registers. -/
inductive Register : Type
  | real (c : Cells net.roundShape J.cells)
  | rounds (c : Cells net.roundShape J.cells)
  | ciphers (c : Cells net.cipherShape J.cipherCells)
  | pool (p : Pool J.pool)
  | work (w : J.work.Words)

/-- What the memory holds between queries. -/
structure Contents (V : Type) : Type where
  real : Table net.roundShape J.cells V
  rounds : Table net.roundShape J.cells V
  ciphers : Table net.cipherShape J.cipherCells V
  height : ℤ
  work : J.work.Control

instance : DecidableEq J.Control := Classical.decEq _

instance : DecidableEq J.Register := Classical.decEq _

instance : Fintype J.Control :=
  .ofInjective (fun c => (c.real, c.rounds, c.ciphers, c.pool, c.work, c.passed)) fun c c' same => by
    simpa only [Control.ext_iff, Prod.mk.injEq] using same

/-- The word registers, as a disjoint union. -/
def registers : Cells net.roundShape J.cells ⊕ Cells net.roundShape J.cells ⊕ Cells net.cipherShape J.cipherCells ⊕
    Pool J.pool ⊕ J.work.Words ≃ J.Register := proxy_equiv% J.Register

instance : Fintype J.Register := .ofEquiv _ J.registers

/-- A circuit on the memory. -/
abbrev Circuit : Type := TestCircuit J.Control J.Register

/-- A circuit that answers a query with the words `P`. -/
abbrev Call (P : Type) [Fintype P] [DecidableEq P] : Type := TestCircuit J.Control (P ⊕ J.Register)

/-- The control values in which only the first cells of the cipher's table are in use. A search in that table is then
cheap, although the table is large. -/
def fewCiphers : Set J.Control := {c | c.ciphers.Within J.cells}

variable {J}

/-- Reorders the cells of the three tables. -/
def Register.reorder (π₁ π₂ : Equiv.Perm (Fin J.cells)) (π₃ : Equiv.Perm (Fin J.cipherCells)) : Equiv.Perm J.Register :=
  J.registers.symm.trans <| Equiv.trans (e₂ := J.registers) <|
    .sumCongr (π₁.prodCongr (.refl _)) (.sumCongr (π₂.prodCongr (.refl _)) (.sumCongr (π₃.prodCongr (.refl _)) 1))

namespace Control
variable (c : J.Control)

/-- The output words of the empty cells of the two compressed oracles. -/
def Spare : J.Register → Prop
  | .real w => c.real.1.Spare w
  | .ciphers w => c.ciphers.1.Spare w
  | _ => False

/-- The words that should be fresh. -/
def Fresh (w : J.Register) : Prop := c.Spare w ∨ ∃ p, w = .pool p ∧ c.pool p

/-- The words of the real world's entries. -/
def Stored (w : J.Register) : Prop := ∃ k, w = .real k ∧ c.real.1.1 k.1 ≠ none

/-- A control value of the real world between queries. Only the labels of the real table are free. -/
structure Rests : Prop where
  cursor : c.real.2 = none
  rounds : ∀ i, c.rounds.1 i = none
  ciphers : c.ciphers.Unused
  pool : c.pool = Pool.flags J.pool 0
  work : c.work ∈ J.work.idle
  passed : c.passed = fun _ => false

end Control

namespace Contents
variable (X : J.Contents V)

def control (passed : Criterion → Bool := fun _ => false) : J.Control :=
  ⟨(X.real.1, none), X.rounds.1, (X.ciphers.1, none), Pool.flags J.pool X.height, X.work, passed⟩

variable [AddCommGroup V]

def words : J.Register → Option V
  | .real c => X.real.sketch.2 c
  | .rounds c => some (X.rounds.2 c)
  | .ciphers c => X.ciphers.sketch.2 c
  | .pool p => Pool.words J.pool X.height p
  | .work _ => some 0

abbrev sketch (passed : Criterion → Bool := fun _ => false) : Sketch J.Control J.Register V :=
  (X.control passed, X.words)

/-- The three tables hold the given sets, and the work space is idle. Compare Definition 12.1 of the paper. -/
structure Holds (D S : Set (net.Round V)) (Γ : Set (net.Cipher V)) : Prop where
  real : X.real.Holds D
  rounds : X.rounds.Holds S
  ciphers : X.ciphers.Holds Γ
  height : |X.height| ≤ J.pool
  work : X.work ∈ J.work.idle

/-- The real world has the database `D`, and the ideal world has not been touched. -/
structure IsReal (D : Set (net.Round V)) : Prop extends X.Holds D ∅ ∅ where
  level : X.height = 0

variable {X} {Y : J.Contents V} {D S : Set (net.Round V)} {Γ : Set (net.Cipher V)} {w : J.Register}

theorem words_eq_none : X.words w = none ↔ X.control.Fresh w := by
  cases w <;> simp [words, Control.Fresh, Control.Spare, control, Table.sketch, Pool.words, Pool.flags, -Prod.exists]

theorem words_real {c : Cells net.roundShape J.cells} (occupied : X.real.1.1 c.1 ≠ none) :
    X.words (.real c) = some (X.real.2 c) := ite_eq_right fun spare : X.real.1.Spare c => occupied spare.1

theorem _root_.QuantumIdealCipher.Table.Holds.zeroOrFresh {σ : Shape} {s : ℕ} {T : Table σ s V} {A : Set (Entry σ V)}
    (h : T.Holds A) {c : Cells σ s} (empty : T.1.1 c.1 = none) : ZeroOrFresh (T.sketch.2 c) :=
  .ite (h.word_eq_zero empty ▸ zeroOrFresh_zero) _

/-- In the real world, every word that does not belong to an entry is zero or fresh. -/
theorem IsReal.zeroOrFresh (h : X.IsReal D) (other : ¬X.control.Stored w) : ZeroOrFresh (X.words w) := by
  cases w with
  | real c => exact h.real.zeroOrFresh (by_contra fun occupied => other ⟨c, rfl, occupied⟩)
  | rounds c => exact fun v named => (Option.some.inj named).symm.trans (h.rounds.no_word c)
  | ciphers c => exact h.ciphers.zeroOrFresh (h.ciphers.no_tag c.1)
  | pool p => exact zeroOrFresh_zero.ite _
  | work _ => exact zeroOrFresh_zero

theorem words_reorder {π₁ π₂ π₃} (real : Y.real.Reorders X.real π₁) (rounds : Y.rounds.Reorders X.rounds π₂)
    (ciphers : Y.ciphers.Reorders X.ciphers π₃) (height : Y.height = X.height) :
    ∀ w, Y.words w = X.words (Register.reorder π₁ π₂ π₃ w)
  | .real c => real.sketch c
  | .rounds c => congrArg some (rounds.word c)
  | .ciphers c => ciphers.sketch c
  | .pool p => congrArg (Pool.words J.pool · p) height
  | .work _ => rfl

/-- Two memories with the same sets and the same height have the same words, in another order. Compare the transitivity
in Lemma 12.2 (a). -/
theorem Holds.exists_perm (hX : X.Holds D S Γ) (hY : Y.Holds D S Γ) (height : Y.height = X.height) :
    ∃ τ : Equiv.Perm J.Register, ∀ w, Y.words w = X.words (τ w) := by
  obtain ⟨_, real⟩ := hX.real.exists_reorders hY.real
  obtain ⟨_, rounds⟩ := hX.rounds.exists_reorders hY.rounds
  obtain ⟨_, ciphers⟩ := hX.ciphers.exists_reorders hY.ciphers
  exact ⟨_, words_reorder real rounds ciphers height⟩

variable [Module F2 V] {K : Submodule F2 V}

theorem Holds.linked (hX : X.Holds D S Γ) (hY : Y.Holds D S Γ) (height : Y.height = X.height)
    (passed passed' : Criterion → Bool) : Sketch.Linked K (X.sketch passed) (Y.sketch passed') := by
  obtain ⟨τ, words⟩ := hX.exists_perm hY height
  exact ⟨_, Sketch.moves_ofPerms (.swap _ _) (fun _ => τ) (Equiv.swap_apply_left _ _) words⟩

/-- **Fresh words are neither created nor destroyed.** If a circuit brings back the query and the sets in the three
tables, it also brings back the height of the pool. -/
theorem Holds.height_eq {P : Type} [Fintype P] [DecidableEq P] (hX : X.Holds D S Γ) (hY : Y.Holds D S Γ) {x : P → V}
    (linked : Sketch.Linked K (.called x X.sketch) (.called x Y.sketch)) : X.height = Y.height := by
  wlog le : X.height ≤ Y.height generalizing X Y
  · exact (this hY hX linked.symm (by omega)).symm
  -- Put the tables back in their old order. Then the circuit has only replaced some fresh words by zero.
  let X' : J.Contents V := { X with height := Y.height }
  obtain ⟨_, reorder⟩ := hY.linked (K := withWords K x) (Y := X') { hX with height := hY.height } rfl _ fun _ => false
  obtain ⟨_, moves⟩ := linked.trans ⟨_, reorder.besideQuery⟩
  have same : (Sketch.called x X.sketch).2 = (Sketch.called x X'.sketch).2 := by
    refine TestCircuit.Moves.eq_of_spent (.inl moves) ?_
    rintro (_ | _ | _ | _ | p | _)
    case inr.pool =>
      simp only [Sketch.called, Sum.elim_inr, words, Pool.words, X']
      split_ifs <;> first | omega | simp
    all_goals exact .inl rfl
  refine Pool.height_ext hX.height hY.height fun p => ?_
  simpa [Sketch.called, words, Pool.words, X'] using congrArg (· (.inr (.pool p)) = none) same

end Contents
end Joint
end QuantumIdealCipher
