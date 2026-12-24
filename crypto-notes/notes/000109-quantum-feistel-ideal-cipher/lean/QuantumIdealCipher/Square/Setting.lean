import QuantumIdealCipher.Square.Storage
import QuantumIdealCipher.Square.Around
import QuantumIdealCipher.Worlds.RealWorld

/-! # The two worlds in the joint memory

Given a simulator's registers, we now say what the work space of the joint memory is, and which registers each world
sees. What is known about the circuits of a world on its own registers carries over to the whole memory, because the
registers of the other world are empty. -/

noncomputable section
namespace QuantumIdealCipher
open Joint
set_option synthInstance.maxSize 2048
variable {net : Network} {R B W O P V : Type}

/-- The control registers that are idle between queries. -/
@[ext] structure WorkControl (net : Network) (R B : Type) where
  /-- The requests of the real world. -/
  real : net.roundShape.Request × Unit × net.roundShape.Request
  /-- The requests that the ideal world makes of the cipher, for the simulator and for the distinguisher. -/
  (port relay : net.cipherShape.Request)
  simulator : R
  map : B

instance [Fintype R] [Fintype B] : Fintype (WorkControl net R B) :=
  .ofInjective (fun b => (b.real, b.port, b.relay, b.simulator, b.map)) fun b b' same => by
    simpa only [WorkControl.ext_iff, Prod.mk.injEq] using same

structure WorkControl.Idle (b : WorkControl net R B) (simulator : Set R) (map : Set B) : Prop where
  real : b.real = default
  port : b.port = default
  relay : b.relay = default
  simulator : b.simulator ∈ simulator
  map : b.map ∈ map

/-- The work words of the real world, of the ideal world, and of the map between them. -/
inductive WorkWords (net : Network) (W O : Type) : Type
  | real (w : net.roundShape.Port ⊕ Fin net.r)
  | ideal (w : net.cipherShape.Port ⊕ W)
  | map (w : O)

def WorkWords.equiv : (net.roundShape.Port ⊕ Fin net.r) ⊕ (net.cipherShape.Port ⊕ W) ⊕ O ≃ WorkWords net W O :=
  proxy_equiv% (WorkWords net W O)

instance [Fintype W] [Fintype O] : Fintype (WorkWords net W O) := .ofEquiv _ WorkWords.equiv

/-- All that the joint memory depends on. -/
structure Setting (net : Network) : Type 1 where
  {cells pool : ℕ}
  {C W R : Type}
  [fintypeC : Fintype C] [decidableEqC : DecidableEq C]
  [fintypeW : Fintype W] [decidableEqW : DecidableEq W]
  [fintypeR : Fintype R]
  /-- The simulator's registers. -/
  storage : Storage net cells pool C W R
  cipherCells : ℕ
  /-- The work space of the map `Ψ`. -/
  map : Workspace

namespace Setting

attribute [instance] fintypeC decidableEqC fintypeW decidableEqW fintypeR

variable (S : Setting net)

@[reducible] def joint : Joint net where
  cells := S.cells
  cipherCells := S.cipherCells
  pool := S.pool
  work :=
    { Control := WorkControl net S.R S.map.Control
      Words := WorkWords net S.W S.map.Words
      idle := {b | b.Idle S.storage.idle S.map.idle}
      nonempty := S.map.nonempty.elim fun b idle =>
        ⟨⟨default, default, default, S.storage.someIdle, b⟩, rfl, rfl, rfl, S.storage.someIdle.2, idle⟩ }

/-- A circuit with which the simulator may answer a request. -/
abbrev Answer : Type := OracleCircuit net.cipherShape S.C (net.roundShape.Port ⊕ S.W)

/-- The registers of the real world. -/
def realView : View (ServerControl net.roundShape S.cells Unit) (ServerWords net.roundShape S.cells (Fin net.r))
    S.joint.Control S.joint.Register where
  get c := (c.work.real, c.real)
  set c a := { c with real := a.2, work := { c.work with real := a.1 } }
  base := (default, noLabels, none)
  word := Sum.elim (fun w => .work (.real w)) (Register.real (J := S.joint))
  word_injective := by rintro (a | a) (b | b) ⟨⟩ <;> rfl

/-- Where a word of the simulator lies in the joint memory. -/
def simulatorWord (w : S.W) : S.joint.Register :=
  (S.storage.role w).elim (.work (.ideal (.inr w))) (Sum.elim (fun c => .rounds c) fun p => .pool p)

/-- Where the words of the ideal world lie in the joint memory. -/
abbrev idealWord : ServerWords net.cipherShape S.cipherCells S.W → S.joint.Register :=
  Sum.elim (Sum.elim (fun w => .work (.ideal (.inl w))) S.simulatorWord) (Register.ciphers (J := S.joint))

theorem idealWord_injective : Function.Injective S.idealWord := by
  let back : S.joint.Register → Option (ServerWords net.cipherShape S.cipherCells S.W)
    | .rounds c => some (.inl (.inr (S.storage.register (.inl c))))
    | .pool p => some (.inl (.inr (S.storage.register (.inr p))))
    | .ciphers c => some (.inr c)
    | .work (.ideal w) => some (.inl w)
    | _ => none
  have own (w : S.W) : back (S.simulatorWord w) = some (.inl (.inr w)) := by
    rcases role : S.storage.role w with _ | c | p <;> rw [simulatorWord, role]
    · rfl
    · exact (S.storage.role_eq _ _).1 role ▸ rfl
    · exact (S.storage.role_eq _ _).1 role ▸ rfl
  have inverse : ∀ i, back (S.idealWord i) = some i := Sum.rec (Sum.rec (fun _ => rfl) own) fun _ => rfl
  exact fun i j same => Option.some.inj (by rw [← inverse i, same, inverse j])

/-- The registers of the ideal world. -/
def idealView : View (ServerControl net.cipherShape S.cipherCells S.C) (ServerWords net.cipherShape S.cipherCells S.W)
    S.joint.Control S.joint.Register where
  get c := ((c.work.port, S.storage.control.symm ((c.rounds, c.pool), c.work.simulator), c.work.relay), c.ciphers)
  set c a :=
    let own := S.storage.control a.1.2.1
    { c with
      rounds := own.1.1
      pool := own.1.2
      ciphers := a.2
      work := { c.work with port := a.1.1, simulator := own.2, relay := a.1.2.2 } }
  base :=
    ((default, S.storage.control.symm ((noLabels, Pool.flags S.pool 0), S.storage.someIdle), default), noLabels, none)
  word := S.idealWord
  word_injective := S.idealWord_injective
  get_set _ _ := by simp
  set_get _ := by simp

/-- The words that the ideal world sees are those of the simulator and of the cipher's table. -/
theorem words_idealView [AddCommGroup V] (X : S.joint.Contents V) (rest : S.R) :
    ∀ i, X.words (S.idealView.word i) = (serverState (S.storage.sketch X.rounds X.height rest) X.ciphers.sketch).2 i
  | .inl (.inl _) => rfl
  | .inl (.inr w) => by
    change X.words (S.simulatorWord w) = (S.storage.role w).elim _ _
    rw [simulatorWord]
    rcases S.storage.role w with _ | c | p <;> rfl
  | .inr _ => rfl

variable {S} [Fintype P] [DecidableEq P] [AddCommGroup V] [Module F2 V] {K : Submodule F2 V}
  {F : Oracle net.roundShape V} {x x' : P → V} {H H' : ℕ}

theorem realAnswer_of_moves {T : TestCircuit _ (P ⊕ ServerWords net.roundShape S.cells (Fin net.r))}
    (h : ∀ table : Sketch _ _ V, table.Shows (F.held (withWords K x)) →
      ∃ table' : Sketch _ _ V, table'.Shows (F.held (withWords K x')) ∧
        T.Moves K (.called x (realState table)) (.called x' (realState table'))) :
    RealAnswer (T.place (S.realView.placement.withQuery P)) F K x x' := by
  intro X real
  obtain ⟨_, ⟨table', holds, rfl⟩, moves⟩ := h _ ⟨_, real.real, rfl⟩
  refine ⟨{ X with real := table' }, { real with real := holds }, View.Sees.answers ?_ moves⟩
  exact
    { get := Prod.ext real.work.real rfl
      set := Control.ext rfl rfl rfl rfl (WorkControl.ext real.work.real.symm rfl rfl rfl rfl) rfl
      before := by rintro (_ | _) <;> rfl
      after := by rintro (_ | _) <;> rfl
      others w := by
        by_cases seen : ∃ c, w = .real c
        · exact .inl (seen.elim fun c same => ⟨.inr c, same.symm⟩)
        refine .inr ⟨?_, real.zeroOrFresh (w := w) fun ⟨c, same, _⟩ => seen ⟨c, same⟩⟩
        cases w with
        | real c => exact absurd ⟨c, rfl⟩ seen
        | _ => rfl }

theorem idealAnswer_of_moves {T : TestCircuit _ (P ⊕ ServerWords net.cipherShape S.cipherCells S.W)}
    (h : ∀ own (table : Sketch _ _ V), S.storage.Holds (ideal F (withWords K x)) H own →
      table.Shows (idealCiphers F (withWords K x)) →
      ∃ own', S.storage.Holds (ideal F (withWords K x')) H' own' ∧
        ∃ table' : Sketch _ _ V, table'.Shows (idealCiphers F (withWords K x')) ∧
          T.Moves K (.called x (serverState own table)) (.called x' (serverState own' table')))
    (room : H' ≤ S.pool) : IdealAnswer (T.place (S.idealView.placement.withQuery P)) F K x x' H H' := by
  intro Y holds low
  obtain ⟨_, ⟨rounds, height, rest, hrounds, low', idle⟩, _, ⟨ciphers, hciphers, rfl⟩, moves⟩ :=
    h _ _ ⟨Y.rounds, Y.height, Y.work.simulator, holds.rounds, low, holds.work.simulator⟩ ⟨_, holds.ciphers, rfl⟩
  let Y' : S.joint.Contents V := { Y with rounds, ciphers, height, work := { Y.work with simulator := rest } }
  have holds' : Y'.IsIdeal F (withWords K x') :=
    ⟨holds.real, hrounds, hciphers, low'.trans (Int.ofNat_le.2 room), { holds.work with simulator := idle }⟩
  refine ⟨Y', holds', low', View.Sees.answers ?_ moves⟩
  exact
    { get := Prod.ext (Prod.ext holds.work.port (Prod.ext rfl holds.work.relay)) rfl
      set := by
        simp [Y', idealView, serverState, Storage.sketch, Contents.control, Table.sketch, holds.work.port,
          holds.work.relay]
      before := S.words_idealView Y _
      after := S.words_idealView Y' rest
      others w := by
        cases w with
        | real c => exact .inr ⟨rfl, holds.real.zeroOrFresh (holds.real.no_tag c.1)⟩
        | rounds c => exact .inl ⟨.inl (.inr (S.storage.register (.inl c))), by simp [idealView, simulatorWord]⟩
        | ciphers c => exact .inl ⟨.inr c, rfl⟩
        | pool p => exact .inl ⟨.inl (.inr (S.storage.register (.inr p))), by simp [idealView, simulatorWord]⟩
        | work _ => exact .inr ⟨rfl, zeroOrFresh_zero⟩ }

end Setting
end QuantumIdealCipher
