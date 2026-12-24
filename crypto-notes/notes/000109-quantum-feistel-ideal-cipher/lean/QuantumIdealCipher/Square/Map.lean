import QuantumIdealCipher.Square.Setting
import QuantumIdealCipher.Square.Draining
import QuantumIdealCipher.Convert
import QuantumIdealCipher.Compiler

/-! # The map between the worlds as a test circuit

`Ψ` moves the spare words of the two compressed oracles to the pool, runs the compiled program `convert` on the first
`s` cells of the tables, and gives the cells that are then empty their spare words. That it turns the real database into
the ideal one (`converts_mapCircuit`) is what Lemma 12.8 gives in the paper. -/

noncomputable section
namespace QuantumIdealCipher
open Joint
set_option synthInstance.maxSize 2048
variable {net : Network} {s s' L : ℕ} {C W R Scratch V : Type}

/-- A circuit for `Ψ`, with the constant `a` in the bounds on what it uses. -/
structure Setting.Map (S : Setting net) (a : ℕ) where
  circuit : S.joint.Circuit
  converts : Converts circuit (a * S.cells ^ 2)
  cost : ∀ kind, circuit.cost kind ≤ (a * S.cells ^ kind.degree : ℕ)
  words : Fintype.card S.map.Words ≤ a * S.cells

/-- The words of the real table, and of as many cells of the cipher's table. -/
def Joint.frontWords (J : Joint net) (le : J.cells ≤ J.cipherCells) : List J.Register :=
  Finset.toList <| Finset.univ.image <|
    Sum.elim Register.real fun c : Cells net.cipherShape J.cells => .ciphers (c.1.castLE le, c.2)

theorem Joint.length_frontWords (J : Joint net) (le : J.cells ≤ J.cipherCells) :
    (J.frontWords le).length ≤ 6 * J.cells := by
  have bounds := net.bounds
  have ciphers : J.cells * (2 - net.d + 2 * net.d) ≤ J.cells * 4 := Nat.mul_le_mul_left _ (by omega)
  refine (Finset.length_toList _).trans_le (Finset.card_image_le.trans ?_)
  simp
  omega

section Drained
variable {J : Joint net} (le : J.cells ≤ J.cipherCells) [AddCommGroup V] {X : J.Contents V}
  {passed : Criterion → Bool} {h : ℤ}

/-- After draining, the real table holds zero in all its empty cells. -/
theorem Joint.drained_real {D} (holds : X.real.Holds D) (c : Cells net.roundShape J.cells) :
    (X.drained passed (J.frontWords le) h).2 (.real c) = some (X.real.2 c) := by
  have front : .real c ∈ J.frontWords le :=
    Finset.mem_toList.2 (Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl c)))
  by_cases spare : X.real.1.Spare c
  · exact (ite_eq_left ⟨front, spare⟩).trans (congrArg some (holds.word_eq_zero spare.1).symm)
  · exact (ite_eq_right fun both => spare both.2).trans (ite_eq_right spare)

/-- So does the front of the cipher's table. -/
theorem Joint.drained_ciphers {Γ} (holds : X.ciphers.Holds Γ) (c : Cells net.cipherShape J.cells) :
    (X.drained passed (J.frontWords le) h).2 (.ciphers (c.1.castLE le, c.2)) =
      some ((X.ciphers.firstCells le).2 c) := by
  have front : .ciphers (c.1.castLE le, c.2) ∈ J.frontWords le :=
    Finset.mem_toList.2 (Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr c)))
  by_cases spare : X.ciphers.1.Spare (c.1.castLE le, c.2)
  · exact (ite_eq_left ⟨front, spare⟩).trans (congrArg some (holds.word_eq_zero (c := (c.1.castLE le, c.2)) spare.1).symm)
  · exact (ite_eq_right fun both => spare both.2).trans (ite_eq_right spare)

end Drained

namespace Conversion
variable [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] [Fintype R] [Fintype Scratch]
  (st : Storage net s L C W R) (le : s ≤ s') (blank : Scratch)

variable (net s) in
/-- The registers of the compiled program that are neither one of the three tables nor the pool. -/
@[reducible] def workspace : Workspace where
  Control := Shape.absent.Request × (Labels net.roundShape s × Convert.Notes net s) × Scratch
  Words := Shape.absent.Port ⊕ (Cells net.roundShape s ⊕ Fin (s + s) × net.Coord) ⊕ Convert.Reg net s
  idle := Set.range fun dice => (default, ((fun _ => none, dice), {}), blank)
  nonempty := ⟨_, fun _ => 0, rfl⟩

variable (s') in
/-- The joint memory with this work space. -/
abbrev joint : Joint net := (Setting.mk st s' (workspace net s blank)).joint

/-- The registers of the compiled program. -/
def view : View (Shape.absent.Request × Machine.Control (Convert.Control net s) L Scratch)
    (Shape.absent.Port ⊕ Machine.Words (Convert.Reg net s) L) (joint s' st blank).Control
    (joint s' st blank).Register where
  get c :=
    let (request, notes, scratch) := c.work.map
    (request, ((c.real.1, c.rounds, (Labels.cut le c.ciphers.1).1, notes), c.pool), scratch)
  set c := fun (request, ((real, rounds, ciphers, notes), pool), scratch) =>
    { c with
      real := (real, c.real.2)
      rounds
      ciphers := ((Labels.cut le).symm (ciphers, (Labels.cut le c.ciphers.1).2), c.ciphers.2)
      pool
      work := { c.work with map := (request, notes, scratch) } }
  base := (default, ((noLabels, noLabels, noLabels, noLabels, {}), Pool.flags L 0), blank)
  word
    | .inl port => .work (.map (.inl port))
    | .inr (.inl (.inl c)) => .real c
    | .inr (.inl (.inr (.inl c))) => .rounds c
    | .inr (.inl (.inr (.inr (.inl c)))) => .ciphers (c.1.castLE le, c.2)
    | .inr (.inl (.inr (.inr (.inr own)))) => .work (.map (.inr (.inl own)))
    | .inr (.inr (.inl p)) => .pool p
    | .inr (.inr (.inr copy)) => .work (.map (.inr (.inr copy)))
  word_injective := by
    rintro (a | (a | a | ⟨⟨a, _⟩, _⟩ | a) | a | a) (b | (b | b | ⟨⟨b, _⟩, _⟩ | b) | b | b) ⟨⟩ <;> rfl
  get_set _ _ := by simp only [Equiv.apply_symm_apply]
  set_get _ := by simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  set_set _ _ _ := by simp only [Equiv.apply_symm_apply]

/-- **The circuit `Ψ`**, given a circuit `T` for the program. -/
def mapCircuit (T : CircuitFamily .absent (Machine.Control (Convert.Control net s) L Scratch)
    (Machine.Words (Convert.Reg net s) L) Unit) : (joint s' st blank).Circuit :=
  drain ((joint s' st blank).frontWords le) ++ (T.given ()).steps.place (view st le blank).placement ++
    (drain ((joint s' st blank).frontWords le)).inv

variable {st blank} [AddCommGroup V] {X Y : (joint s' st blank).Contents V}
  {u u' : Convert.Control net s × (Convert.Reg net s → V)}

/-- Once drained, `X` and `Y` differ only in the registers of the program, where they hold `u` and `u'`. -/
def Differ (X Y : (joint s' st blank).Contents V) (u u' : Convert.Control net s × (Convert.Reg net s → V)) : Prop :=
  ∀ passed h h', (view st le blank).Sees (Machine.state .absent L blank u h) (Machine.state .absent L blank u' h')
    (X.drained passed ((joint s' st blank).frontWords le) h) (Y.drained passed ((joint s' st blank).frontWords le) h')

theorem words_view {D Γ} (real : X.real.Holds D) (ciphers : X.ciphers.Holds Γ) (passed h labels i) :
    (X.drained passed ((joint s' st blank).frontWords le) h).2 ((view st le blank).word i) =
      (Machine.state .absent L blank (Convert.Memory.state
        { real := X.real, rounds := X.rounds, ciphers := X.ciphers.firstCells le, full := (labels, 0) }) h).2 i := by
  rcases i with _ | (c | _ | c | _ | _) | _ | _
  case inr.inl.inl => exact drained_real (J := joint s' st blank) le real c
  case inr.inl.inr.inr.inl => exact drained_ciphers (J := joint s' st blank) le ciphers c
  all_goals exact ite_eq_right fun both => both.2

/-- The program does not see the other work words, nor the later cells of the cipher's table, which are empty. -/
theorem others_view (ends : X.ciphers.EndsBy s) (ends' : Y.ciphers.EndsBy s) (passed l h h' w) :
    (∃ i, (view st le blank).word i = w) ∨
      (Y.drained passed l h').2 w = (X.drained passed l h).2 w ∧ ZeroOrFresh ((X.drained passed l h).2 w) := by
  rcases w with c | c | ⟨i, p⟩ | p | w
  · exact .inl ⟨.inr (.inl (.inl c)), rfl⟩
  · exact .inl ⟨.inr (.inl (.inr (.inl c))), rfl⟩
  · rcases lt_or_ge i.val s with front | later
    · exact .inl ⟨.inr (.inl (.inr (.inr (.inl (⟨i, front⟩, p))))), rfl⟩
    refine .inr ⟨?_, ?_⟩
    · simp [Contents.drained, Control.Spare, Contents.control, Contents.words, Table.sketch, Labels.Spare,
        ends.tag i later, ends.word i later, ends'.tag i later, ends'.word i later]
    · simp only [Contents.drained, Contents.words, Table.sketch, ends.word i later]
      split_ifs <;> simp [ZeroOrFresh]
  · exact .inl ⟨.inr (.inr (.inl p)), rfl⟩
  · exact .inr (by simp [Contents.drained, Contents.words, ZeroOrFresh])

variable [Module F2 V] {K : Submodule F2 V}

/-- The drained memory is a state of the program, and whatever the program makes of it is again a drained memory. -/
theorem exists_stores {D A Γ} (holds : X.Holds D A Γ) (small : Γ.ncard ≤ s) :
    ∃ u, Convert.Stores D A Γ ∅ u ∧ ∀ {D' A' Γ' u'}, Convert.Stores D' A' Γ' ∅ u' →
      ∃ Y, Differ le X Y u u' ∧ ∀ h : ℤ, |h| ≤ L → (Y.atHeight h).Holds D' A' Γ' := by
  obtain ⟨real, rounds, ciphers, height, requests, port, relay, simulator, map⟩ := X
  obtain ⟨dice, rfl⟩ := holds.work.map
  obtain ⟨front, ends⟩ := holds.ciphers.firstCells le small
  refine ⟨_, ⟨real, rounds, _, ((fun _ => none, dice), 0), holds.real, holds.rounds, front,
    Table.holds_nothing fun _ => rfl, rfl⟩, ?_⟩
  rintro D' A' Γ' _ ⟨real', rounds', front', full, hreal, hrounds, hfront, empty, rfl⟩
  obtain ⟨dice', rfl⟩ := empty.exists_dice
  obtain ⟨ciphers', rfl, ends', later⟩ := ends.exists_with_front le front'
  have hciphers := hfront.of_firstCells le ends'
  let Y : (joint s' st blank).Contents V :=
    ⟨real', rounds', ciphers', 0, requests, port, relay, simulator, default, ((fun _ => none, dice'), {}), blank⟩
  refine ⟨Y, fun passed h h' => ?_,
    fun h low => ⟨hreal, hrounds, hciphers, low, { holds.work with map := ⟨dice', rfl⟩ }⟩⟩
  exact
    { get := rfl
      set := Control.ext rfl rfl (Prod.ext ((Labels.cut le).symm_apply_eq.2 (Prod.ext rfl later.symm)) rfl) rfl rfl rfl
      before := words_view le holds.real holds.ciphers passed h _
      after := words_view le (X := Y) hreal hciphers passed h' _
      others := others_view le (Y := Y) ends ends' passed _ h h' }

variable {T : CircuitFamily .absent (Machine.Control (Convert.Control net s) L Scratch)
  (Machine.Words (Convert.Reg net s) L) Unit} (implemented : (Convert.convert net s).Implemented blank T) {δ : ℕ}
include implemented

/-- `Ψ` follows a run of the program, if the pool has room at one of its ends. -/
theorem mapCircuit_moves (draws : (Convert.convert net s).draws + 12 * s ≤ δ)
    (runs : (Convert.convert net s).Runs .absent K () u u') (differ : Differ le X Y u u') :
    ∃ e : ℤ, |e| ≤ δ ∧ ∀ (passed) (h h' : ℤ), h' = h + e → |h| + δ ≤ L ∨ |h'| + δ ≤ L →
      (mapCircuit st le blank T).Moves K ((X.atHeight h).sketch passed) ((Y.atHeight h').sketch passed) := by
  have length : _ ≤ 6 * s := (joint s' st blank).length_frontWords le
  have nodup : ((joint s' st blank).frontWords le).Nodup := Finset.nodup_toList _
  obtain ⟨k, hk, first⟩ := X.drain_moves K nodup
  obtain ⟨e, bounded, middle⟩ := implemented.moves runs
  obtain ⟨k', hk', last⟩ := Y.drain_moves K nodup
  have pool : (joint s' st blank).pool = L := rfl
  simp only [abs_eq_max_neg] at bounded middle ⊢
  refine ⟨-k + e + k', by omega, fun passed h h' moved room => ?_⟩
  have first := first passed h (h - k) (by omega) (by omega) (by omega)
  have middle := (differ passed _ _).moves (middle (h - k) (by omega)).of_absent
  have last := last passed h' (h - k + e) (by omega) (by omega) (by omega)
  exact (first.append middle).append last.inv

omit [AddCommGroup V] [Module F2 V] in
theorem converts_mapCircuit (draws : (Convert.convert net s).draws + 12 * s ≤ δ) :
    Converts (mapCircuit st le blank T) δ where
  forward {V _ _ F K X} fits real (room : δ ≤ L) := by
    obtain ⟨u, stores, other⟩ := exists_stores le real.toHolds (by simp)
    obtain ⟨u', stores', runs⟩ := (Convert.convert_takes fits).1 u stores
    obtain ⟨Y, differ, holds⟩ := other stores'
    obtain ⟨e, low, moves⟩ := mapCircuit_moves le implemented draws runs differ
    refine ⟨Y.atHeight e, holds e (by omega), low, fun passed => moves passed X.height e ?_ (.inl ?_)⟩
    · rw [real.level, zero_add]
    · simpa [real.level] using room
  backward {V _ _ F K Y} fits ideal (room : |Y.height| + δ ≤ L) := by
    obtain ⟨u', stores', other⟩ := exists_stores le ideal fits.idealCiphers
    obtain ⟨u, stores, runs⟩ := (Convert.convert_takes fits).2 u' stores'
    obtain ⟨X, differ, holds⟩ := other stores
    obtain ⟨e, low, moves⟩ := mapCircuit_moves le implemented draws runs fun passed h h' => (differ passed h' h).symm
    refine ⟨X.atHeight (Y.height - e), holds _ ?_, moves _ _ Y.height (by omega) (.inr room)⟩
    exact (abs_sub _ _).trans (by omega)
  few_ciphers := by
    have drains := drain_preserves (l := (joint s' st blank).frontWords le) (A := fewCiphers _) fun _ few _ => few
    refine (drains.append (View.preserves _ _ fun c few a => ⟨fun i later => ?_, few.2⟩)).append drains.inv
    exact (dite_eq_right (Nat.not_lt.2 later)).trans (few.1 i later)
  records passed := by
    have drains := drain_preserves (l := (joint s' st blank).frontWords le) (A := {c | c.passed = passed})
      fun _ same _ => same
    exact (drains.append (View.preserves _ _ fun _ same _ => same)).append drains.inv

omit [AddCommGroup V] [Module F2 V] in
theorem cost_mapCircuit (kind : TestKind) :
    (mapCircuit st le blank T).cost kind ≤ (Convert.convert net s).cost kind := by
  simp only [mapCircuit, TestCircuit.cost_append, TestCircuit.cost_inv, drain_cost, zero_add, add_zero]
  exact (TestCircuit.cost_placeIf ..).trans (implemented.cost () kind)

end Conversion

open Conversion in
/-- **Beside any simulator there is a map `Ψ`**, with a constant that depends only on the number of rounds. -/
theorem exists_map (r : ℕ) : ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ {net : Network} {s s' L : ℕ} {C W R : Type} [Fintype C]
    [DecidableEq C] [Fintype W] [DecidableEq W] [Fintype R] (st : Storage net s L C W R), net.r = r → 1 ≤ s → s ≤ s' →
      ∃ work, Nonempty ((Setting.mk st s' work).Map a) := by
  obtain ⟨c, costs⟩ := Convert.convert_cost r
  refine ⟨2 * c + 12, fun a large net s s' L C W R _ _ _ _ _ st hr hs le => ?_⟩
  obtain ⟨draws, equality, uniformity, words⟩ := costs net s hr hs
  obtain ⟨_, T, implemented⟩ := (Convert.convert net s).exists_implemented L
  refine ⟨workspace net s 0, ⟨mapCircuit st le 0 T, converts_mapCircuit le implemented ?_, fun kind => ?_, ?_⟩⟩
  · calc _ ≤ c * s ^ 2 + 12 * s ^ 2 := add_le_add draws (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero s))
      _ ≤ a * s ^ 2 := (add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega))
  · calc _ ≤ (Convert.convert net s).cost kind := cost_mapCircuit le implemented kind
      _ ≤ c * s ^ kind.degree := by cases kind <;> assumption
      _ ≤ (a * s ^ kind.degree : ℕ) := by exact_mod_cast Nat.mul_le_mul_right _ (by omega)
  · refine le_trans (b := (2 * c + 12) * s) ?_ (Nat.mul_le_mul_right s large)
    change Fintype.card (_ ⊕ (_ ⊕ _) ⊕ Convert.Reg net s) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin] at words ⊢
    linarith [Nat.zero_le (Fintype.card (Cells net.cipherShape s)), Nat.zero_le (Fintype.card (Cells net.roundShape s))]

end QuantumIdealCipher
