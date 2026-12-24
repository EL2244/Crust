import QuantumIdealCipher.Equivalence.PrivateCipher.GrowingTable
import QuantumIdealCipher.Gates.Reserve

/-! # The table gains one cell at each call

Until call number `j`, cell `j` waits in the uniform superposition of its die and its spare words. So it may as well be
prepared just before that call. This takes the place of the map `Grow` of Definition 14.2. -/

noncomputable section
namespace QuantumIdealCipher.GrowingTable
open Shared.Quantum Compressed
set_option synthInstance.maxSize 2048
variable {σ : Shape} {s n : ℕ}

/-- What a new cell needs: its die and its spare words. -/
abbrev NewCell (σ : Shape) (n j : ℕ) : Type := Dice (fun _ : Unit => j) × σ.Block (Word n)

def addCell (j : ℕ) : Table σ j (Word n) × NewCell σ n j → Memory σ (j + 1) n
  | (T, die, spare) => Table.atRest <| .setFront T ((fun _ => none, fun _ => Fin.ofNat _ (die ()).val),
    fun c => c.2.elim (fun _ => 0) fun w => if w.1 then spare w.2 else 0)

def lastCell (j : ℕ) : Memory σ (j + 1) n → Table σ j (Word n) × NewCell σ n j
  | ((labels, _), words) =>
    (Table.front j.le_succ (labels, words), fun _ => Fin.ofNat _ (labels.2 (.last j)).val,
      fun l => words (.last j, .inr (true, l)))

theorem lastCell_addCell (j : ℕ) (p : Table σ j (Word n) × NewCell σ n j) : lastCell j (addCell j p) = p := by
  refine Prod.ext (Table.front_setFront ..) (Prod.ext (funext fun _ => ?_) (funext fun _ => dite_eq_right (lt_irrefl j)))
  refine (Fin.ofNat_val_eq_self _).trans ((dite_eq_right (lt_irrefl j)).trans (Fin.ofNat_val_eq_self _))

theorem exists_addCell (j : ℕ) (T : Table σ j (Word n)) (m : Memory σ (j + 1) n) : (∃ new, addCell j (T, new) = m) ↔
    Table.front j.le_succ (m.1.1, m.2) = T ∧ Table.Blank (m.1.1, m.2) (.last j) ∧ m.1.2 = none := by
  have last := lt_irrefl j
  constructor
  · rintro ⟨new, rfl⟩
    exact ⟨Table.front_setFront .., ⟨dite_eq_right last, fun a => (dite_eq_right last).trans (by cases a <;> rfl)⟩, rfl⟩
  rintro ⟨rfl, ⟨tag, zero⟩, cursor⟩
  refine ⟨(lastCell j m).2, Prod.ext (Prod.ext (Prod.ext ?tags ?dice) cursor.symm) (funext fun ⟨i, p⟩ => ?words)⟩
  case tags => exact funext (Fin.lastCases ((dite_eq_right last).trans tag.symm) fun i => dite_eq_left i.2)
  case dice =>
    exact funext <| Fin.lastCases
      ((dite_eq_right last).trans ((Fin.ofNat_val_eq_self _).trans (Fin.ofNat_val_eq_self _))) fun i => dite_eq_left i.2
  case words =>
    refine Fin.lastCases ((dite_eq_right last).trans ?_) (fun i => dite_eq_left i.2) i
    rcases p with l | ⟨_ | _, l⟩
    exacts [(zero (.inl l)).symm, (zero (.inr l)).symm, rfl]

/-- After a call, its cursor is set aside. -/
def dropCursor (j : ℕ) : Memory σ (j + 1) n ≃ Table σ (j + 1) (Word n) × Cursor (j + 1) :=
  ⟨fun m => ((m.1.1, m.2), m.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩

/-- Before call number `j`, the first cells are the table `T` and the other registers are waiting. -/
def Before (j : ℕ) (T : Table σ j (Word n)) (z : Reserve σ s n) : Prop := ∃ le : j ≤ s, z.1.front le = T ∧ Waiting j z

section
variable {j : Fin s} (a : Memory σ (j + 1) n) (r : Rest σ n j)

theorem waiting_splitAt : Waiting (j + 1) (splitAt j (a, r)) ↔ Waiting (j + 1) r.1 :=
  forall₂_congr fun i late => by rw [blank_splitAt a r late, cursor_splitAt_of_ne a r (Fin.ne_of_gt late)]

theorem before_succ_splitAt (T) : Before (j + 1) T (splitAt j (a, r)) ↔ (a.1.1, a.2) = T ∧ Waiting (j + 1) r.1 := by
  rw [← waiting_splitAt a r, ← front_splitAt a r]
  exact exists_prop_of_true j.2

theorem before_splitAt (T) :
    Before j T (splitAt j (a, r)) ↔ (∃ new, addCell j (T, new) = a) ∧ Waiting (j + 1) r.1 := by
  rw [exists_addCell, ← waiting_splitAt a r, ← front_splitAt a r, ← cursor_splitAt a r]
  generalize splitAt j (a, r) = z
  constructor
  · exact fun ⟨_, front, waiting⟩ => ⟨⟨front, waiting j le_rfl⟩, fun i late => waiting i (by omega)⟩
  · refine fun ⟨⟨front, here⟩, later⟩ => ⟨j.2.le, front, fun i late => ?_⟩
    obtain rfl | other := eq_or_ne i j
    exacts [here, later i (by omega)]

end

/-- The growing table keeps its unused cells in reserve. -/
theorem reserves {Q Q₀ : Type} [Fintype Q] [DecidableEq Q] [Fintype Q₀] [DecidableEq Q₀]
    (registers : Q ≃ Q₀ × Question σ n) (pass : Op Q₀) {q : ℕ} (room : q ≤ s) (blank) :
    Growth.Reserves (M := fun j => Table σ j (Word n)) (fun j => call registers pass (j + 1)) addCell dropCursor blank
      (oracle registers pass s) q Before fun j lt z => z.2 ⟨j, lt.trans_le room⟩ := by
  have only (T T' : Table σ 0 (Word n)) : T = T' :=
    Prod.ext (Prod.ext (funext (·.elim0)) (funext (·.elim0))) (funext (·.1.elim0))
  have first (T) (z : Reserve σ s n) : Waiting 0 z ↔ Before 0 T z := ⟨fun h => ⟨s.zero_le, only .., h⟩, fun h => h.2.2⟩
  refine ⟨congrArg evenOver (funext fun z => propext (first _ z)), fun _ _ _ _ _ => only ..,
    fun T => exists_waiting.imp fun z => (first T z).1, fun j hj => ?_⟩
  have lt := hj.trans_le room
  exact ⟨_, inferInstance, splitAt ⟨j, lt⟩, fun r => Waiting (j + 1) r.1,
    { acts := fun a r ψ y => actsOn_call registers pass ⟨j, lt⟩ r ψ (y, a)
      before := before_splitAt (j := ⟨j, lt⟩)
      after := before_succ_splitAt (j := ⟨j, lt⟩)
      junk_eq := cursor_splitAt (j := ⟨j, lt⟩)
      older := fun a r i earlier a' =>
        have other : (⟨i, earlier.trans lt⟩ : Fin s) ≠ ⟨j, lt⟩ := Fin.ne_of_lt earlier
        (cursor_splitAt_of_ne a' r other).trans (cursor_splitAt_of_ne a r other).symm }⟩

end QuantumIdealCipher.GrowingTable
