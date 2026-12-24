import QuantumIdealCipher.Convert.Flags
import QuantumIdealCipher.Convert.Marks

/-! # Forgetting the database once its strong closure is stored

Mark where its entries lie in the full table, and use the marks to empty its own tables. The marks can then be erased,
because uniformity tests on the full table find them again. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Program Closure LinearMap
open Sim (Places ListsCycles)
variable {net : Network} {s : ℕ} {V : Type} [AddCommGroup V] {F : Oracle net.roundShape V}

/-! ## The program -/

/-- Which entries of the first view occur in the second, given which of their words are equal. -/
def shared {τ : Shape} (a b : View net s τ (Fin s)) (equal : Fin s → Fin s → τ.Part → Bool) (i : Fin s) : Bool :=
  (a i).isSome ∧ ∃ k, (a i).map Entry.tag = (b k).map Entry.tag ∧ ∀ p, equal i k p

/-- Sets the marks by comparing the tables. -/
def compare : Routine net s (Places net s) :=
  let rounds (c : Control net s) := tableView roundTable (roundTable.get c)
  let ciphers (c : Control net s) := tableView cipherTable (cipherTable.get c)
  let flags (place : Places net s) (c : Control net s)
      (equal : Fin s × Fin s × (net.roundShape.Part ⊕ net.cipherShape.Part) → Bool) :=
    (shared (fullView c) (rounds c) fun i k p => equal (i, k, .inl p),
      shared (ciphersOf place (fullView c)) (ciphers c) fun i k p => equal (i, k, .inr p))
  .observe .equality
    (fun place c t => t.2.2.elim (fun p => wordOf (fullView c t.1) p + wordOf (rounds c t.2.1) p)
      fun p => wordOf (ciphersOf place (fullView c) t.1) p + wordOf (ciphers c t.2.1) p)
    flags flags mark

/-- A uniformity test on the cells of the full table. -/
def onFull (u : CellTest net s) : Form (Reg net s) := fun w => (fullTable.cell? w).elim 0 fun k => u k.1 k.2

/-- Sets the marks by two batches of uniformity tests on the full table. -/
def recover (world : World) : Routine net s (Places net s) :=
  let flags (e : Places net s × (Fin s × Fin (net.r + net.d) → Bool)) (c : Control net s) :=
    world.flags (fun k => ((fullTable.get c).1 k).isSome) e.1 e.2
  .observe .uniformity (fun place _ (t : Fin s × Fin (net.r + net.d)) => onFull (pattern place t.1 t.2))
    (fun _ _ o => o) (fun _ _ o => o) <|
  .observe .uniformity (fun e _ t => onFull (leaf e.1 world.allowed e.2 t.1 t.2)) flags flags <|
  mark.call fun e => (e.1.1, e.2)

/-- Empties the two old tables, given where the complete cycles lie in the full table. -/
def erase (world : World) : Routine net s (Places net s) :=
  compare ;; (roundTable.store (slotsOf fun c => (notesOf c).roundMarks)).inv ;;
    (cipherTable.store (slotsOf fun c => (notesOf c).cipherMarks)).inv ;; (recover world).inv

/-- The tests that find the complete cycles. -/
def linkTest (c : Control net s) (t : Fin s × Fin s × Fin s) : Form (Reg net s) :=
  Sim.link (wordOf (fullView c t.1)) (wordOf (fullView c t.2.1)) (wordOf (fullView c t.2.2))

/-- Finds the complete cycles, and empties the two old tables. -/
def forget (world : World) : Routine net s Unit :=
  let places (_ : Unit) (c : Control net s) := Sim.places (fullTable.get c).1
  .observe .equality (fun _ => linkTest) places places ((erase world).call Prod.snd)

/-! ## What it does

The real table and the full table do not change, so we fix their contents. -/

variable (real full : Table net.roundShape s V)

/-- The memory with these notes and these two old tables. -/
abbrev withOld (notes : Notes net s) (old : Table net.roundShape s V × Table net.cipherShape s V) : Memory net s V :=
  { real, rounds := old.1, ciphers := old.2, full, notes }

/-- The old tables hold `X` and `Y`. -/
def OldHold (notes : Notes net s) (X : Set (net.Round V)) (Y : Set (net.Cipher V))
    (state : Control net s × (Reg net s → V)) : Prop :=
  ∃ old : Table _ s V × Table _ s V, (old.1.Holds X ∧ old.2.Holds Y) ∧ state = (withOld real full notes old).state

variable [Module F2 V] {K : Submodule F2 V} {A : Database net V}

open Classical in
theorem shared_eq {τ : Shape} (x : Reg net s → V) (a b : View net s τ (Fin s)) :
    shared a b (fun i k p => outcome .absent K .equality x (wordOf (a i) p + wordOf (b k) p)) =
      fun i => decide (∃ e ∈ contents (values x b), values x a i = some e) := by
  refine funext fun i => decide_eq_decide.2 ?_
  have occupied : (a i).isSome = (values x a i).isSome := by simp [values]
  simp only [outcome_equality, values_eq_iff, occupied]
  cases values x a i <;> simp [contents, eq_comm]

theorem values_full (notes old) :
    values (withOld real full notes old).state.2 (tableView fullTable full.1) = full.cell :=
  values_tableView _ fullTable _

section Listed
variable {full} {place : Places net s} {cycle : Fin s → Option (Cycle F)}

variable (full place cycle A) in
/-- The marks of the database `A`. -/
def marksOf : Notes net s where
  roundMarks := flagged (flagsOf A full.cell cycle).1 (tableView fullTable full.1)
  cipherMarks := flagged (flagsOf A full.cell cycle).2 (ciphersOf place (tableView fullTable full.1))

theorem mark_runs (old) : mark.Runs .absent K (place, flagsOf A full.cell cycle) (withOld real full {} old).state
    (withOld real full (marksOf full A place cycle) old).state :=
  .control rfl rfl rfl

theorem store_rounds_takes (sub : A.rounds ⊆ contents full.cell) (Y : Set (net.Cipher V)) :
    (roundTable.store (slotsOf fun c => (notesOf c).roundMarks)).Takes .absent K place
      (OldHold real full (marksOf full A place cycle) ∅ Y)
      (OldHold real full (marksOf full A place cycle) A.rounds Y) := by
  let marks := marksOf full A place cycle
  have holding (X state) : (∃ ciphers : Table _ s V, ciphers.Holds Y ∧
      roundTable.Holding (withOld real full marks (real, ciphers)).state X state) ↔
        OldHold real full marks X Y state := by
    simp only [TableAt.Holding, Memory.put_rounds]
    exact ⟨fun ⟨ciphers, hY, rounds, hX, eq⟩ => ⟨(rounds, ciphers), ⟨hX, hY⟩, eq⟩,
      fun ⟨old, ⟨hX, hY⟩, eq⟩ => ⟨old.2, hY, old.1, hX, eq⟩⟩
  have marked (old) : values (withOld real full marks old).state.2 marks.roundMarks =
      fun k => if (flagsOf A full.cell cycle).1 k then full.cell k else none :=
    (values_flagged ..).trans (by rw [values_full])
  refine (Takes.forAll fun ciphers _ => store_flagged (fun rounds => ?_) (marked _) (by simp [flagsOf]) sub).congr
    (holding _) (holding _)
  rw [Memory.put_rounds]
  exact (marked (rounds, ciphers)).trans (marked _).symm

variable (lists : ListsCycles full.cell place cycle)
include lists

theorem values_ciphersOf (notes old) :
    values (withOld real full notes old).state.2 (ciphersOf place (tableView fullTable full.1)) =
      fun j => (cycle j).map (·.cipher) := by
  funext j
  rw [← ciphersOf_eq lists, ← values_full real full notes old]
  exact map_ciphersOf _ _ _ _

theorem store_ciphers_takes (sub : A.ciphers ⊆ contents fun j => (cycle j).map (·.cipher)) (X : Set (net.Round V)) :
    (cipherTable.store (slotsOf fun c => (notesOf c).cipherMarks)).Takes .absent K place
      (OldHold real full (marksOf full A place cycle) X ∅)
      (OldHold real full (marksOf full A place cycle) X A.ciphers) := by
  let marks := marksOf full A place cycle
  have holding (Y state) : (∃ rounds : Table _ s V, rounds.Holds X ∧
      cipherTable.Holding (withOld real full marks (rounds, (fun _ => none, fun _ => 0), 0)).state Y state) ↔
        OldHold real full marks X Y state := by
    simp only [TableAt.Holding, Memory.put_ciphers]
    exact ⟨fun ⟨rounds, hX, ciphers, hY, eq⟩ => ⟨(rounds, ciphers), ⟨hX, hY⟩, eq⟩,
      fun ⟨old, ⟨hX, hY⟩, eq⟩ => ⟨old.1, hX, old.2, hY, eq⟩⟩
  have marked (old) : values (withOld real full marks old).state.2 marks.cipherMarks =
      fun j => if (flagsOf A full.cell cycle).2 j then (cycle j).map (·.cipher) else none :=
    (values_flagged ..).trans (by rw [values_ciphersOf real lists])
  refine (Takes.forAll fun rounds _ => store_flagged (fun ciphers => ?_) (marked _) (by simp [flagsOf]) sub).congr
    (holding _) (holding _)
  rw [Memory.put_ciphers]
  exact (marked (rounds, ciphers)).trans (marked _).symm

/-- While the old tables hold `A`, comparison finds its marks. -/
theorem compare_takes : compare.Takes .absent K place (OldHold real full {} A.rounds A.ciphers)
    (OldHold real full (marksOf full A place cycle) A.rounds A.ciphers) := by
  refine Takes.forAll fun old ⟨rounds, ciphers⟩ => Runs.takes ?_
  let x := (withOld real full {} old).state.2
  suffices flags : _ = flagsOf A full.cell cycle from .observe _ flags (mark_runs real old) flags
  refine Prod.ext ?_ ?_
  · refine (shared_eq (K := K) x (tableView fullTable full.1) (tableView roundTable old.1.1)).trans
      (funext fun k => decide_eq_decide.2 ?_)
    rw [values_full, values_tableView, ← Table.contents_cell rounds]
    rfl
  · refine (shared_eq (K := K) x (ciphersOf place (tableView fullTable full.1)) (tableView cipherTable old.2.1)).trans
      (funext fun k => decide_eq_decide.2 ?_)
    rw [values_ciphersOf real lists, values_tableView, ← Table.contents_cell ciphers]
    rfl

/-- Once they are empty, the uniformity tests find the same marks. -/
theorem recover_takes {world : World} (recovers : world.Recovers F K A s) (empty : real.Holds ∅)
    (closure : full.Holds (strong F A)) : (recover world).Takes .absent K place (OldHold real full {} ∅ ∅)
      (OldHold real full (marksOf full A place cycle) ∅ ∅) := by
  refine Takes.forAll fun old ⟨rounds, ciphers⟩ => Runs.takes ?_
  -- All other words are zero, so a test sees only the full table.
  have passes (u : CellTest net s) : outcome .absent K .uniformity (withOld real full {} old).state.2 (onFull u) ↔
      ∃ f, K ≤ ker f ∧ Shows full.cell f u := by
    rw [outcome_uniformity, uniform_iff]
    refine exists_congr fun f => and_congr_right' ⟨fun h k p => ?_, fun shows => ?_⟩
    · exact Table.word_eq closure (k, p) ▸ h (fullTable.cell (k, p))
    rintro (k | k | k | k | k)
    · exact Table.word_mem (U := ker f) empty (fun _ he => he.elim) k
    · exact Table.word_mem (U := ker f) rounds (fun _ he => he.elim) k
    · exact Table.word_mem (U := ker f) ciphers (fun _ he => he.elim) k
    · exact (congrArg f (Table.word_eq closure k)).trans (shows _ _)
    · exact f.map_zero
  refine .observe _ rfl ?_ rfl
  suffices flags : _ = flagsOf A full.cell cycle from .observe _ flags (.call (mark_runs real old)) flags
  refine Eq.trans (congrArg (world.flags · _ _ _) (funext fun k => ?_))
    (recovers _ _ _ _ _ lists (Table.contents_cell closure) (fun _ _ => passes _) fun _ _ => passes _)
  exact Option.isSome_map.symm

theorem erase_takes {world : World} (h : Fits F K A s) (recovers : world.Recovers F K A s) (empty : real.Holds ∅)
    (closure : full.Holds (strong F A)) :
    (erase world).Takes .absent K place (OldHold real full {} A.rounds A.ciphers) (OldHold real full {} ∅ ∅) := by
  have rounds : A.rounds ⊆ contents full.cell := h.growsTo.base.trans (Table.contents_cell closure).ge
  have ciphers : A.ciphers ⊆ contents fun j => (cycle j).map (·.cipher) := by
    intro e mem
    obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher (h.admissible.ciphers_mem mem)
    obtain ⟨j, listed⟩ : Z ∈ contents cycle := lists.all.ge (Table.contents_cell closure ▸ complete_of_cipher mem)
    exact ⟨j, congrArg _ listed⟩
  exact (compare_takes real lists).seq <| (store_rounds_takes real rounds _).inv.seq <|
    (store_ciphers_takes real lists ciphers _).inv.seq (recover_takes real lists recovers empty closure).inv

end Listed

/-- **The old tables are emptied**, whatever the order of their entries. -/
theorem forget_takes {world : World} (h : Fits F K A s) (recovers : world.Recovers F K A s) :
    (forget world : Routine net s Unit).Takes .absent K () (Stores ∅ A.rounds A.ciphers (strong F A))
      (Stores ∅ ∅ ∅ (strong F A)) := by
  classical
  have stores (X Y state) : (∃ T : Table _ s V × Table _ s V, (T.1.Holds ∅ ∧ T.2.Holds (strong F A)) ∧
      OldHold T.1 T.2 {} X Y state) ↔ Stores ∅ X Y (strong F A) state :=
    ⟨fun ⟨_, ⟨empty, closure⟩, _, ⟨hX, hY⟩, eq⟩ => ⟨_, _, _, _, empty, hX, hY, closure, eq⟩,
      fun ⟨_, _, _, _, empty, hX, hY, closure, eq⟩ => ⟨(_, _), ⟨empty, closure⟩, (_, _), ⟨hX, hY⟩, eq⟩⟩
  refine (Takes.forAll fun ⟨real, full⟩ ⟨empty, closure⟩ => ?_).congr (stores _ _) (stores _ _)
  let linked (t : Fin s × Fin s × Fin s) : Bool :=
    Sim.link (wordOf (full.cell t.1)) (wordOf (full.cell t.2.1)) (wordOf (full.cell t.2.2)) = 0
  have entries : contents full.cell = strong F A := Table.contents_cell closure
  obtain ⟨cycle, lists⟩ := Sim.exists_listsCycles (F := F) (cell := full.cell) (linked := linked)
    (entries.le.trans h.growsTo.mem) (Table.cell_once closure) (fun _ _ _ => decide_eq_true_iff)
    (entries ▸ cycles_finite h.growsTo.finite) (entries ▸ h.few_cycles)
  rw [Table.tag_cell] at lists
  have observed (X Y state) (holds : OldHold real full {} X Y state) :
      Sim.places (fullTable.get state.1).1 (fun t => outcome .absent K .equality state.2 (linkTest state.1 t)) =
        Sim.places full.1.1 linked := by
    obtain ⟨old, -, rfl⟩ := holds
    refine congrArg (Sim.places full.1.1) (funext fun t => Bool.eq_iff_iff.2 ?_)
    rw [outcome_equality, linkTest, combine_link, decide_eq_true_iff, ← values_full real full {} old]
    rfl
  exact .observe _ (observed _ _) (.call (erase_takes real lists h recovers empty closure)) (observed _ _)

end QuantumIdealCipher.Convert
