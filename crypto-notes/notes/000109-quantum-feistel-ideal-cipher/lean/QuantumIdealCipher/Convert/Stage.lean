import QuantumIdealCipher.Convert.Seeds

/-! # One stage of the strong closure procedure

Each stage writes one complete cycle in the log. The first `s` stages take the cycles of the entries in the cipher's
table, and the next `s` stages take a cycle with a window, for as long as there is a new one. The choice depends only on
the earlier part of the log, so it can be erased when the stage is over. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Program Closure Function
variable {net : Network} {s : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K : Submodule F2 V}

/-! ## The program -/

/-- The cells of the table of round entries, and the rounds of the cycles in the log. -/
abbrev Slot (net : Network) (s : ℕ) : Type := Fin s ⊕ Fin (s + s) × Fin net.r

/-- The key of the next cycle, and its seed unless it starts from a cipher entry. -/
abbrev Choice (net : Network) (s : ℕ) : Type := net.Key × Option (Fin net.r × Slot net s × Slot net s)

/-- The entries known before stage `n`. -/
def known (n : ℕ) (c : Control net s) : View net s net.roundShape (Slot net s) :=
  Sum.elim (tableView roundTable (roundTable.get c)) fun k =>
    if k.1.val < n then
      ((notesOf c).logKey k.1).map fun key => (Trace.ofCoords key fun a => Form.reg (logReg k.1 a)).round k.2
    else none

/-- The entry of cell `j`, if there is such a cell. -/
def cellAt {X : Type} (cell : Fin s → Option X) (j : ℕ) : Option X := if h : j < s then cell ⟨j, h⟩ else none

open Classical in
/-- The choice of stage `j`. -/
def choose (j : ℕ) (cipherTag : Fin s → Option net.Key) (isSeed : Seed net (Slot net s) → Prop) :
    Option (Choice net s) :=
  if j < s then (cellAt cipherTag j).map (·, none)
  else if h : ∃ seed, isSeed seed then some (h.choose.1, some h.choose.2)
  else none

/-- Writes the key and the first coordinates of the chosen cycle in the log, and completes it. Rounds are also looked up
in the full table. -/
def logCycle (j : Fin (s + s)) : Routine net s (Choice net s) :=
  .control (fun e => editNotes fun n => { n with logKey := update n.logKey j (some e.1) })
    (fun _ => editNotes fun n => { n with logKey := update n.logKey j none }) ;;
  xorInto (logReg j) (fun e c => origin (known j c) (cellAt (tableView cipherTable (cipherTable.get c)) j) e.2) ;;
  (fill (slotsOf fun c => Sum.elim (known j c) (tableView fullTable (fullTable.get c))) (logReg j)).call
    fun e => (e.1, levelOf e.2)

/-- The tests link any three slots and compare any two. -/
abbrev StageTest (net : Network) (s : ℕ) : Type := Slot net s × Slot net s × (Slot net s ⊕ net.roundShape.Part)

/-- The sum of words that a test compares with zero. -/
def stageTest (view : View net s net.roundShape (Slot net s)) (t : StageTest net s) : Form (Reg net s) :=
  t.2.2.elim (fun c => Sim.link (wordOf (view t.1)) (wordOf (view t.2.1)) (wordOf (view c)))
    fun p => wordOf (view t.1) p + wordOf (view t.2.1) p

/-- The choice, from the outcomes of the tests. -/
def pick (j : ℕ) (c : Control net s) (zero : StageTest net s → Bool) : Option (Choice net s) :=
  choose j (cipherTable.get c).1 <| IsSeed (fun a => (known j c a).map Entry.tag) (fun a b c => zero (a, b, .inl c))
    fun a b => (known j c a).map Entry.tag = (known j c b).map Entry.tag ∧ ∀ p, zero (a, b, .inr p)

/-- Makes the tests, and logs the cycle that they choose. -/
def stage (j : Fin (s + s)) : Routine net s Unit :=
  .observe .equality (fun _ c => stageTest (known j c)) (fun _ => pick j) (fun _ => pick j) <|
    .when (fun e _ => e.2.isSome) ((logCycle j).call fun e => e.2.getD (default, none))

/-! ## What it does -/

/-- The memory with these cycles in the log. -/
@[reducible] def Memory.logged (m : Memory net s V) (log : Fin (s + s) → Option (Cycle F)) : Memory net s V :=
  { m with notes := { logKey := fun j => (log j).map (·.key) }, logWord := fun j => (log j).elim 0 (·.coordsIn .univ) }

/-- The memory while cycle number `j` is being written: its key is there, and its registers hold `a`. -/
@[reducible] def Memory.writing (m : Memory net s V) (log : Fin (s + s) → Option (Cycle F)) (j : Fin (s + s))
    (key : net.Key) (a : net.Coord → V) : Memory net s V :=
  { m with
    notes := { logKey := update (fun j => (log j).map (·.key)) j (some key) }
    logWord := update (m.logged log).logWord j a }

variable {m : Memory net s V} {log : Fin (s + s) → Option (Cycle F)} {j : Fin (s + s)}

theorem values_known (m : Memory net s V) {n : ℕ} (empty : ∀ k : Fin (s + s), n ≤ k → log k = none)
    (written : ∀ k : Fin (s + s), k < n →
      m.notes.logKey k = (log k).map (·.key) ∧ m.logWord k = (log k).elim 0 (·.coordsIn .univ)) :
    values m.state.2 (known n m.state.1) = rounds m.rounds.cell log := by
  funext slot
  rcases slot with k | ⟨k, i⟩
  · exact congrFun (values_tableView m.state.2 roundTable m.rounds.1) k
  rcases Nat.lt_or_ge k n with earlier | later
  swap
  · simp [values, known, rounds, later.not_gt, empty k later]
  obtain ⟨key, words⟩ := written k earlier
  simp only [values, known, rounds, Sum.elim_inr, ite_eq_left earlier, show (notesOf m.state.1).logKey k = _ from key]
  cases logged : log k with
  | none => rfl
  | some Z =>
    rw [logged] at words
    have coords : (fun a => combine m.state.2 (.reg (logReg k a))) = Z.coordsIn .univ :=
      funext fun a => (combine_reg _ _).trans (congrFun words a)
    simp only [Option.map_some, Trace.map_round, Trace.map_ofCoords (map_zero _), coords, Z.ofCoords_coordsIn]

omit [Module F2 V] in
theorem logged_update (Z : Cycle F) : m.logged (update log j (some Z)) = m.writing log j Z.key (Z.coordsIn .univ) := by
  simp only [Memory.writing, Memory.logged, Memory.mk.injEq, Notes.mk.injEq, true_and, and_true]
  constructor <;> funext k <;> by_cases same : k = j <;> simp [same]

/-- The cycle is found in the full table, or else completed with fresh words. -/
theorem logCycle_runs {Z : Cycle F} {seed : Option (Fin net.r × Slot net s × Slot net s)}
    (empty : ∀ k : Fin (s + s), j.val ≤ k → log k = none)
    (start : origin (rounds m.rounds.cell log) (cellAt m.ciphers.cell j) seed = Z.coordsIn (given net (levelOf seed)))
    (sound : contents (rounds m.rounds.cell log) ∪ contents m.full.cell ⊆ F.entries)
    (enough : Z ∈ cycles F (contents m.full.cell) ∨ ∃ A : Database net V,
      Accounts A F K (contents (rounds m.rounds.cell log)) (m.logged log).state.2 ∧ StartsAt A Z (levelOf seed)) :
    (logCycle j).Runs .absent K (Z.key, seed) (m.logged log).state (m.logged (update log j (some Z))).state := by
  let during := m.writing log j Z.key
  have varies : Varies (fun a => (during a).state) (logReg j) :=
    Memory.varies_log { during 0 with logWord := (m.logged log).logWord } j
  have noKey : update (fun j => (log j).map (·.key)) j none = fun j => (log j).map (·.key) :=
    update_eq_self_iff.2 (by simp [empty j le_rfl])
  have noWords : (during 0).state.2 = (m.logged log).state.2 :=
    congrArg (fun logWord => { m with logWord }.state.2) (update_eq_self_iff.2 (by simp [empty j le_rfl]))
  have seen (a) : values (during a).state.2 (known j (during a).state.1) = rounds m.rounds.cell log :=
    values_known (during a) empty fun k earlier => by simp [during, Fin.ne_of_val_ne earlier.ne]
  have ciphers (a) : _ = m.ciphers.cell := values_tableView (during a).state.2 cipherTable m.ciphers.1
  have full (a) : _ = m.full.cell := values_tableView (during a).state.2 fullTable m.full.1
  rw [logged_update]
  refine .seq (m := (during 0).state) (.control rfl ?key noWords)
    (.seq (xorInto_runs varies _ (fun a c => ?origin) fun _ => (zero_add _).symm)
      (fill_runs (Z := Z) (slot := Sum.elim (rounds m.rounds.cell log) m.full.cell) varies (fun a => ?slots)
        ?sound ?bound ?enough))
  case key => simp only [editNotes, notesOf, Memory.state, during, update_idem, noKey]
  case origin =>
    refine (map_origin (combine _) _ _ _ c).trans (Eq.trans ?_ (congrFun start c))
    rw [← seen a, ← ciphers a]
    unfold cellAt
    split_ifs <;> rfl
  case slots =>
    rw [entry_slotsOf, ← seen a, ← full a]
    funext i
    cases i <;> rfl
  case sound =>
    rintro w ⟨i | i, slot⟩
    · exact sound (.inl ⟨i, slot⟩)
    · exact sound (.inr ⟨i, slot⟩)
  case bound =>
    intro i level
    obtain ⟨⟨round, _⟩, -, rfl⟩ := Option.map_eq_some_iff.1 level
    exact round.2
  case enough =>
    rcases enough with complete | ⟨A, accounts, starts⟩
    · exact .inl fun j => (complete j).elim fun i slot => ⟨.inr i, slot⟩
    · refine .inr ⟨A, ⟨accounts.admissible, fun w old => ?_, accounts.known, noWords ▸ accounts.words⟩, starts⟩
      exact (accounts.rounds old).elim fun i slot => ⟨.inl i, slot⟩

/-- What stage `j` chooses. -/
def chosen (m : Memory net s V) (log : Fin (s + s) → Option (Cycle F)) (j : ℕ) : Option (Choice net s) :=
  choose j m.ciphers.1.1 (SeedOf (rounds m.rounds.cell log))

/-- The tests give this choice, whatever the log holds from `j` on. -/
theorem pick_eq (empty : ∀ k : Fin (s + s), j.val ≤ k → log k = none) (log' : Fin (s + s) → Option (Cycle F))
    (same : ∀ k : Fin (s + s), k.val < j → log' k = log k) :
    pick j (m.logged log').state.1 (fun t =>
      outcome .absent K .equality (m.logged log').state.2 (stageTest (known j (m.logged log').state.1) t)) =
      chosen m log j := by
  have seen := values_known (m.logged log') empty fun k earlier => by simp [same k earlier]
  have equal :=
    values_eq_iff (m.logged log').state.2 (known j (m.logged log').state.1) (known j (m.logged log').state.1)
  simp only [pick, outcome_equality, stageTest, Sum.elim_inl, Sum.elim_inr, combine_link]
  rw [funext₂ fun a b => propext (equal a b)]
  simp only [values_tag (m.logged log').state.2, seen]
  rfl

theorem stage_runs_none (empty : ∀ k : Fin (s + s), j.val ≤ k → log k = none) (choice : chosen m log j = none) :
    (stage j).Runs .absent K () (m.logged log).state (m.logged log).state := by
  have picks := (pick_eq (K := K) (m := m) empty log fun _ _ => rfl).trans choice
  exact .observe none picks (.when_false (by simp)) picks

theorem stage_runs_some {Z : Cycle F} {c : Choice net s} (empty : ∀ k : Fin (s + s), j.val ≤ k → log k = none)
    (choice : chosen m log j = some c)
    (body : (logCycle j).Runs .absent K c (m.logged log).state (m.logged (update log j (some Z))).state) :
    (stage j).Runs .absent K () (m.logged log).state (m.logged (update log j (some Z))).state :=
  .observe (some c) ((pick_eq empty log fun _ _ => rfl).trans choice) (.when_true rfl body rfl)
    ((pick_eq empty _ fun _ earlier => update_of_ne (Fin.ne_of_val_ne earlier.ne) _ _).trans choice)

end QuantumIdealCipher.Convert
