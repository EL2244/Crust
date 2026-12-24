import QuantumIdealCipher.Convert.Stage

/-! # Marking a database inside its strong closure

Each round entry of the database is in a cell of the full table, and each of its cipher entries is determined by a
complete cycle there. So two sets of flags describe the database, and a table can be filled from them or emptied. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Program Closure
open Sim (Places ListsCycles)
variable {net : Network} {τ : Shape} {s : ℕ} {V V' : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V']
  [Module F2 V'] {F : Oracle net.roundShape V} {K : Submodule F2 V}

/-- The cipher entry of each complete cycle, from its first two and its last two round entries. -/
def ciphersOf (place : Places net s) (cell : Fin s → Option (net.Round V)) (j : Fin s) : Option (net.Cipher V) :=
  let w (i : ℕ) := (cellAt (place j) i).bind cell
  (outerPoint (w 0) (w 1)).bind fun z =>
    (outerPoint (w (net.r - 2)) (w (net.r - 1))).map fun z' => z.entry fun l => z'.word (.inr l)

theorem map_ciphersOf (f : V →ₗ[F2] V') (place : Places net s) (cell : Fin s → Option (net.Round V)) (j : Fin s) :
    (ciphersOf place cell j).map (Entry.map f) = ciphersOf place (fun k => (cell k).map (Entry.map f)) j := by
  have bind (o : Option (Fin s)) : (o.bind fun k => (cell k).map (Entry.map f)) = (o.bind cell).map (Entry.map f) := by
    cases o <;> rfl
  simp only [ciphersOf, bind, ← map_outerPoint]
  rcases outerPoint ((cellAt (place j) 0).bind cell) _ with _ | z
  · rfl
  rcases outerPoint ((cellAt (place j) (net.r - 2)).bind cell) _ with _ | z'
  · rfl
  · exact congrArg some (z.map_entry f _)

theorem ciphersOf_eq {cell : Fin s → Option (net.Round V)} {place : Places net s} {cycle : Fin s → Option (Cycle F)}
    (h : ListsCycles cell place cycle) (j : Fin s) : ciphersOf place cell j = (cycle j).map (·.cipher) := by
  have bounds := net.bounds
  rcases listed : cycle j with _ | Z
  · have nowhere : place j = fun _ => none :=
      funext fun i => Option.eq_none_iff_forall_ne_some.2 fun k => by simp [h.place_eq, listed]
    simp [ciphersOf, cellAt, nowhere, outerPoint]
  have entry (i) (lt : i < net.r) : (cellAt (place j) i).bind cell = some (Z.round ⟨i, lt⟩) := by
    obtain ⟨k, placed, holds⟩ := h.exists_place listed ⟨i, lt⟩
    rwa [cellAt, dite_eq_left lt, placed]
  simp only [ciphersOf]
  rw [entry 0 (by omega), entry 1 (by omega), outerPoint_round _ rfl (.inl rfl)]
  rw [entry (net.r - 2) (by omega), entry (net.r - 1) (by omega),
    outerPoint_round _ (show net.r - 1 = net.r - 2 + 1 by omega) (.inr (show net.r - 2 + 2 = net.r by omega)),
    decide_eq_true (show net.r - 2 ≠ 0 by omega)]
  exact congrArg some (Z.cipher.point_entry false)

/-- The cells of the full table. -/
def fullView (c : Control net s) : View net s net.roundShape (Fin s) := tableView fullTable (fullTable.get c)

/-- The flagged entries of a view. -/
def flagged (flag : Fin s → Bool) (view : View net s τ (Fin s)) : View net s τ (Fin s) :=
  fun k => if flag k then view k else none

/-- Sets the marks from the places of the cycles, the flags of the cells and the flags of the cycles. -/
def mark : Routine net s (Places net s × (Fin s → Bool) × (Fin s → Bool)) :=
  .control
    (fun (place, cells, cycles) c =>
      let roundMarks := flagged cells (fullView c)
      let cipherMarks := flagged cycles (ciphersOf place (fullView c))
      editNotes (fun _ => { roundMarks, cipherMarks }) c)
    fun _ => editNotes fun _ => {}

theorem values_flagged (x : Reg net s → V) (flag : Fin s → Bool) (view : View net s τ (Fin s)) :
    values x (flagged flag view) = fun k => if flag k then values x view k else none :=
  funext fun _ => apply_ite _ _ _ _

/-- Filling a table from the cells `cell` that are flagged as holding members of `X`. -/
theorem store_flagged {E : Type} {e : E} {T : TableAt τ s (Control net s) (Reg net s)}
    {view : Control net s → View net s τ (Fin s)} {state : Control net s × (Reg net s → V)} {X : Set (Entry τ V)}
    {cell : Fin s → Option (Entry τ V)} {flag : Fin s → Bool}
    (shown : ∀ table, values (T.put state table).2 (view (T.put state table).1) = values state.2 (view state.1))
    (marked : values state.2 (view state.1) = fun k => if flag k then cell k else none)
    (flags : ∀ k, flag k ↔ ∃ e ∈ X, cell k = some e) (sub : X ⊆ contents cell) :
    (T.store (slotsOf view) : Routine net s E).Takes .absent K e (T.Holding state ∅) (T.Holding state X) := by
  have entries : (slotsOf view).entries state = X := by
    ext w
    simp only [Slots.entries, entry_slotsOf, marked, Set.mem_ofPred_eq, Option.ite_none_right_eq_some, flags]
    exact ⟨fun ⟨k, ⟨w', mem, holds'⟩, holds⟩ => Option.some.inj (holds'.symm.trans holds) ▸ mem,
      fun mem => (sub mem).imp fun k holds => ⟨⟨w, mem, holds⟩, holds⟩⟩
  have inSlots : some '' (slotsOf view).entries state ⊆ (slotsOf view).entry state '' Set.univ :=
    fun _ ⟨_, ⟨i, holds⟩, same⟩ => ⟨i, trivial, holds.trans same⟩
  rw [← entries]
  refine TableAt.store_takes (fun table => by rw [entry_slotsOf, entry_slotsOf, shown]) ?_
  rw [← (Option.some_injective _).encard_image]
  exact (Set.encard_le_encard inSlots).trans ((Set.encard_image_le _ _).trans (by simp [Set.encard_univ]))

end QuantumIdealCipher.Convert
