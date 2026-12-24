import QuantumIdealCipher.Programs.Slots
import QuantumIdealCipher.Programs.Shuffle

/-! # Storing a set of entries

`store` copies the entries of some slots into an empty table, each once, and every order is reached. So it forgets how
the slots were arranged. Run backwards, it empties a table that holds these entries, whatever their order.

It makes one step of the shuffle for each slot that is the first to show its entry. -/

noncomputable section
namespace QuantumIdealCipher
open Program Complexity Function
variable {σ τ : Shape} {s : ℕ} {C W V E ι : Type}

/-- The place of a table among the registers of a program. -/
structure TableAt (τ : Shape) (s : ℕ) (C W : Type) where
  get : C → Labels τ s
  set : C → Labels τ s → C
  cell : Cells τ s → W
  cell? : W → Option (Cells τ s)
  get_set : ∀ c l, get (set c l) = l := by intros; rfl
  set_set : ∀ c l l', set (set c l) l' = set c l' := by intros; rfl
  cell?_cell : ∀ k, cell? (cell k) = some k := by intros; rfl

attribute [simp] TableAt.get_set TableAt.set_set TableAt.cell?_cell

namespace TableAt
variable (T : TableAt τ s C W)

/-- A state, with the contents of the table replaced. -/
def put (state : C × (W → V)) (table : Table τ s V) : C × (W → V) :=
  (T.set state.1 table.1, fun w => (T.cell? w).elim (state.2 w) table.2)

@[simp] theorem get_put (state : C × (W → V)) (table : Table τ s V) : T.get (T.put state table).1 = table.1 :=
  T.get_set _ _

@[simp] theorem put_cell (state : C × (W → V)) (table : Table τ s V) (k : Cells τ s) :
    (T.put state table).2 (T.cell k) = table.2 k := by simp [put]

variable [DecidableEq W] (S : Slots τ C W ι)

/-- Given `tp = (top, p)`, moves the entry of cell `p` to the empty cell `top`, copies slot `i` to cell `p`, and erases
the die that chose `p`. The first instruction does this to the words, and the second to the tags and the dice. -/
def place (i : ι) : Program σ C W (Option (Fin s × Fin s)) :=
  .assign
    (fun e c w => (T.cell? w).elim (.reg w) fun k => e.elim 0 fun tp =>
      if k.1 = tp.2 then S.word c i k.2 else .reg (T.cell (if k.1 = tp.1 then tp.2 else k.1, k.2)))
    (fun e _ w => (T.cell? w).elim (.reg w) fun k => e.elim 0 fun tp =>
      if k.1 = tp.1 then 0 else .reg (T.cell (if k.1 = tp.2 then tp.1 else k.1, k.2))) ;;
  .control
    (fun e c => e.elim c fun tp =>
      T.set c (update (update (T.get c).1 tp.1 ((T.get c).1 tp.2)) tp.2 (S.tag c i), update (T.get c).2 tp.1 0))
    (fun e c => e.elim c fun tp =>
      T.set c (update (update (T.get c).1 tp.2 ((T.get c).1 tp.1)) tp.1 none,
        update (T.get c).2 tp.1 (Fin.ofNat _ tp.2)))

/-- Adds the entry of slot `i` to the table. Its place is read from a die beforehand, and found by a search
afterwards. -/
def add (i : ι) : Program σ C W E :=
  .observe .equality (fun _ c (k : Cells τ s) => .reg (T.cell k) + S.word c i k.2)
    (fun _ c _ => (allOf (Fin s × Fin s)).find? fun tp =>
      (∀ k, (T.get c).1 k = none ↔ tp.1.val ≤ k.val) ∧ tp.2.val = ((T.get c).2 tp.1).val)
    (fun _ c equal => (allOf (Fin s × Fin s)).find? fun tp =>
      (∀ k, (T.get c).1 k = none ↔ tp.1.val + 1 ≤ k.val) ∧ (T.get c).1 tp.2 = S.tag c i ∧ ∀ p, equal (tp.2, p))
    ((T.place S i).call Prod.snd)

/-- Adds the entry of each slot that is the first to show it. -/
def store [Fintype ι] [DecidableEq ι] [Coded ι] : Program σ C W E :=
  let isFirst (_ : E) (c : C) (equal : ι × ι × τ.Part → Bool) (i : ι) : Bool :=
    (S.tag c i).isSome ∧ (allOf ι).find? (fun j => S.tag c j = S.tag c i ∧ ∀ p, equal (j, i, p)) = some i
  .observe .equality (fun _ c k => S.word c k.1 k.2.2 + S.word c k.2.1 k.2.2) isFirst isFirst <|
    each (allOf ι) fun i => .when (fun e _ => e.2 i) (T.add S i)

theorem price_store [Fintype ι] [DecidableEq ι] [Coded ι] {M : Type} [AddCommMonoid M] (a b : M)
    (c : TestKind → ℕ → M) : (T.store S : Program σ C W E).price a b c =
      c .equality (Fintype.card ι * (Fintype.card ι * Fintype.card τ.Part)) +
        Fintype.card ι • c .equality (s * Fintype.card τ.Part) := by
  simp [store, add, place, price, price_each]

variable [Fintype W] [AddCommGroup V] [Module F2 V] {O : Oracle σ V} {K : Submodule F2 V} {env : E}
  (state : C × (W → V))

/-- The states that agree with `state` outside the table, and in which the table holds `A`. -/
def Holding (A : Set (Entry τ V)) (u : C × (W → V)) : Prop :=
  ∃ table : Table τ s V, table.Holds A ∧ u = T.put state table

variable {T S state}

/-! ## Adding one entry -/

section Add
variable {i : ι} {e : Entry τ V} {A : Set (Entry τ V)} {cell cell' : Fin s → Option (Entry τ V)}
  {dice : (i : Fin s) → Fin (i + 1)} {top p : Fin s}

theorem place_runs (slot : ∀ table, S.entry (T.put state table) i = some e) (hole : cell top = none)
    (hp : p.val = dice top) (moved : ∀ k, cell' k = if k = p then some e else cell (if k = top then p else k)) :
    (T.place S i).Runs O K (some (top, p)) (T.put state (.of cell dice))
      (T.put state (.of cell' (update dice top 0))) := by
  have tag (table) := (S.entry_eq_some.1 (slot table)).1
  have word (table) := (S.entry_eq_some.1 (slot table)).2
  refine .seq (m := T.put state ((Table.of cell dice).1, (Table.of cell' dice).2))
    (.assign rfl (fun w => ?words) fun w => ?wordsBack) (.control ?labels ?labelsBack rfl)
  case words | wordsBack =>
    cases inTable : T.cell? w with
    | none => simp [put, inTable]
    | some k =>
      simp only [Option.elim_some, apply_ite (combine _), word, map_zero, combine_reg, put_cell]
      simp only [put, inTable, Table.of, moved, Option.elim_some]
      grind
  case labels =>
    simp only [Option.elim_some, tag, get_put]
    refine (T.set_set _ _ _).trans (congrArg _ (Prod.ext (funext fun k => ?_) rfl))
    simp only [Table.of, moved, update_apply]
    grind
  case labelsBack =>
    have die : Fin.ofNat (top + 1) p = dice top :=
      Fin.ext (by rw [Fin.val_ofNat, hp, Nat.mod_eq_of_lt (dice top).isLt])
    simp only [Option.elim_some, get_put]
    refine (T.set_set _ _ _).trans (congrArg _ (Prod.ext (funext fun k => ?_) ?_))
    · simp only [Table.of, moved, update_apply]
      grind
    · simp only [Table.of, die, update_idem, update_eq_self]

/-- `add` makes one step of the shuffle. -/
theorem add_runs (slot : ∀ table, S.entry (T.put state table) i = some e) (h : Table.Arranged cell dice top A)
    (new : e ∉ A) (hp : p.val = dice top) :
    (T.add S i).Runs O K env (T.put state (.of cell dice))
      (T.put state (.of (update (update cell top (cell p)) p (some e)) (update dice top 0))) := by
  have h' := h.insert (p := p) new (by omega)
  generalize shuffled : update (update cell top (cell p)) p (some e) = cell' at h' ⊢
  have moved (k : Fin s) : cell' k = if k = p then some e else cell (if k = top then p else k) := by
    simp only [← shuffled, update_apply]
    grind
  refine .observe (some (top, p)) (find?_allOf_eq fun ⟨a, b⟩ => ?before)
    (place_runs slot ((h.empty top).2 le_rfl) hp moved) (find?_allOf_eq fun ⟨a, b⟩ => ?after)
  case before =>
    -- `top` is the first empty cell, and its die shows `p`.
    simp only [get_put, Table.of, Option.map_eq_none_iff, h.empty, decide_eq_true_eq, Prod.mk.injEq]
    refine ⟨fun ⟨empty, die⟩ => ?_, fun ⟨ha, hb⟩ => ha ▸ hb ▸ ⟨fun _ => .rfl, ha ▸ hb ▸ hp⟩⟩
    obtain rfl : a = top := Fin.le_antisymm ((empty top).1 le_rfl) ((empty a).2 le_rfl)
    exact ⟨rfl, Fin.ext (by omega)⟩
  case after =>
    -- `top` is the last occupied cell, and `p` is the one cell that holds the entry.
    have only : cell' b = some e ↔ b = p :=
      ⟨fun hb => h'.once b p e hb (by simp [moved]), fun hb => by simp [moved, hb]⟩
    have found : ((cell' b).map Entry.tag = some e.tag ∧ ∀ q, (cell' b).elim 0 (·.word q) = e.word q) ↔ b = p := by
      rw [← only]
      cases cell' b <;> simp [Entry.ext_iff, funext_iff]
    obtain ⟨tag, word⟩ := S.entry_eq_some.1 (slot (.of cell' (update dice top 0)))
    simp only [get_put, tag, outcome_equality, map_add, combine_reg, put_cell, word, xor_eq_zero, decide_eq_true_eq]
    simp only [Table.of, Option.map_eq_none_iff, h'.empty, found, Prod.mk.injEq]
    refine and_congr_left' ⟨fun empty => ?_, fun same _ => by rw [same]⟩
    have := empty a
    have := empty top
    omega

theorem add_takes (slot : ∀ table, S.entry (T.put state table) i = some e) (new : e ∉ A)
    (room : (insert e A).encard ≤ s) :
    (T.add S i).Takes O K env (T.Holding state A) (T.Holding state (insert e A)) := by
  constructor
  · rintro _ ⟨table, holds, rfl⟩
    obtain ⟨cell, dice, t, h, rfl⟩ := holds.arranged
    rw [Set.encard_insert_of_notMem new, h.encard_eq] at room
    obtain ⟨top, rfl⟩ : ∃ top : Fin s, t = top := ⟨⟨t, by exact_mod_cast room⟩, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : Fin s, p.val = dice top := ⟨⟨dice top, by omega⟩, rfl⟩
    exact ⟨_, ⟨_, (h.insert (p := p) new (by omega)).holds, rfl⟩, add_runs slot h new hp⟩
  · rintro _ ⟨table, holds, rfl⟩
    obtain ⟨cell', dice', t, h', rfl⟩ := holds.arranged
    obtain ⟨cell, dice, top, p, h, hp, rfl, rfl⟩ := h'.of_insert new
    exact ⟨_, ⟨_, h.holds, rfl⟩, add_runs slot h new hp⟩

end Add

/-! ## Adding them all -/

section First
variable [Fintype ι] [Coded ι] {X : Type} {slot : ι → Option X} {x : X} {i : ι} {done : List ι}

/-- The first slot that shows `x`. -/
def firstWith (slot : ι → Option X) (x : X) : Option ι :=
  (allOf ι).find? fun j => @decide (slot j = some x) (Classical.propDecidable _)

/-- What the table holds once the slots in `done` have had their turn. -/
def storedAfter (slot : ι → Option X) (done : List ι) : Set X := {x | ∃ i ∈ done, firstWith slot x = some i}

theorem shows_of_firstWith (h : firstWith slot x = some i) : slot i = some x := by simpa using List.find?_some h

theorem storedAfter_subset : storedAfter slot done ⊆ {x | ∃ i, slot i = some x} :=
  fun _ ⟨i, _, first⟩ => ⟨i, shows_of_firstWith first⟩

theorem storedAfter_all : storedAfter slot (allOf ι) = {x | ∃ i, slot i = some x} := by
  refine Set.Subset.antisymm storedAfter_subset fun x ⟨i, shows⟩ => ?_
  cases found : firstWith slot x with
  | none => simpa [shows] using List.find?_eq_none.1 found i (mem_allOf i)
  | some j => exact ⟨j, mem_allOf j, found⟩

theorem mem_storedAfter_append :
    x ∈ storedAfter slot (done ++ [i]) ↔ firstWith slot x = some i ∨ x ∈ storedAfter slot done := by
  simp only [storedAfter, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, or_and_right, exists_or,
    exists_eq_left]
  exact or_comm

theorem storedAfter_append (first : firstWith slot x = some i) :
    storedAfter slot (done ++ [i]) = insert x (storedAfter slot done) := by
  refine Set.ext fun y => mem_storedAfter_append.trans (or_congr_left ⟨fun h => ?_, fun h => h ▸ first⟩)
  exact Option.some.inj ((shows_of_firstWith h).symm.trans (shows_of_firstWith first))

variable [DecidableEq ι]

/-- Equality tests tell whether a slot is the first to show its entry. -/
theorem isFirst_iff (u : C × (W → V)) (i : ι) :
    ((S.tag u.1 i).isSome ∧ (allOf ι).find? (fun j => S.tag u.1 j = S.tag u.1 i ∧
        ∀ p, outcome O K .equality u.2 (S.word u.1 j p + S.word u.1 i p)) = some i) ↔
      ∃ e, firstWith (S.entry u) e = some i := by
  rw [exists_congr fun e => (and_iff_right_of_imp (shows_of_firstWith (x := e))).symm]
  cases shows : S.entry u i with
  | none => simp [Option.map_eq_none_iff.1 shows]
  | some e =>
    obtain ⟨tag, word⟩ := S.entry_eq_some.1 shows
    have same (j) : (S.tag u.1 j = S.tag u.1 i ∧ ∀ p, outcome O K .equality u.2 (S.word u.1 j p + S.word u.1 i p)) ↔
        S.entry u j = some e := by
      simp only [tag, outcome_equality, map_add, word, xor_eq_zero, S.entry_eq_some]
    rw [funext fun j => (@decide_eq_decide _ _ _ (Classical.propDecidable _)).2 (same j)]
    simp [firstWith, tag]

/-- If the slots lie outside the table and their entries fit, `store` fills the empty table with these entries. -/
theorem store_takes (outside : ∀ table, S.entry (T.put state table) = S.entry state)
    (room : (S.entries state).encard ≤ s) :
    (T.store S).Takes O K env (T.Holding state ∅) (T.Holding state (S.entries state)) := by
  classical
  have same {A u} (h : T.Holding state A u) : S.entry u = S.entry state := h.elim fun table h => h.2 ▸ outside table
  refine .observe (fun i => ∃ e, firstWith (S.entry state) e = some i)
    (fun u hu => by simp only [isFirst_iff, same hu]) ?_ fun u hu => by simp only [isFirst_iff, same hu]
  have start : ∅ = storedAfter (S.entry state) [] := by simp [storedAfter]
  rw [start, Slots.entries, ← storedAfter_all]
  refine Takes.each (fun done => T.Holding state (storedAfter (S.entry state) done)) fun done i rest split => ?_
  by_cases isFirst : ∃ e, firstWith (S.entry state) e = some i
  · refine .when_true (fun _ _ => decide_eq_true isFirst) ?_ fun _ _ => decide_eq_true isFirst
    obtain ⟨e, first⟩ := isFirst
    have fresh : i ∉ done := fun mem => (List.nodup_append.1 (split ▸ nodup_allOf)).2.2 i mem i List.mem_cons_self rfl
    have fits : (storedAfter (S.entry state) (done ++ [i])).encard ≤ s :=
      (Set.encard_le_encard storedAfter_subset).trans room
    rw [storedAfter_append first] at fits ⊢
    exact add_takes (fun table => by rw [outside, shows_of_firstWith first])
      (fun ⟨j, earlier, hj⟩ => fresh (Option.some.inj (hj.symm.trans first) ▸ earlier)) fits
  · rw [show storedAfter (S.entry state) (done ++ [i]) = storedAfter (S.entry state) done from
      Set.ext fun e => mem_storedAfter_append.trans (or_iff_right (not_exists.1 isFirst e))]
    exact .when_false fun _ _ => mt of_decide_eq_true isFirst

end First
end TableAt
end QuantumIdealCipher
