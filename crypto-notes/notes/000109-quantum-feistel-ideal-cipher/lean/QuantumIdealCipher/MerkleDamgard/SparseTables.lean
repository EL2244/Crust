import QuantumIdealCipher.Gates.Formats
import Shared.Complexity.PolyTime

/-! # Partial functions with few entries

The simulator of the iteration is not a test circuit, so it can simply keep its entries sorted. -/

noncomputable section
namespace QuantumIdealCipher.MerkleDamgard
open Complexity
variable {K A : Type} [DecidableEq K] [DecidableEq A] {E : Finset (K × A)} {key : Option K} {cell : Option A} {size : ℕ}

/-- No key has two values. -/
abbrev IsTable (E : Finset (K × A)) : Prop := ∀ e ∈ E, ∀ e' ∈ E, e.1 = e'.1 → e.2 = e'.2

/-- Replaces the cell at a key, if a key is given. -/
def setAt (E : Finset (K × A)) (key : Option K) (cell : Option A) : Finset (K × A) :=
  let others := E.filter fun e => some e.1 ≠ key
  (key.bind fun k => cell.map fun a => (k, a)).elim others fun e => insert e others

theorem mem_setAt {e : K × A} : e ∈ setAt E key cell ↔ if some e.1 = key then cell = some e.2 else e ∈ E := by
  cases key <;> cases cell <;> simp [setAt] <;> grind

@[simp] theorem setAt_none : setAt E none cell = E := Finset.ext fun _ => by simp [mem_setAt]

@[simp] theorem setAt_setAt {old : Option A} : setAt (setAt E key old) key cell = setAt E key cell :=
  Finset.ext fun _ => by simp +contextual only [mem_setAt, ite_false]

theorem setAt_injective (E : Finset (K × A)) (k : K) : (setAt E (some k)).Injective :=
  fun _ _ same => Option.ext fun a => by simpa [mem_setAt] using Finset.ext_iff.1 same (k, a)

theorem isTable_setAt (h : IsTable E) : IsTable (setAt E key cell) := fun e he e' he' same => by
  rw [mem_setAt] at he he'
  rw [same] at he
  split_ifs at he he'
  exacts [Option.some.inj (he.symm.trans he'), h e he e' he' same]

theorem card_setAt : (setAt E key cell).card ≤ E.card + 1 := by
  unfold setAt
  cases key.bind fun k => cell.map fun a => (k, a)
  · exact (Finset.card_filter_le _ _).trans (Nat.le_succ _)
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_filter_le _ _))

theorem card_setAt_none : (setAt E key none).card ≤ E.card := by
  cases key <;> exact Finset.card_filter_le _ _

/-- The tables with at most `size` entries. -/
abbrev Sparse (K A : Type) (size : ℕ) : Type := {E : Finset (K × A) // E.card ≤ size ∧ IsTable E}

/-- A set of entries as such a table, if it is one. -/
def clip (size : ℕ) (E : Finset (K × A)) : Sparse K A size :=
  ⟨if E.card ≤ size ∧ IsTable E then E else ∅, by split_ifs with h; exacts [h, by simp [IsTable]]⟩

theorem val_clip (small : E.card ≤ size) (h : IsTable E) : (clip size E).1 = E := ite_eq_left ⟨small, h⟩

theorem clip_val (E : Sparse K A size) : clip size E.1 = E := Subtype.ext (val_clip E.2.1 E.2.2)

variable [Coded K] [Coded A]

/-- The cell at a key. -/
def lookup (E : Finset (K × A)) (k : K) : Option A := ((sorted E).find? fun e => e.1 = k).map Prod.snd

omit [DecidableEq A] in
theorem lookup_eq_some (h : IsTable E) {k : K} {a : A} : lookup E k = some a ↔ (k, a) ∈ E := by
  unfold lookup
  cases found : (sorted E).find? fun e => e.1 = k with
  | none =>
    exact ⟨nofun, fun mem => absurd (decide_eq_true rfl) (List.find?_eq_none.1 found (k, a) (mem_sorted.2 mem))⟩
  | some e =>
    have mem := mem_sorted.1 (List.mem_of_find?_eq_some found)
    obtain rfl : e.1 = k := by simpa using List.find?_some found
    exact ⟨fun eq => Option.some.inj eq ▸ mem, fun mem' => congrArg some (h e mem _ mem' rfl)⟩

theorem lookup_setAt (h : IsTable E) (k k' : K) :
    lookup (setAt E (some k) cell) k' = if k' = k then cell else lookup E k' :=
  Option.ext fun a => by
    by_cases same : k' = k <;> simp [lookup_eq_some (isTable_setAt h), lookup_eq_some h, mem_setAt, same]

theorem setAt_lookup (h : IsTable E) (k : K) : setAt E (some k) (lookup E k) = E := by
  ext ⟨k', a⟩
  by_cases same : k' = k <;> simp [lookup_eq_some h, mem_setAt, same]

/-! ## Polynomial time -/

variable {α : Type} {e : α → Complexity.Tree} {size : α → ℕ}

section
variable {K A : α → Type} [∀ x, Coded (K x)] [∀ x, DecidableEq (K x)] [∀ x, Coded (A x)] {E : ∀ x, Finset (K x × A x)}

@[ptime] theorem ptime_lookup {k : ∀ x, K x} (hE : PTime e E) (hk : PTime e k) :
    PTime e fun x => lookup (E x) (k x) := by
  unfold lookup
  polytime

variable [∀ x, DecidableEq (A x)]

@[ptime] theorem ptime_setAt {key : ∀ x, Option (K x)} {cell : ∀ x, Option (A x)} (hE : PTime e E) (hkey : PTime e key)
    (hcell : PTime e cell) : PTime e fun x => setAt (E x) (key x) (cell x) := by
  unfold setAt
  polytime

@[ptime] theorem ptime_clip (hsize : PTime e size) (hE : PTime e E) : PTime e fun x => clip (size x) (E x) := by
  unfold clip
  polytime

end

theorem stored_sparse {a b : α → ℕ} (ha : PTime e a) (hb : PTime e b) (hsize : PTime e size) :
    Stored e fun x => Sparse (Word (a x)) (Word (b x)) (size x) := by
  have entry : Stored e fun x => Word (a x) × Word (b x) := by ptime
  refine ⟨?_, entry.recognized.finset.subtype (by polytime)⟩
  exact (entry.bounded.list hsize.pbound).of_codes (fun _ E => ⟨sorted E.1, (length_sorted E.1).trans_le E.2.1⟩)
    fun _ _ => rfl

end QuantumIdealCipher.MerkleDamgard
