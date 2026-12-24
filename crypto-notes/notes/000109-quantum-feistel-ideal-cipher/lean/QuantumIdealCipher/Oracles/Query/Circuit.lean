import QuantumIdealCipher.Oracles.Query.Insertion
import QuantumIdealCipher.TestCircuits.OracleCircuits
import QuantumIdealCipher.TestCircuits.Basic

/-! # The compressed oracle as a test circuit

This is Procedure 9.9, turned round: the paper puts a missing entry in, and we take a present one out. Equality tests
look for an entry at the query point. If there is one, it is taken out of the table, which leaves its answer in the
first empty cell and a bit `found` set. A uniformity test on that answer flips the bit: so a spare word becomes a new
answer, and an answer that nobody knows becomes a spare word. The answer is added to the response if the bit is set, and
everything else is then done backwards. -/

noncomputable section
namespace QuantumIdealCipher
open Finset

/-- The result of the search while a query is being answered, and `none` between queries. -/
abbrev Cursor (s : ℕ) : Type := Option (Spot s × Bool)

/-- The control register of a compressed oracle. -/
abbrev Hidden (σ : Shape) (s : ℕ) : Type := Labels σ s × Cursor s

instance Hidden.decidableEq (σ : Shape) (s : ℕ) : DecidableEq (Hidden σ s) := inferInstance
instance Hidden.fintype (σ : Shape) (s : ℕ) : Fintype (Hidden σ s) := inferInstance

namespace Query
variable {σ : Shape} {s : ℕ} {V : Type}

/-- The registers, with the point `z` and the response `y` in the port. -/
def state (z : Point σ V) (y : σ.Block V) (T : Table σ s V) (cursor : Cursor s) :
    (σ.Request × Hidden σ s) × (σ.Port ⊕ Cells σ s → V) :=
  (((z.back, z.tag), T.1, cursor), Sum.elim (Sum.elim z.word y) T.2)

theorem state_surjective (u : (σ.Request × Hidden σ s) × (σ.Port ⊕ Cells σ s → V)) :
    ∃ z y T cursor, u = state z y T cursor := by
  obtain ⟨⟨⟨back, tag⟩, labels, cursor⟩, x⟩ := u
  refine ⟨⟨back, tag, x ∘ .inl ∘ .inl⟩, x ∘ .inl ∘ .inr, (labels, x ∘ .inr), cursor, Prod.ext rfl ?_⟩
  ext ((_ | _) | _) <;> rfl

/-! ## The two tests -/

/-- The test that compares one word of a cell with the query. -/
def compare (back : Bool) (c : Fin s × σ.Arg) : Form (σ.Port ⊕ Cells σ s) :=
  .reg (.inr (c.1, σ.asked back c.2)) + .reg (.inl (.inl c.2))

/-- Flips the bit `found`. -/
def flipFound : Equiv.Perm (Cursor s) := .optionCongr (.prodCongr (.refl _) Equiv.boolNot)

/-- A permutation of the cursor, as a permutation of the control values. -/
def onCursor (π : Equiv.Perm (Cursor s)) : Equiv.Perm (σ.Request × Hidden σ s) :=
  .prodCongr (.refl _) (.prodCongr (.refl _) π)

variable (σ s) in
/-- Compares the occupied cells with the query, and sets the cursor to what the search finds. -/
def look : Step (σ.Request × Hidden σ s) (σ.Port ⊕ Cells σ s) :=
  .batch .equality (fun c => univ.filter (fun i => c.2.1.1 i ≠ none) ×ˢ univ) (fun c => compare c.1.1)
    (fun c o => onCursor (.swap none (c.2.1.find fun i => c.2.1.1 i = some c.1.2 ∧ ∀ a, o (i, a))))
    fun _ _ => ⟨rfl, rfl, rfl⟩

variable (σ s) in
/-- Flips the bit `found` if the output words of the cursor's cell are all uniform. -/
def test : Step (σ.Request × Hidden σ s) (σ.Port ⊕ Cells σ s) :=
  .batch .uniformity (fun _ => univ) (fun c l => c.2.2.elim 0 fun u => .reg (.inr (u.1.1, σ.answered false l)))
    (fun _ o => onCursor (if ∀ l, o l then flipFound else 1))
    fun c o => ⟨rfl, by obtain ⟨z, labels, _ | u⟩ := c <;> split_ifs <;> rfl, rfl⟩

variable (z : Point σ V) (y : σ.Block V) (T : Table σ s V) (cursor : Cursor s)

theorem next_look {o : TestKind → Form (σ.Port ⊕ Cells σ s) → Prop}
    (h : ∀ i a, T.1.1 i ≠ none → (o .equality (compare z.back (i, a)) ↔ T.2 (i, σ.asked z.back a) = z.word a)) :
    (look σ s).next o ((z.back, z.tag), T.1, cursor) =
      ((z.back, z.tag), T.1, Equiv.swap none (T.1.find (T.Hit z)) cursor) := by
  simp only [look, Step.batch, Step.next, leafAt_testAll]
  refine congrArg (fun hit => ((z.back, z.tag), T.1, Equiv.swap none (T.1.find hit) cursor)) ?_
  ext i
  exact and_congr_right fun tag => forall_congr' fun a => by simp [tag, h i a (by simp [tag])]

open Classical in
theorem next_test (o : TestKind → Form (σ.Port ⊕ Cells σ s) → Prop) (r : σ.Request) (c : Labels σ s) (spot : Spot s)
    (found : Bool) : (test σ s).next o (r, c, some (spot, found)) =
      (r, c, some (spot, if ∀ l, o .uniformity (.reg (.inr (spot.1, σ.answered false l))) then !found else found)) := by
  simp only [test, Step.batch, Step.next, leafAt_testAll, mem_toList, mem_univ, true_and, Option.elim_some,
    decide_eq_true_eq]
  split_ifs <;> rfl

theorem next_test_none (o : TestKind → Form (σ.Port ⊕ Cells σ s) → Prop) (r : σ.Request) (c : Labels σ s) :
    (test σ s).next o (r, c, none) = (r, c, none) := by
  simp only [test, Step.batch, Step.next, leafAt_testAll]
  split_ifs <;> rfl

/-! ## Putting the entry back -/

variable [AddCommGroup V] [Module F2 V]

/-- The table with the entry put back, if there is one. -/
def restored (z : Point σ V) (T : Table σ s V) : Cursor s → Table σ s V
  | some (spot, true) => T.put z spot
  | _ => T

/-- What that does to the control data. -/
def restoreLabels (tag : σ.Tag) : Cursor s → Equiv.Perm (Labels σ s)
  | some (spot, true) => Labels.put tag spot
  | _ => 1

/-- What it does to the words. -/
def restoreWords (c : σ.Request × Hidden σ s) (x : σ.Port ⊕ Cells σ s → V) : σ.Port ⊕ Cells σ s → V :=
  Sum.elim (fun i => x (.inl i))
    (restored ⟨c.1.1, c.1.2, fun a => x (.inl (.inl a))⟩ (c.2.1, fun i => x (.inr i)) c.2.2).2

/-- This map is linear. -/
theorem combine_restoreWords (c : σ.Request × Hidden σ s) (x : σ.Port ⊕ Cells σ s → V) (i) :
    combine x (restoreWords c Form.reg i) = restoreWords c x i := by
  obtain ⟨z, labels, _ | ⟨spot, _ | _⟩⟩ := c <;> rcases i with i | ⟨i, l | p⟩ <;>
    simp [restoreWords, restored, Table.put, Point.entry, apply_ite (combine x)]

omit [Module F2 V] in
theorem restoreWords_injective (c : σ.Request × Hidden σ s) : Function.Injective (restoreWords (V := V) c) := by
  intro x y same
  have port (i) : x (.inl i) = y (.inl i) := congrFun same (.inl i)
  ext (i | ⟨i, p⟩)
  · exact port i
  obtain ⟨z, labels, _ | ⟨spot, _ | _⟩⟩ := c
  · exact congrFun same (.inr _)
  · exact congrFun same (.inr _)
  by_cases new : i = spot.1
  · simpa [restoreWords, restored, Table.put, port, new] using congrFun same (.inr (spot.swap i, σ.turn z.1 p))
  · simpa [restoreWords, restored, Table.put, new] using congrFun same (.inr (spot.swap i, p))

variable (σ s) in
/-- If the bit `found` is set, makes an entry from the query and the first empty cell. -/
def restore : Step (σ.Request × Hidden σ s) (σ.Port ⊕ Cells σ s) :=
  .ofForms
    { toFun c := (c.1, restoreLabels c.1.2 c.2.2 c.2.1, c.2.2)
      invFun c := (c.1, (restoreLabels c.1.2 c.2.2).symm c.2.1, c.2.2)
      left_inv c := by simp
      right_inv c := by simp }
    (restoreWords · Form.reg) fun c => by simpa only [combine_restoreWords] using restoreWords_injective c

theorem run_restore (passes) :
    (restore σ s).run passes (state z y T cursor) = state z y (restored z T cursor) cursor := by
  simp only [restore, Step.run_ofForms, combine_restoreWords]
  rcases cursor with _ | ⟨spot, _ | _⟩ <;> rfl

/-! ## Adding the answer -/

/-- The answer of the entry that has been taken out, or zero. -/
def answer (T : Table σ s V) : Cursor s → σ.Block V
  | some (spot, true) => T.output spot.1
  | _ => 0

/-- Adds that answer to the response. -/
def addWords (c : σ.Request × Hidden σ s) (x : σ.Port ⊕ Cells σ s → V) : σ.Port ⊕ Cells σ s → V :=
  fun i => x i + Sum.elim (Sum.elim (fun _ => 0) (answer (c.2.1, fun i => x (.inr i)) c.2.2)) (fun _ => 0) i

theorem combine_addWords (c : σ.Request × Hidden σ s) (x : σ.Port ⊕ Cells σ s → V) (i) :
    combine x (addWords c Form.reg i) = addWords c x i := by
  obtain ⟨z, labels, _ | ⟨spot, _ | _⟩⟩ := c <;> rcases i with (i | i) | i <;> simp [addWords, answer, Table.output]

theorem addWords_addWords (c : σ.Request × Hidden σ s) (x : σ.Port ⊕ Cells σ s → V) :
    addWords c (addWords c x) = x := by
  ext ((i | i) | i) <;> simp [addWords, add_add_cancel_right]

variable (σ s) in
/-- If the bit `found` is set, adds the output words of the cursor's cell to the response. -/
def add : Step (σ.Request × Hidden σ s) (σ.Port ⊕ Cells σ s) :=
  .ofForms 1 (addWords · Form.reg) fun c => by
    simpa only [combine_addWords] using Function.LeftInverse.injective (addWords_addWords (V := F2) c)

theorem run_add (passes) : (add σ s).run passes (state z y T cursor) = state z (y + answer T cursor) T cursor := by
  simp only [add, Step.run_ofForms, combine_addWords]
  refine Prod.ext rfl ?_
  ext ((i | i) | i) <;> simp [addWords, state]

/-! ## The circuit -/

variable (σ s)

/-- The decompression at the query point. -/
def decompress : TestCircuit (σ.Request × Hidden σ s) (σ.Port ⊕ Cells σ s) := [look σ s, (restore σ s).inv, test σ s]

/-- One query to the compressed oracle whose table has `s` cells. -/
def circuit : TestCircuit (σ.Request × Hidden σ s) (σ.Port ⊕ Cells σ s) :=
  decompress σ s ++ [add σ s] ++ (decompress σ s).inv

end Query
end QuantumIdealCipher
