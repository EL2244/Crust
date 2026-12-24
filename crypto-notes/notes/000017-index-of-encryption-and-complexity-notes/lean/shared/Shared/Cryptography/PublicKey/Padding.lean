import Shared.Complexity.PolyTime.Circuit.Gates
import Shared.Cryptography.Definitions.Attackers

/-! # Padding a circuit to `N` inputs, `N` gates and `N` outputs -/

noncomputable section
namespace Cryptography.Padding
open Complexity

section
variable {ι κ : Type} [Coded ι] [Finite ι] [Coded κ] [Finite κ] {s N : ℕ}

open Classical in
/-- The place of `i` in the list of all indices. -/
def position (i : ι) : ℕ := (allOf ι).idxOf i

/-- The entries of `x` in order, followed by zeros. -/
def write (N : ℕ) (x : ι → F2) : Str N := fun p => ((allOf ι)[p.val]?).elim 0 x

/-- The table that stands at the start of `z`. -/
def read (z : Str N) : ι → F2 := fun i => if h : position i < N then z ⟨position i, h⟩ else 0

theorem read_write (h : Nat.card ι ≤ N) (x : ι → F2) : read (write N x) = x := by
  classical
  funext i
  have lt : position i < N := (List.idxOf_lt_length_of_mem (mem_allOf i)).trans_le (length_allOf.trans_le h)
  have get : (allOf ι)[position i]? = some i := List.getElem?_idxOf (mem_allOf i)
  simp only [read, dite_eq_left lt, write, get, Option.elim_some]

/-- The wire of the padded circuit that stands for `v`. -/
def wire (N : ℕ) (v : ι ⊕ F2 ⊕ Fin s) : Fin N ⊕ F2 ⊕ Fin N :=
  v.elim (fun i => if h : position i < N then .inl ⟨position i, h⟩ else .inr (.inl 0)) fun v =>
    v.elim (fun c => .inr (.inl c)) fun g => if h : g.val < N then .inr (.inr ⟨g.val, h⟩) else .inr (.inl 0)

/-- The padded circuit. The new gates and outputs are zero, and the new inputs are not read. -/
def circuit (N : ℕ) (C : Gates ι κ s) : Gates (Fin N) (Fin N) N where
  op g a b := if h : g.val < s then C.op ⟨g.val, h⟩ a b else 0
  left g := if h : g.val < s then wire N (C.left ⟨g.val, h⟩) else .inr (.inl 0)
  right g := if h : g.val < s then wire N (C.right ⟨g.val, h⟩) else .inr (.inl 0)
  out p := ((allOf κ)[p.val]?).elim (.inr (.inl 0)) fun k => wire N (C.out k)

theorem value_circuit (h : s ≤ N) (C : Gates ι κ s) (z : Str N) :
    C.value (read z) = fun g => (circuit N C).value z (g.castLE h) := by
  refine C.value_unique _ fun g => ?_
  have key (w : Str N) (v : ι ⊕ F2 ⊕ Fin s) :
      Gates.read z w (g.castLE h) (wire N v) = Gates.read (read z) (fun g => w (g.castLE h)) g v := by
    rcases v with i | c | j
    · simp only [wire, read, Gates.read, Sum.elim_inl]
      split_ifs <;> rfl
    · rfl
    · simp only [wire, Sum.elim_inr, dite_eq_left (j.2.trans_le h)]
      rfl
  rw [Gates.value_eq, ← key, ← key]
  generalize (circuit N C).value z = w
  have lt : (g.castLE h).val < s := g.2
  simp only [circuit, dite_eq_left lt]
  rfl

theorem run_circuit (h : s ≤ N) (C : Gates ι κ s) (z : Str N) : (circuit N C).run z = write N (C.run (read z)) := by
  funext p
  have key (w : Str N) (v : ι ⊕ F2 ⊕ Fin s) :
      (wire N v).elim z (Sum.elim id w) = v.elim (read z) (Sum.elim id fun g => w (g.castLE h)) := by
    rcases v with i | c | j
    · simp only [wire, read, Sum.elim_inl]
      split_ifs <;> rfl
    · rfl
    · simp only [wire, Sum.elim_inr, dite_eq_left (j.2.trans_le h)]
      rfl
  rw [Gates.run_apply]
  change Sum.elim z _ (((allOf κ)[p.val]?).elim _ _) = ((allOf κ)[p.val]?).elim _ _
  cases (allOf κ)[p.val]? with
  | none => rfl
  | some k => rw [Option.elim_some, Option.elim_some, key, Gates.run_apply, value_circuit h]

end

/-! ## Running time -/

universe u
variable {α : Type u} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]
  {s N : α → ℕ} {C : ∀ a, Gates (ι a) (κ a) (s a)}

/-- A circuit is coded as the tuple of its four tables. -/
theorem ptime_gates_iff : PTime e C ↔ PTime e fun a => ((C a).op, (C a).left, (C a).right, (C a).out) := .rfl

theorem bounded_gates (hι : Bounded e ι) (hκ : Listed e κ) (hs : PTime e s) :
    Bounded e fun a => Gates (ι a) (κ a) (s a) := by
  obtain ⟨b, hb, le⟩ : Bounded e fun a => (Fin (s a) → F2 → F2 → F2) × (Fin (s a) → ι a ⊕ F2 ⊕ Fin (s a)) ×
      (Fin (s a) → ι a ⊕ F2 ⊕ Fin (s a)) × (κ a → ι a ⊕ F2 ⊕ Fin (s a)) := by ptime
  exact ⟨b, hb, fun a C => le a (C.op, C.left, C.right, C.out)⟩

variable [∀ a, Finite (ι a)]

@[ptime] theorem ptime_position {i : ∀ a, ι a} (hι : Listed e ι) (hi : PTime e i) : PTime e fun a => position (i a) := by
  unfold position
  ptime

@[ptime] theorem ptime_write {x : ∀ a, ι a → F2} (hι : Listed e ι) (hN : PTime e N) (hx : PTime e x) :
    PTime e fun a => write (N a) (x a) := by
  unfold write
  ptime

@[ptime] theorem ptime_read {z : ∀ a, Str (N a)} (hι : Listed e ι) (hN : PTime e N) (hz : PTime e z) :
    PTime e fun a => (read (z a) : ι a → F2) := by
  unfold read
  ptime

@[ptime] theorem ptime_wire {v : ∀ a, ι a ⊕ F2 ⊕ Fin (s a)} (hι : Listed e ι) (hN : PTime e N) (hv : PTime e v) :
    PTime e fun a => wire (N a) (v a) := by
  unfold wire
  ptime

@[ptime] theorem ptime_circuit (hι : Listed e ι) (hκ : Listed e κ) (hs : PTime e s) (hN : PTime e N) (hC : PTime e C) :
    PTime e fun a => circuit (N a) (C a) := by
  rw [ptime_gates_iff] at hC ⊢
  have op : PTime e fun a => (C a).op := hC.fst
  have left : PTime e fun a => (C a).left := hC.snd.fst
  have right : PTime e fun a => (C a).right := hC.snd.snd.fst
  have out : PTime e fun a => (C a).out := hC.snd.snd.snd
  simp only [circuit]
  ptime

end Cryptography.Padding
