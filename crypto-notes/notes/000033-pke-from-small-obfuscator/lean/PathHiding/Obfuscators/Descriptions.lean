import PathHiding.Definitions.Obfuscators
import Shared.Cryptography.PublicKey.Padding

/-!
# Describing a circuit (Lemma 7.4(b))

A circuit with hidden inputs `y` has a description in which every bit is a constant or a bit of `y`. The inner wires hold
first the bits of `y` and then the gates. The wire of a gate picks up its earlier operand, carries it as far as the later
one, and applies the gate there.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

variable {η κ : Type} [Coded η] [Finite η] [Coded κ] [Finite κ] {l s t : ℕ}

namespace Description

/-! ## The row of one gate

An operand is the number of a wire, or a constant. -/

/-- The wire at which an operand is available. -/
def place (u : ℕ ⊕ F2) : ℕ := u.elim (fun i => i) fun _ => 0

/-- What the wire of the gate `op u v` does at the wire `j`, when it holds `a` and that wire holds `b`. -/
def row (op : F2 → F2 → F2) (u v : ℕ ⊕ F2) (j : ℕ) (a b : F2) : F2 :=
  if j = max (place u) (place v) then
    op (u.elim (fun i => if i = j then b else a) fun c => c) (v.elim (fun i => if i = j then b else a) fun c => c)
  else if j = min (place u) (place v) then b else a

theorem foldl_row (op : F2 → F2 → F2) (u v : ℕ ⊕ F2) (w : ℕ → F2) (n : ℕ) :
    Fin.foldl n (fun a j => row op u v j a (w j)) 0 =
      if max (place u) (place v) < n then op (u.elim w fun c => c) (v.elim w fun c => c)
      else if min (place u) (place v) < n then w (min (place u) (place v)) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have operand (o : ℕ ⊕ F2) {w' : ℕ → F2} (h : w' (place o) = w (place o)) :
        (o.elim w' fun c => c) = o.elim w fun c => c := by
      cases o
      exacts [h, rfl]
    simp only [Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last]
    rw [ih, row]
    clear ih
    by_cases last : n = max (place u) (place v)
    · rw [ite_eq_left last, ite_eq_left (last ▸ n.lt_succ_self : max (place u) (place v) < n + 1)]
      exact congrArg₂ op (operand u (by grind)) (operand v (by grind))
    · rw [ite_eq_right last]
      grind

/-! ## The rows of a circuit -/

/-- The operand for the wire `v` of a circuit, as seen from the gate `g`. -/
def source (g : ℕ) (v : (η ⊕ Fin l) ⊕ F2 ⊕ Fin t) : ℕ ⊕ F2 :=
  v.elim (fun v => .inl (v.elim (fun h => l + Padding.position h) fun i => i.val)) fun v =>
    v.elim (fun c => .inr c) fun g' => if g'.val < g then .inl (l + Nat.card η + g'.val) else .inr 0

private theorem position_lt (h : η) : Padding.position h < Nat.card η := by
  classical
  exact (List.idxOf_lt_length_of_mem (mem_allOf h)).trans_eq length_allOf

theorem place_source_lt (hl : 0 < l) (g : ℕ) (v : (η ⊕ Fin l) ⊕ F2 ⊕ Fin t) : place (source g v) < l + Nat.card η + g := by
  rcases v with (h | i) | c | g' <;> simp only [source, Sum.elim_inl, Sum.elim_inr]
  · exact Nat.lt_add_right g (Nat.add_lt_add_left (position_lt h) l)
  · exact Nat.lt_add_right g (Nat.lt_add_right _ i.2)
  · exact Nat.lt_add_right g (Nat.lt_add_right _ hl)
  · split_ifs with lt
    exacts [Nat.add_lt_add_left lt _, Nat.lt_add_right g (Nat.lt_add_right _ hl)]

/-- The entries for the wires `i` and `j`. -/
def entry (s : ℕ) (C : Gates (η ⊕ Fin l) κ t) (i j : ℕ) (a b : F2) : η ⊕ F2 :=
  if l + s ≤ i then
    .inr (((allOf κ)[i - (l + s)]?).elim 0 fun k => row (fun a _ => a) (source t (C.out k)) (.inr 0) j a b)
  else ((allOf η)[i - l]?).elim
    (.inr (if h : i - (l + Nat.card η) < t then
      row (C.op ⟨_, h⟩) (source (i - (l + Nat.card η)) (C.left ⟨_, h⟩)) (source (i - (l + Nat.card η)) (C.right ⟨_, h⟩)) j a b
    else 0)) fun h => .inl h

end Description

/-- For each position of the description of `C`, the hidden input or the constant that stands there. -/
def describe (s : ℕ) (C : Netlist (η ⊕ Fin l) κ) : Position l s → η ⊕ F2 :=
  fun p => Description.entry s C.2 p.1 p.2.1 p.2.2.1 p.2.2.2

namespace Description

/-- The description of `C` with its hidden inputs fixed to `y`. -/
def ofCircuit (s : ℕ) (C : Netlist (η ⊕ Fin l) κ) (y : η → F2) : Description l s := fun p => (describe s C p).elim y id

/-- **Lemma 7.4(b).** The description computes the outputs of the circuit, followed by zeros. -/
theorem run_ofCircuit {C : Netlist (η ⊕ Fin l) κ} (hl : 0 < l) (fits : Nat.card η + C.1 ≤ s) (y : η → F2) (x : Str l) :
    (ofCircuit s C y).run x = Padding.write s (C.run (Sum.elim y x)) := by
  classical
  obtain ⟨t, C⟩ := C
  change _ + t ≤ s at fits
  -- `w` lists the values of the wires
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F2, ∀ i, (ofCircuit s ⟨t, C⟩ y).wire x i = w i :=
    ⟨fun i => if h : i < l + s + s then (ofCircuit s ⟨t, C⟩ y).wire x ⟨i, h⟩ else 0, fun i => by simp⟩
  have input (i : Fin l) : w i = x i := by
    rw [← hw ⟨i, by omega⟩, wire, dite_eq_left i.2]
  have inner {i : ℕ} (le : l ≤ i) (lt : i < l + s + s) :
      w i = Fin.foldl i (fun a j => (entry s C i j a (w j)).elim y id) 0 := by
    rw [← hw ⟨i, lt⟩, wire, dite_eq_right (Nat.not_lt.2 le)]
    simp only [hw]
    rfl
  have constant {i : ℕ} (pos : 0 < i) (c : F2) : Fin.foldl i (fun _ _ => c) 0 = c := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
    rw [Fin.foldl_succ_last]
  have hidden (h : η) : w (l + Padding.position h) = y h := by
    have := position_lt h
    have get : (allOf η)[Padding.position h]? = some h := List.getElem?_idxOf (mem_allOf h)
    rw [inner (by omega) (by omega)]
    simp only [entry, ite_eq_right (show ¬l + s ≤ l + Padding.position h by omega), Nat.add_sub_cancel_left, get]
    exact constant (by omega) (y h)
  have operand (g : ℕ) (v : (η ⊕ Fin l) ⊕ F2 ⊕ Fin t) : ((source g v).elim w fun c => c) =
      v.elim (Sum.elim y x) (Sum.elim id fun g' : Fin t => if g'.val < g then w (l + Nat.card η + g') else 0) := by
    rcases v with (h | i) | c | g'
    exacts [hidden h, input i, rfl, by simp only [source, Sum.elim_inr]; split_ifs <;> rfl]
  have gates : C.value (Sum.elim y x) = fun g : Fin t => w (l + Nat.card η + g) := C.value_unique _ fun g => by
    have past : (allOf η)[l + Nat.card η + g - l]? = none := List.getElem?_eq_none (by rw [length_allOf]; omega)
    rw [inner (by omega) (by omega)]
    simp only [entry, ite_eq_right (show ¬l + s ≤ l + Nat.card η + g by omega), past, Nat.add_sub_cancel_left, dite_eq_left g.2,
      Option.elim_none, Sum.elim_inr, id]
    rw [foldl_row, ite_eq_left (max_lt (place_source_lt hl _ _) (place_source_lt hl _ _)), operand, operand]
    rfl
  funext o
  rw [run, hw, Fin.val_natAdd, inner (by omega) (by omega)]
  simp only [entry, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Sum.elim_inr, id, Padding.write]
  cases (allOf κ)[o.val]? with
  | none => exact constant (by omega) 0
  | some k =>
    simp only [Option.elim_some]
    have early := place_source_lt hl t (C.out k)
    have zero : place (.inr 0) = 0 := rfl
    rw [foldl_row, ite_eq_left (by omega), operand]
    simp only [Netlist.run, Gates.run_apply, gates, Fin.is_lt, ite_true]

/-! ## Running a description -/

/-- Recomputes every wire from the values `w` of the earlier wires. -/
def sweep (c : Description l s) (x : Str l) (w : Str (l + s + s)) : Str (l + s + s) := fun i =>
  if h : i.val < l then x ⟨i, h⟩
  else (List.finRange i).foldl (fun v j => c (i, j.castLE i.2.le, v, w (j.castLE i.2.le))) 0

theorem sweep_wire (c : Description l s) (x : Str l) (i : Fin (l + s + s)) : c.sweep x (c.wire x) i = c.wire x i := by
  rw [wire, sweep, Fin.foldl_eq_finRange_foldl]

theorem sweep_congr (c : Description l s) (x : Str l) {w w' : Str (l + s + s)} {i : Fin (l + s + s)}
    (h : ∀ j : Fin (l + s + s), j.val < i → w j = w' j) : c.sweep x w i = c.sweep x w' i := by
  simp only [sweep, fun j : Fin i => h (j.castLE i.2.le) j.2]

theorem iterate_sweep (c : Description l s) (x : Str l) (w : Str (l + s + s)) {n : ℕ} {i : Fin (l + s + s)} (lt : i < n) :
    (c.sweep x)^[n] w i = c.wire x i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← sweep_wire]
    exact c.sweep_congr x fun j hj => ih (by omega)

end Description

/-! ## Running time -/

section Time
open Description
variable {α : Type} {e : α → Tree} {η κ : α → Type} [∀ a, Coded (η a)] [∀ a, Finite (η a)] [∀ a, Coded (κ a)]
  [∀ a, Finite (κ a)] {l s t : α → ℕ}

@[ptime] theorem Description.ptime_run {c : ∀ a, Description (l a) (s a)} {x : ∀ a, Str (l a)} (hl : PTime e l)
    (hs : PTime e s) (hc : PTime e c) (hx : PTime e x) : PTime e fun a => (c a).run (x a) := by
  have sweeps : PTime e fun a => ((c a).sweep (x a))^[l a + s a + s a] fun _ => 0 := by
    unfold sweep
    ptime
  have wires : PTime e fun a => (c a).wire (x a) := sweeps.congr fun a => funext fun i => (iterate_sweep _ _ _ i.2).symm
  unfold run
  ptime

@[ptime] theorem ptime_describe {C : ∀ a, Netlist (η a ⊕ Fin (l a)) (κ a)} (hη : Listed e η) (hκ : Listed e κ)
    (hl : PTime e l) (hs : PTime e s) (hC : PTime e C) : PTime e fun a => describe (s a) (C a) := by
  have ht : PTime e fun a => (C a).1 := PTree.fst hC
  have tables := (Padding.ptime_gates_iff (C := fun a => (C a).2)).1 (PTree.snd hC)
  have op : PTime e fun a => (C a).2.op := tables.fst
  have left : PTime e fun a => (C a).2.left := tables.snd.fst
  have right : PTime e fun a => (C a).2.right := tables.snd.snd.fst
  have out : PTime e fun a => (C a).2.out := tables.snd.snd.snd
  have rows : PTime (ext e fun _ => (F2 → F2 → F2) × (ℕ ⊕ F2) × (ℕ ⊕ F2) × ℕ × F2 × F2) fun p =>
      row p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    unfold row place
    ptime
  have sources : PTime (ext e fun a => ℕ × ((η a ⊕ Fin (l a)) ⊕ F2 ⊕ Fin (C a).1)) fun p => source p.2.1 p.2.2 := by
    unfold source
    ptime
  unfold describe entry
  ptime

@[ptime] theorem Description.ptime_ofCircuit {C : ∀ a, Netlist (η a ⊕ Fin (l a)) (κ a)} {y : ∀ a, η a → F2}
    (hη : Listed e η) (hκ : Listed e κ) (hl : PTime e l) (hs : PTime e s) (hC : PTime e C) (hy : PTime e y) :
    PTime e fun a => ofCircuit (s a) (C a) (y a) := by
  have := ptime_describe hη hκ hl hs hC
  unfold ofCircuit
  ptime

end Time
end PathHiding
