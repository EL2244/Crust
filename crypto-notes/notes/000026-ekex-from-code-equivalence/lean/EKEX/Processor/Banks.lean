import EKEX.Definitions.Machines
import EKEX.Definitions.Processor
import Shared.Quantum.Circuits.Wires

/-! # Keeping the sessions in banks

A machine cannot write a whole session into its memory in one step. So the simulation keeps the cells of each session apart, in a
*bank*, and a request only records the address at which the next bank starts. The *home* of an address is its cell in the latest bank that
covers it, or its cell in the memory if there is none. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {k n L : ℕ} {W Place : Type}

/-! ## An access, one cell at a time -/
section
variable (port : Port k ↪ W) (z : W → Bool) (v v' : Cell)

def dataWires : Fin 64 ↪ W := Embedding.inr.trans (Embedding.inr.trans port)
def addressOf : Address k := fun i => z (port (.inl i))
def exchanges : Bool := z (port (.inr (.inl ())))
def dataOf : Cell := fun i => z (dataWires port i)
def setData : W → Bool := overwrite (dataWires port) v z

@[simp] theorem addressOf_setData : addressOf port (setData port z v) = addressOf port z :=
  funext fun _ => overwrite_of_notMem _ _ _ fun ⟨_, e⟩ => by cases port.injective e
@[simp] theorem exchanges_setData : exchanges port (setData port z v) = exchanges port z :=
  overwrite_of_notMem _ _ _ fun ⟨_, e⟩ => by cases port.injective e
@[simp] theorem dataOf_setData : dataOf port (setData port z v) = v := overwrite_comp _ _ _
@[simp] theorem setData_setData : setData port (setData port z v) v' = setData port z v' := overwrite_overwrite _ _ _ _
@[simp] theorem setData_dataOf : setData port z (dataOf port z) = z := overwrite_self _ _

def addCells : Cell := fun i => v i ^^ v' i

@[simp] theorem addCells_addCells : addCells (addCells v v') v' = v := funext fun _ => by simp [addCells]

/-- What an access does to the registers and the addressed cell. -/
def work : (W → Bool) × Cell := if exchanges port z then (setData port z v, dataOf port z) else (setData port z (addCells (dataOf port z) v), v)

@[simp] theorem addressOf_work : addressOf port (work port z v).1 = addressOf port z := by unfold work; split_ifs <;> simp

/-- An access to a store in which the address `a` has the place `home a`. -/
def accessVia [DecidableEq Place] (home : Address k → Place) (s : (W → Bool) × (Place → Cell)) : (W → Bool) × (Place → Cell) :=
  ((work port s.1 (s.2 (home (addressOf port s.1)))).1, update s.2 (home (addressOf port s.1)) (work port s.1 (s.2 (home (addressOf port s.1)))).2)

theorem accessAt_eq (s : (W → Bool) × Memory k) : accessAt port s = accessVia port id s := by
  cases h : s.1 (port (.inr (.inl ()))) <;> simp only [accessAt, Memory.access, accessVia, work, exchanges, Function.comp_apply, h, Bool.false_eq_true, ite_true,
    ite_false, update_eq_self] <;> rfl

theorem accessAt_comp [DecidableEq Place] {home : Address k → Place} (inj : Injective home) (store : Place → Cell) :
    accessAt port (z, store ∘ home) = ((accessVia port home (z, store)).1, (accessVia port home (z, store)).2 ∘ home) :=
  (accessAt_eq _ _).trans (Prod.ext rfl (update_comp_eq_of_injective store inj ..).symm)

theorem accessVia_elsewhere [DecidableEq Place] (home : Address k → Place) (s : (W → Bool) × (Place → Cell)) (x : Place) (h : ∀ a, home a ≠ x) :
    (accessVia port home s).2 x = s.2 x := update_of_ne (h _).symm _ _

end

/-! ## The home of an address -/

theorem ofBits_injective : Injective (Nat.ofBits (n := k)) := fun a b e => funext fun i => by simpa using congrArg (·.testBit i) e

/-- Where each bank starts, if it has been asked for. -/
abbrev Starts (n k : ℕ) : Type := Fin n → Option (Address k)

/-- The memory and the banks. -/
abbrev Store (k : ℕ) (Slot : Type) : Type := Address k ⊕ Slot → Cell

variable (present : Fin n × Fin L → Bool) (starts : Starts n k) (a : Address k)

/-- Cell number `x.2` of bank number `x.1` was written to the address `a`. -/
def Hit (x : Fin n × Fin L) : Prop := present x ∧ ∃ s, starts x.1 = some s ∧ Nat.ofBits a = Nat.ofBits s + x.2

/-- No later bank was written there. -/
def Latest (x : Fin n × Fin L) : Prop := Hit present starts a x ∧ ∀ y, Hit present starts a y → y.1 ≤ x.1

open Classical in
def home : Address k ⊕ Fin n × Fin L := if h : ∃ x, Latest present starts a x then .inr h.choose else .inl a

/-- The next bank starts at `s`. -/
def enter (s : Address k) : Starts n k := fun j => if starts j = none ∧ ∀ i : Fin n, i < j → starts i ≠ none then some s else starts j

variable {present starts a}

theorem home_eq_inr {x : Fin n × Fin L} : home present starts a = .inr x ↔ Latest present starts a x := by
  unfold home
  split_ifs with h
  · refine ⟨fun e => Sum.inr_injective e ▸ h.choose_spec, fun hx => congrArg _ ?_⟩
    have hy := h.choose_spec
    generalize h.choose = y at hy
    have same := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    obtain ⟨-, s, hs, e⟩ := hx.1
    obtain ⟨-, s', hs', e'⟩ := hy.1
    cases (same ▸ hs').symm.trans hs
    exact Prod.ext same (Fin.ext (by omega))
  · exact ⟨False.elim, fun hx => h ⟨x, hx⟩⟩

theorem home_eq_inl {b : Address k} : home present starts a = .inl b ↔ a = b ∧ ∀ x, ¬Hit present starts a x := by
  classical
  unfold home
  split_ifs with h
  · exact ⟨False.elim, fun none => none.2 _ h.choose_spec.1⟩
  · refine ⟨fun e => ⟨Sum.inl_injective e, fun x hx => h ?_⟩, fun e => congrArg _ e.1⟩
    obtain ⟨y, hy, most⟩ := Finset.exists_max_image (Finset.univ.filter (Hit present starts a)) (·.1) ⟨x, by simpa⟩
    exact ⟨y, by simpa using hy, fun y' h => most y' (by simpa)⟩

theorem home_injective : Injective (home present starts) := fun a b e => by
  rcases h : home present starts b with c | x
  · exact (home_eq_inl.1 (e.trans h)).1.trans (home_eq_inl.1 h).1.symm
  · obtain ⟨-, s, hs, first⟩ := (home_eq_inr.1 (e.trans h)).1
    obtain ⟨-, s', hs', second⟩ := (home_eq_inr.1 h).1
    cases hs.symm.trans hs'
    exact ofBits_injective (first.trans second.symm)

/-! ## A new session -/

/-- The first `asked` banks are in use. Those that can be asked for in the remaining time still hold their sessions. -/
structure Ready (deliver : ℕ → Bool → Delivery L) (present : Fin n × Fin L → Bool) (time asked : ℕ) (starts : Starts n k)
    (store : Store k (Fin n × Fin L)) : Prop where
  counted : ∀ j, starts j = none ↔ asked ≤ j
  waiting : ∀ j, asked ≤ j → j < asked + time → ∀ alice i,
    deliver j alice i = if h : j < n then (if present (⟨j, h⟩, i) then some (store (.inr (⟨j, h⟩, i))) else none) else none

namespace Ready
variable {deliver : ℕ → Bool → Delivery L} {t t' asked : ℕ} {store store' : Store k (Fin n × Fin L)}

theorem mono (h : Ready deliver present t asked starts store) (le : t' ≤ t) : Ready deliver present t' asked starts store :=
  ⟨h.counted, fun j low high => h.waiting j low (by omega)⟩

theorem unused (h : Ready deliver present t asked starts store) {x : Fin n × Fin L} (late : asked ≤ x.1) (a : Address k) :
    home present starts a ≠ .inr x := fun e => by
  obtain ⟨-, s, hs, -⟩ := (home_eq_inr.1 e).1
  cases hs.symm.trans ((h.counted _).2 late)

/-- Cells that are the home of an address may change. -/
theorem congr (h : Ready deliver present t asked starts store) (same : ∀ x, (∀ a, home present starts a ≠ x) → store' x = store x) :
    Ready deliver present t asked starts store' :=
  ⟨h.counted, fun j low high alice i => (h.waiting j low high alice i).trans
    (dite_congr rfl (fun _ => by rw [same _ (h.unused low)]) fun _ => rfl)⟩

theorem enter_eq (h : Ready deliver present t asked starts store) (s : Address k) (j : Fin n) :
    enter starts s j = if j = asked then some s else starts j := by
  refine if_congr ?_ rfl rfl
  simp only [Ne, h.counted, Fin.lt_def]
  exact ⟨fun ⟨low, first⟩ => by have := first ⟨asked, by omega⟩; simp only at this; omega, fun e => ⟨e.ge, fun i _ => by omega⟩⟩

theorem next (h : Ready deliver present (t + 1) asked starts store) (s : Address k) : Ready deliver present t (asked + 1) (enter starts s) store :=
  ⟨fun j => by rw [h.enter_eq]; split_ifs <;> simp only [h.counted, false_iff] <;> omega, fun j low high => h.waiting j (by omega) (by omega)⟩

/-- **A request moves the homes of the addresses that it writes,** to cells that already hold the new values. -/
theorem moves (h : Ready deliver present (t + 1) asked starts store) (alice : Bool) (s a : Address k) :
    (deliver asked alice).cell s a = none ∧ home present (enter starts s) a = home present starts a ∨
      (deliver asked alice).cell s a = some (store (home present (enter starts s) a)) ∧
        ∀ b, home present starts b ≠ home present (enter starts s) a := by
  have waiting := h.waiting asked le_rfl (by omega) alice
  by_cases new : ∃ x : Fin n × Fin L, x.1 = asked ∧ present x ∧ Nat.ofBits a = Nat.ofBits s + x.2
  · obtain ⟨x, rfl, there, e⟩ := new
    have moved : home present (enter starts s) a = .inr x := home_eq_inr.2 ⟨⟨there, s, by simp [h.enter_eq], e⟩, fun y ⟨_, _, hy, _⟩ =>
      Fin.le_def.2 (by have := ((h.next s).counted y.1).not.1 (by simp [hy]); omega)⟩
    rw [moved]
    exact .inr ⟨by simp [Delivery.cell, e, waiting, there], h.unused le_rfl⟩
  refine .inl ⟨?_, ?_⟩
  · simp only [Delivery.cell, waiting]
    split_ifs with inside _ there
    exacts [(new ⟨_, rfl, there, by simp only; omega⟩).elim, rfl, rfl, rfl]
  have same (x) : Hit present (enter starts s) a x ↔ Hit present starts a x := by
    rw [Hit, Hit, h.enter_eq]
    split_ifs with e
    · rw [(h.counted _).2 e.ge]; simpa using fun there at' => new ⟨x, e, there, at'⟩
    · rfl
  rcases e : home present starts a with b | x
  · simpa only [home_eq_inl, same] using e
  · simpa only [home_eq_inr, Latest, same] using e

theorem write_eq (h : Ready deliver present (t + 1) asked starts store) (alice : Bool) (s : Address k) :
    (deliver asked alice).write s (store ∘ home present starts) = store ∘ home present (enter starts s) :=
  funext fun a => by rcases h.moves alice s a with ⟨e, same⟩ | ⟨e, -⟩ <;> simp [Delivery.write, *]

end Ready
end EKEX.Unrolling
