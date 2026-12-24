import PathHiding.Garbling.Gates
import PathHiding.Netlists
import Shared.Complexity.PolyTime.Calculus.Strings

/-!
# A circuit as a wiring and tables (Lemma 10.4)

The inputs and the two constants become sources, and each output gets a gate of its own. These nodes are named by strings
of `w` bits, so that a pseudorandom function can be applied to them. The names that are left over stand for the constant 0.
-/

noncomputable section
namespace PathHiding.Garbling
open Complexity Cryptography

/-! ## Names -/

section
variable {V : Type} [Finite V] [Coded V] {w : ℕ}

open Classical in
/-- The position of `v` in the list of all elements, in binary. -/
def nameOf (w : ℕ) (v : V) : Str w := bin w ((allOf V).idxOf v)

/-- The element with the name `j`, or `default` if there is none. -/
def named (default : V) (j : Str w) : V := (allOf V).getD (num j) default

theorem named_nameOf (room : Nat.card V ≤ 2 ^ w) (default v : V) : named default (nameOf w v) = v := by
  classical
  have lt := List.idxOf_lt_length_iff.2 (mem_allOf v)
  rw [named, nameOf, num_bin ((lt.trans_eq length_allOf).trans_le room), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_idxOf]

end

/-! ## Nodes -/

section
variable {ι κ : Type} (C : Netlist ι κ) {w : ℕ}

/-- The inputs, constants, gates and outputs. -/
abbrev Node : Type := (ι ⊕ F2 ⊕ Fin C.1) ⊕ κ

def rank (v : Node C) : ℕ := v.elim (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun g => g.val + 1)) fun _ => C.1 + 1

/-- The wire that the gate `g` really reads when it refers to `v`. A reference to a later gate counts as 0. -/
def operand (g : Fin C.1) (v : ι ⊕ F2 ⊕ Fin C.1) : Node C := if rank C (.inl v) ≤ g then .inl v else .inl (.inr (.inl 0))

/-- A source counts as its own predecessor. -/
def predecessor (v : Node C) (side : F2) : Node C :=
  v.elim (Sum.elim (fun _ => v) (Sum.elim (fun _ => v) fun g => operand C g (if side = 0 then C.2.left g else C.2.right g)))
    fun k => .inl (C.2.out k)

/-- The truth table of a node, when the input is `x`. -/
def table (x : ι → F2) (v : Node C) : Row → F2 := fun a =>
  v.elim (Sum.elim x (Sum.elim (fun c => c) fun g => C.2.op g (a 0) (a 1))) fun _ => a 0

def valueAt (x : ι → F2) (v : Node C) : F2 := (v.elim id C.2.out).elim x (Sum.elim id (C.2.value x))

/-- The outputs have the values `y`, and all other nodes the value 0. -/
def outputAt (y : κ → F2) (v : Node C) : F2 := v.elim (fun _ => 0) y

theorem rank_wire_le (v : ι ⊕ F2 ⊕ Fin C.1) : rank C (.inl v) ≤ C.1 := by
  rcases v with _ | _ | g
  exacts [Nat.zero_le _, Nat.zero_le _, g.2]

theorem rank_predecessor {v : Node C} (inner : rank C v ≠ 0) (side : F2) : rank C (predecessor C v side) < rank C v := by
  rcases v with (_ | _ | g) | k
  · exact (inner rfl).elim
  · exact (inner rfl).elim
  · have low (u) : rank C (operand C g u) ≤ g := by
      unfold operand
      split_ifs with h
      exacts [h, Nat.zero_le _]
    exact Nat.lt_succ_of_le (low _)
  · exact Nat.lt_succ_of_le (rank_wire_le C _)

theorem valueAt_operand (x : ι → F2) (g : Fin C.1) (v : ι ⊕ F2 ⊕ Fin C.1) :
    valueAt C x (operand C g v) = Gates.read x (C.2.value x) g v := by
  rcases v with _ | _ | g'
  · exact congrArg (valueAt C x) (ite_eq_left (Nat.zero_le _))
  · exact congrArg (valueAt C x) (ite_eq_left (Nat.zero_le _))
  · by_cases h : g' < g
    · exact (congrArg (valueAt C x) (ite_eq_left h)).trans (ite_eq_left h).symm
    · exact (congrArg (valueAt C x) (ite_eq_right h)).trans (ite_eq_right h).symm

theorem table_eq_valueAt (x : ι → F2) (v : Node C) (a : Row)
    (h : rank C v ≠ 0 → ∀ side, a side = valueAt C x (predecessor C v side)) : table C x v a = valueAt C x v := by
  rcases v with (_ | _ | g) | k
  · rfl
  · rfl
  · have read (side) := (h (Nat.succ_ne_zero _) side).trans (valueAt_operand C x g _)
    exact (congrArg₂ (C.2.op g) (read 0) (read 1)).trans (C.2.value_eq x g).symm
  · exact h (Nat.succ_ne_zero _) 0

/-- Only the table of an input node depends on that input. -/
theorem table_congr {x x' : ι → F2} {v : Node C} (h : ∀ i, v = .inl (.inl i) → x i = x' i) : table C x v = table C x' v := by
  rcases v with (i | _) | _
  exacts [funext fun _ => h i rfl, rfl, rfl]

variable [Finite ι] [Finite κ]

theorem isProj_table (v : Node C) : IsProj fun x => table C x v := .pi fun a => by
  rcases v with (i | u) | k
  exacts [IsProj.apply i, IsProj.const (table C 0 (.inl (.inr u)) a), IsProj.const (a 0)]

omit [Finite ι] in
theorem isProj_outputAt (v : Node C) : IsProj fun y => outputAt C y v := by
  rcases v with _ | k
  exacts [IsProj.const (0 : F2), IsProj.apply k]

theorem card_node : Nat.card (Node C) = Nat.card ι + C.1 + Nat.card κ + 2 := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_fin, show Nat.card F2 = 2 by simp]
  omega

/-! ## The wiring, on names -/

variable [Coded ι] [Coded κ]

def node (j : Str w) : Node C := named (.inl (.inr (.inl 0))) j

def wiring (j : Str w) : Wiring (Str w) :=
  (fun side => nameOf w (predecessor C (node C j) side), if rank C (node C j) = 0 then 0 else 1,
    if C.1 < rank C (node C j) then 1 else 0)

theorem inner_iff {j : Str w} : (wiring C j).2.1 = 1 ↔ rank C (node C j) ≠ 0 := by
  by_cases h : rank C (node C j) = 0 <;> simp +decide [wiring, h]

theorem output_iff {j : Str w} : (wiring C j).2.2 = 1 ↔ C.1 < rank C (node C j) := by
  by_cases h : C.1 < rank C (node C j) <;> simp +decide [wiring, h]

theorem valueAt_output (x : ι → F2) (j : Str w) (output : (wiring C j).2.2 = 1) :
    valueAt C x (node C j) = outputAt C (C.run x) (node C j) := by
  rw [output_iff] at output
  generalize node C j = v at output
  rcases v with u | k
  exacts [absurd (rank_wire_le C u) (Nat.not_le.2 output), rfl]

variable {C} (room : Nat.card (Node C) ≤ 2 ^ w)
include room

theorem node_nameOf (v : Node C) : node C (nameOf w v) = v := named_nameOf room _ v

theorem node_wiring (j : Str w) (side : F2) : node C ((wiring C j).1 side) = predecessor C (node C j) side :=
  node_nameOf room _

theorem ranked : Ranked (wiring C) (fun j : Str w => rank C (node C j)) (C.1 + 2) where
  lt j := by
    rcases node C j with u | k
    exacts [(rank_wire_le C u).trans_lt (by omega), Nat.lt_succ_self _]
  predecessor j inner side := node_wiring room j side ▸ rank_predecessor C ((inner_iff C).1 inner) side

theorem hasValues (x : ι → F2) :
    HasValues (wiring C) (fun j : Str w => table C x (node C j)) fun j => valueAt C x (node C j) :=
  fun j a h => table_eq_valueAt C x _ a fun inner side =>
    (h ((inner_iff C).2 inner) side).trans (congrArg _ (node_wiring room j side))

end

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]
  {C : ∀ a, Netlist (ι a) (κ a)} {w : α → ℕ} {v : ∀ a, Node (C a)} {j : ∀ a, Str (w a)}

theorem pbound_two_pow (h : Listed e fun a => Str (w a)) : PBound e fun a => 2 ^ w a :=
  h.pbound_card.of_le fun a => by simp

@[ptime] theorem ptime_nameOf {k : ∀ a, κ a} (hw : PTime e w) (hκ : Listed e κ) (hk : PTime e k) :
    PTime e fun a => nameOf (w a) (k a) := by
  unfold nameOf
  ptime

@[ptime] theorem ptime_rank (hC : PTime e C) (hv : PTime e v) : PTime e fun a => rank (C a) (v a) := by
  unfold rank
  ptime

@[ptime] theorem ptime_predecessor {side : α → F2} (hC : PTime e C) (hv : PTime e v) (hs : PTime e side) :
    PTime e fun a => predecessor (C a) (v a) (side a) := by
  unfold predecessor operand
  ptime

variable [∀ a, Finite (ι a)]

@[ptime] theorem ptime_table {x : ∀ a, ι a → F2} (hC : PTime e C) (hx : PTime e x) (hv : PTime e v) :
    PTime e fun a => table (C a) (x a) (v a) := by
  unfold table
  ptime

theorem listed_node (hC : PTime e C) (hι : Listed e ι) : Listed e fun a => Node (C a) := by
  have := (ptime_outWire (C := fun a => (C a).2) (PTree.snd hC)).listed
  ptime

@[ptime] theorem ptime_node (hC : PTime e C) (hι : Listed e ι) (names : Listed e fun a => Str (w a)) (hj : PTime e j) :
    PTime e fun a => node (C a) (j a) :=
  PTime.getD (listed_node hC hι) (hj.num (pbound_two_pow names)) (by ptime)

@[ptime] theorem ptime_wiring (hC : PTime e C) (hι : Listed e ι) (names : Listed e fun a => Str (w a)) (hj : PTime e j) :
    PTime e fun a => wiring (C a) (j a) := by
  have := listed_node hC hι
  have := ptime_node hC hι names hj
  have := PTime.of_listed_fin hj.listed
  unfold wiring
  ptime

end PathHiding.Garbling
