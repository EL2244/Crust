import Mathlib
import Nechiporuk.Permanent.Independence
import Shared.Complexity.Circuit.Bridge

/-!
# The circuit that selects the minors (Step 1 of the proof of Theorem 9.2)

From O(c) bits, a circuit with O(c 2^c) gates computes a column of the detecting matrix, shifts it, and puts out the sets
I(u, v) and I(u, v) + δ.
-/

noncomputable section

namespace Nechiporuk.Permanent

open Finset Complexity Detecting

/-! ## Three standard circuits -/

private theorem hasCirc_wire {α β : Type} [Bits α] [Bits β] {f : α → β} (h : IsProj f := by fun_prop) :
    HasCirc f 0 := h.hasCirc

private theorem hasCirc_parity {α ι : Type} [Bits α] {f : ι → α → Bool} {s : ℕ} (h : ∀ i, HasCirc (f i) s) (I : Finset ι) :
    HasCirc (fun x => decide (Odd #{i ∈ I | f i x})) (#I * (s + 1)) := by
  induction I using Finset.cons_induction with
  | empty => simpa using hasCirc_wire (f := fun _ : α => false)
  | cons i I _ ih =>
    refine ((ih.boolOp xor (h i)).mono (by rw [card_cons, Nat.succ_mul]; rfl)).congr fun x => ?_
    cases hi : f i x <;> simp [filter_cons, hi, Nat.odd_add_one, -Nat.not_odd_iff_even]

/-- All the conjunctions of a bit of one vector and a bit of another. -/
private theorem hasCirc_outer {ι κ : Type} [Fintype ι] [Fintype κ] :
    HasCirc (fun (x : (ι → Bool) × (κ → Bool)) (i : ι × κ) => x.1 i.1 && x.2 i.2) (Fintype.card (ι × κ) * 1) :=
  .pi_const fun _ => .boolOp (s := 0) (t := 0) and hasCirc_wire hasCirc_wire

/-- A shift by a number of `k` bits is made by `k` conditional shifts by powers of two. -/
private theorem hasCirc_shift {G : Type} [CommRing G] [Fintype G] (k : ℕ) (unit : G) :
    HasCirc (fun (x : (Fin k → Bool) × (G → Bool)) a => x.2 (a - Nat.ofBits x.1 * unit)) (k * (3 * Fintype.card G)) := by
  induction k generalizing unit with
  | zero => simpa using hasCirc_wire (f := fun x : (Fin 0 → Bool) × (G → Bool) => x.2)
  | succ k ih =>
    have first := HasCirc.ifThenElse (p := fun x : (Fin (k + 1) → Bool) × (G → Bool) => x.1 0)
      (f := fun x a => x.2 (a - unit)) (g := fun x => x.2) ((hasCirc_wire (f := fun x => x.1 0)).congr (by simp))
      hasCirc_wire hasCirc_wire
    refine (((ih (2 * unit)).comp ((hasCirc_wire (f := fun x i => x.1 i.succ)).prodMk first)).mono ?_).congr fun x => ?_
    · simp [len_fun, Nat.succ_mul]
    · funext a
      cases h : x.1 0 <;> simp [Nat.ofBits_succ, h, Function.comp_def] <;> congr 1 <;> ring

/-! ## The selecting circuit -/

/-- The inputs. The first three kinds describe a column `u` of the detecting matrix: the half of the rows in which it
lives, the bits of which it takes the conjunction, and those of which it takes the parity. Then come `v`, the translate of
`v` by δ₁, and the binary digits of δ₂. -/
inductive Input (c : ℕ)
  | half
  | conjunction (j : Fin c)
  | parity (j : Fin c)
  | word (j : Fin c)
  | translate (j : Fin (2 * c))
  | digit (j : Fin c)
deriving DecidableEq, Fintype

variable {c : ℕ}

theorem card_input_le (c : ℕ) : Fintype.card (Input c) ≤ 6 * c + 1 := by
  refine (Fintype.card_le_of_surjective (Sum.elim (fun _ : Unit => Input.half) <| Sum.elim .conjunction <|
    Sum.elim .parity <| Sum.elim .word <| Sum.elim .translate .digit) fun i => by cases i <;> simp).trans ?_
  simp
  omega

/-- The column that the inputs describe. -/
private def column (y : Input c → Bool) (r : Row c) : Bool :=
  y .half == r.2 && decide (∀ j, !y (.conjunction j) || r.1 j) && decide (Odd #{j | y (.parity j) && r.1 j})

/-- A vector indexed by the rows, written out by their numbers and padded with zeros. -/
private def padded (z : Row c → Bool) (n : ZMod (4 * 2 ^ c)) : Bool :=
  if h : n.val < Fintype.card (Row c) then z ((Fintype.equivFin _).symm ⟨_, h⟩) else false

private theorem padded_iff {z : Row c → Bool} {n : ZMod (4 * 2 ^ c)} : padded z n ↔ ∃ r, z r ∧ rowNumber r = n := by
  unfold padded
  constructor
  · intro h
    split_ifs at h
    exact ⟨_, h, by simp [rowNumber]⟩
  · rintro ⟨r, h, rfl⟩
    have room : Fintype.card (Row c) ≤ 4 * 2 ^ c := by simp; omega
    simp only [ZMod.val_natCast, rowNumber, Nat.mod_eq_of_lt ((Fin.is_lt _).trans_le room), Fin.is_lt, dite_true, Fin.eta,
      Equiv.symm_apply_apply, h]

/-- The rows and columns that the inputs select. -/
def selector (y : Input c → Bool) : Left c ⊕ Right c → Bool :=
  Sum.elim (fun a => y (.word a.1) && column y a.2)
    fun b => y (.translate b.1) && padded (column y) (b.2 - Nat.ofBits fun j => y (.digit j))

/-- **Step 1: the circuit is small.** -/
theorem selector_small (hc : 1 ≤ c) : MapInSize .binary (selector (c := c)) (50 * (c * 2 ^ c)) := by
  have gate (op : Bool → Bool) (i : Input c) : HasCirc (fun y : Input c → Bool => op (y i)) 1 :=
    HasCirc.boolOp (fun a _ => op a) (hasCirc_wire (f := fun y : Input c → Bool => y i)) (hasCirc_wire (f := fun _ => false))
  have columns : HasCirc (column (c := c)) _ := .pi_const fun r =>
    ((gate (· == r.2) .half).boolOp and (.decideForall fun j => gate (!· || r.1 j) (.conjunction j))).boolOp and
      (hasCirc_parity (fun j => gate (· && r.1 j) (.parity j)) univ)
  have padding : HasCirc (padded (c := c)) _ := .pi_const (s := 0) fun n => by
    unfold padded
    split_ifs <;> exact hasCirc_wire
  have shifted := (hasCirc_shift c 1).comp ((hasCirc_wire (f := fun y j => y (.digit j))).prodMk (padding.comp columns))
  have left := hasCirc_outer.comp ((hasCirc_wire (f := fun y j => y (.word j))).prodMk columns)
  have right := hasCirc_outer.comp ((hasCirc_wire (f := fun y j => y (.translate j))).prodMk shifted)
  refine (((hasCirc_iff_mapInSize.1 left).sumElim (hasCirc_iff_mapInSize.1 right)).mono ?_).congr (by simp [selector])
  have := Nat.mul_le_mul_right (2 ^ c) hc
  simp [pow_succ]
  linarith

/-- **Step 1: the circuit can select each of the minors.** -/
theorem selector_selects (δ : Shift c) (u : Column c) (v : Fin c → Bool) :
    ∃ y, {i | selector y i} = touched (entries δ u v) := by
  let y : Input c → Bool
    | .half => u.1 u.2
    | .conjunction j => u.1 j = u.1 u.2 ∧ u.2 < j
    | .parity j => u.1 j = u.1 u.2 ∧ j ≤ u.2
    | .word j => v j
    | .translate j' => ∃ j, v j ∧ j + δ.1.val = j'
    | .digit j => δ.2.val.testBit j
  have described (r : Row c) : column y r = entry r u := by
    by_cases h : u.1 u.2 = r.2
    · simp [column, entry, y, h, and_assoc, or_iff_not_imp_left]
    · simp [column, entry, y, h]
  have digits : (Nat.ofBits fun j => y (.digit j)) = δ.2 := (Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt δ.2.2)
  refine ⟨y, Set.ext ?_⟩
  rintro (a | b)
  · simp [selector, touched, entries, described, -Prod.exists, show y (.word a.1) = v a.1 from rfl]
  · simp only [Set.mem_ofPred_eq, selector, Sum.elim_inr, Bool.and_eq_true, padded_iff, described, digits,
      eq_sub_iff_add_eq, ← Nat.cast_add]
    constructor
    · rintro ⟨translate, r, one, second⟩
      obtain ⟨j, bit, first⟩ := of_decide_eq_true translate
      exact ⟨.inl (j, r), bit, one, Prod.ext (Fin.ext first) second⟩
    · rintro ⟨a | _, linked⟩
      · obtain ⟨bit, one, rfl : move δ a = b⟩ := linked
        exact ⟨decide_eq_true ⟨a.1, bit, rfl⟩, a.2, one, rfl⟩
      · exact linked.elim

end Nechiporuk.Permanent
