import MerklePuzzles.Cost.Arrays
import MerklePuzzles.Definitions.Construction.Numbering

/-!
# Mathematical objects as arrays

Numbers, tuples and tables are laid out in arrays.
-/

noncomputable section
namespace MerklePuzzles
open Words

/-! ## Numbering a finite type -/

section
variable {I J : Type} [Numbered I] [Numbered J]

instance : Numbered Unit := ⟨1, finOneEquiv.symm⟩
instance : Numbered Bool := ⟨2, finTwoEquiv.symm⟩

@[simp] theorem number_zmod : ∀ {q : ℕ} [NeZero q] (z : ZMod q), (number z).val = z.val
  | _ + 1, _, _ => rfl

@[simp] theorem number_symm_zmod {q : ℕ} [NeZero q] (i : Fin (count (ZMod q))) : number.symm i = (i.val : ZMod q) := by
  rw [← ZMod.natCast_zmod_val (number.symm i), ← number_zmod, Equiv.apply_symm_apply]

/-- The number of a vector has its entries as digits. -/
theorem number_table (f : I → J) :
    (number f).val = ∑ i : Fin (count I), (number (f (number.symm i))).val * count J ^ i.val := rfl

/-- The last `k` digits of `v` in base `b`. -/
theorem sum_digits (b k v : ℕ) : ∑ i : Fin k, v / b ^ (i : ℕ) % b * b ^ (i : ℕ) = v % b ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ, ← ih, Nat.mul_comm (b ^ k)]; rfl

theorem card_eq_count (J : Type) [Numbered J] [Fintype J] : Fintype.card J = count J :=
  (Fintype.card_congr number).trans (Fintype.card_fin _)

theorem natCard_eq_count (J : Type) [Numbered J] : Nat.card J = count J := Nat.card_eq_of_equiv_fin number

end

/-! ## Layouts -/

/-- How an element is laid out in an array. The parts of a pair, and the entries of a table, are interleaved. So a
layout does not depend on how long the parts are. -/
class Stored (X : Type) where
  word : X → Words

export Stored (word)

section
variable {I J X Y : Type} [Numbered I] [Numbered J] [Stored X] [Stored Y]

instance : Stored ℕ := ⟨single⟩
instance : Stored Unit := ⟨fun _ => single 0⟩
open Classical in
instance : Stored Prop := ⟨fun p => single (if p then 1 else 0)⟩
instance : Stored Bool := ⟨fun b => single b.toNat⟩
instance {m : ℕ} : Stored (Fin m) := ⟨fun i => single i⟩
instance {q : ℕ} : Stored (ZMod q) := ⟨fun z => single z.val⟩
instance {p : X → Prop} : Stored {x // p x} := ⟨fun x => word x.val⟩
instance : Stored (X × Y) := ⟨fun p => interleave (word p.1) (word p.2)⟩
instance : Stored ℤ := ⟨fun z => word (z.toNat, (-z).toNat)⟩
instance : Stored (Option X) := ⟨fun o => interleave (word o.isSome) (o.elim (single 0) word)⟩
instance : Stored (J → X) :=
  ⟨fun f k => if h : 0 < count J then word (f (number.symm ⟨k % count J, Nat.mod_lt k h⟩)) (k / count J) else 0⟩
instance : Stored (Matrix I J X) := ⟨fun A => word fun i j => A i j⟩

theorem word_table (f : J → X) (k : ℕ) :
    word f k = if h : 0 < count J then word (f (number.symm ⟨k % count J, Nat.mod_lt k h⟩)) (k / count J) else 0 := rfl

theorem word_entry (f : J → X) (j : J) (k : ℕ) : word f (k * count J + number j) = word (f j) k := by
  have pos := (number j).pos
  have div : (k * count J + number j) / count J = k := by
    rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt (number j).2, Nat.add_zero]
  have mod : (k * count J + number j) % count J = number j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (number j).2]
  simp only [word_table, dite_eq_left pos, div, mod, Fin.eta, Equiv.symm_apply_apply]

theorem word_array (m : ℕ) (x : Words) : (word fun i : Fin m => x i) = take m x := by
  funext k
  show (if _ : 0 < m then if k / m = 0 then x (k % m) else 0 else 0) = if k < m then x k else 0
  by_cases lt : k < m
  · simp [lt, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, show 0 < m by omega]
  · by_cases pos : 0 < m
    · simp [lt, pos, pos.ne']
    · simp [lt, pos]

end

end MerklePuzzles
