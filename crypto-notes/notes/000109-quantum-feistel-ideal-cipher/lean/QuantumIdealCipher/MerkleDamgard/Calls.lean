import QuantumIdealCipher.MerkleDamgard.OneCell
import QuantumIdealCipher.Gates.UniversalSimulators

/-! # The simulator of the iteration, on small tables

After `j` calls each of its two tables has at most `j` entries. On these states a call fetches two hashes, changes the
format, queries one cell, changes the format back, and erases the hashes. -/

noncomputable section
namespace QuantumIdealCipher.MerkleDamgard
open Matrix Shared.Quantum Complexity
open QuantumSponge (Setting Reading)
open scoped Kronecker
set_option synthInstance.maxSize 4096
attribute [local irreducible] found
variable (ℓ o c size : ℕ)

/-- The inner parts of the messages, and the private copy of the primitive. -/
abbrev Tables : Type := Sparse (Word ℓ) (Word c) size × Sparse (Word (o + c + 1)) (Word (o + c)) size

/-- The query, the response and the tables. -/
abbrev State : Type := (Word (o + c + 1) × Word (o + c)) × Tables ℓ o c size

/-- A state with the two hashes that have been fetched. -/
abbrev Fetched : Type := (State ℓ o c size × Word o) × Word o

/-- What lies behind the active cell: the query, the node that was found, the tables and the two hashes. -/
abbrev Behind : Type := (Word (o + c + 1) × Option (Option (Word ℓ)) × Tables ℓ o c size) × Word o × Word o

variable {ℓ o c size} {room : ℕ}

/-! ## The change of format -/

def raw (x : State ℓ o c size) : Raw ℓ o c := (x.1, x.2.1.1, x.2.2.1)

/-- Brings the active cell to the front. If `adds` is set, the second hash is added to the response. -/
def split (room : ℕ) (adds : Bool) (x : Fetched ℓ o c size) : Front o c × Behind ℓ o c room :=
  let v := back x.1.2 (raw x.1.1)
  (front x.1.2 (if adds then x.2 else 0) (raw x.1.1), (v.1, v.2.1, clip room v.2.2.1, clip room v.2.2.2), x.1.2, x.2)

def joined (adds : Bool) : Front o c × Behind ℓ o c room → Raw ℓ o c
  | (u, (z, node, g, D), hash, next) => rejoin hash (if adds then next else 0) u (z, node, g.1, D.1)

def unsplit (size : ℕ) (adds : Bool) (y : Front o c × Behind ℓ o c room) : Fetched ℓ o c size :=
  let x := joined adds y
  (((x.1, clip size x.2.1, clip size x.2.2), y.2.2.1), y.2.2.2)

section
variable (le : size ≤ room) (adds : Bool) (x : Fetched ℓ o c size)
include le

theorem joined_split (adds' : Bool) (u : Front o c) :
    joined adds' (u, (split room adds x).2) = rejoin x.1.2 (if adds' then x.2 else 0) u (back x.1.2 (raw x.1.1)) := by
  obtain ⟨⟨⟨_, g, D⟩, _⟩, _⟩ := x
  exact congrArg₂ (fun g D => rejoin _ _ u (_, _, g, D))
    (val_clip (card_setAt_none.trans (g.2.1.trans le)) (isTable_setAt g.2.2))
    (val_clip (card_setAt_none.trans (D.2.1.trans le)) (isTable_setAt D.2.2))

theorem joined_split_self : joined adds (split room adds x) = raw x.1.1 :=
  (joined_split le adds x adds _).trans (rejoin_front (x := raw x.1.1) x.1.1.2.1.2.2 x.1.1.2.2.2.2)

theorem unsplit_split : unsplit size adds (split room adds x) = x := by
  simp only [unsplit, joined_split_self le, raw, clip_val]
  rfl

end

/-! ## One call -/

variable (ℓ o c room) in
def onFront : Op (Front o c × Behind ℓ o c room) := frontQuery o c ⊗ₖ 1

theorem behind_eq {y x : Front o c × Behind ℓ o c room} (nonzero : onFront ℓ o c room y x ≠ 0) : y.2 = x.2 :=
  by_contra fun other => (mul_ne_zero_iff.1 nonzero).2 (one_apply_ne other)

/-- After the query the format can be changed back, to tables with one more entry. -/
theorem exists_split {y} {x : Fetched ℓ o c size} (nonzero : onFront ℓ o c (size + 1) y (split _ true x) ≠ 0) :
    ∃ x' : State ℓ o c (size + 1), split (size + 1) false ((x', x.1.2), x.2) = y := by
  have grows {K A : Type} [DecidableEq K] [DecidableEq A] (E : Sparse K A size) (key key' cell) :
      (setAt (setAt E.1 key none) key' cell).card ≤ size + 1 ∧ IsTable (setAt (setAt E.1 key none) key' cell) :=
    ⟨card_setAt.trans (Nat.succ_le_succ (card_setAt_none.trans E.2.1)), isTable_setAt (isTable_setAt E.2.2)⟩
  obtain ⟨x', same⟩ : ∃ x' : State ℓ o c (size + 1), raw x' = rejoin x.1.2 0 y.1 (back x.1.2 (raw x.1.1)) :=
    ⟨(_, ⟨_, grows x.1.1.2.1 ..⟩, ⟨_, grows x.1.1.2.2 ..⟩), rfl⟩
  obtain ⟨inFront, inBack⟩ := front_rejoin (x := raw x.1.1) x.1.1.2.1.2.2 x.1.1.2.2.2.2 (mul_ne_zero_iff.1 nonzero).1
  rw [← same] at inFront inBack
  refine ⟨x', Prod.ext inFront ?_⟩
  simp only [behind_eq nonzero, split, inBack]

/-- The first message whose hash a call needs. -/
def parentOf (x : State ℓ o c size) : Word ℓ := (found x.1.1 x.2.1.1).join.getD 0

/-- The second message whose hash a call needs. -/
def childOf (x : State ℓ o c size) : Word ℓ := child x.1.1 (found x.1.1 x.2.1.1).join

/-- A call does not change these two messages, so their hashes can be erased. -/
theorem messages_eq {x' : Fetched ℓ o c (size + 1)} {x : Fetched ℓ o c size}
    (nonzero : onFront ℓ o c room (split room false x') (split room true x) ≠ 0) :
    parentOf x'.1.1 = parentOf x.1.1 ∧ childOf x'.1.1 = childOf x.1.1 := by
  have query : x'.1.1.1.1 = x.1.1.1.1 := (congrArg (·.1.1) (behind_eq nonzero) :)
  have node : found x'.1.1.1.1 x'.1.1.2.1.1 = found x.1.1.1.1 x.1.1.2.1.1 := (congrArg (·.1.2.1) (behind_eq nonzero) :)
  rw [parentOf, childOf, node, query]
  exact ⟨rfl, rfl⟩

abbrev fetch (H : Word ℓ → Word o) (x : State ℓ o c size) : Fetched ℓ o c size := ((x, H (parentOf x)), H (childOf x))

variable (c size) in
/-- A call, on tables with at most `size` entries. -/
def call (H : Word ℓ → Word o) : Matrix (State ℓ o c (size + 1)) (State ℓ o c size) ℂ :=
  (onFront ℓ o c (size + 1)).submatrix (fun x => split _ false (fetch H x)) fun x => split _ true (fetch H x)

theorem onFront_mul_split (H : Word ℓ → Word o) :
    onFront ℓ o c (size + 1) * basisMap (fun x : State ℓ o c size => split (size + 1) true (fetch H x)) =
      basisMap (fun x => split (size + 1) false (fetch H x)) * call c size H := by
  refine mul_basisMap_eq (fun x x' same => ?_) (fun _ _ => rfl) fun y x nonzero => ?_
  · simpa only [unsplit_split le_rfl] using congrArg (fun y => (unsplit (size + 1) false y).1.1) same
  · obtain ⟨x', rfl⟩ := exists_split nonzero
    obtain ⟨parent, child⟩ := messages_eq nonzero
    exact ⟨x', congrArg₂ (fun a b => split _ false ((x', H a), H b)) parent child⟩

/-! ## The simulator -/

variable (f : (setting ℓ o c).paths → Word (o + c))

theorem query_mul_spread :
    Reading.query ((setting ℓ o c).reading id f) * basisMap (fun x : State ℓ o c size => spread (raw x)) =
      basisMap (fun x : State ℓ o c (size + 1) => spread (raw x)) * call c size (hashOf f) := by
  have through := congrArg (basisMap (fun y : Front o c × Behind ℓ o c (size + 1) => spread (joined false y)) * ·)
    (onFront_mul_split (c := c) (size := size) (hashOf f))
  simp only [← Matrix.mul_assoc, basisMap_mul_basisMap, Function.comp_def, joined_split_self le_rfl] at through
  rw [← through, mul_basisMap, mul_basisMap]
  ext y x
  refine (call_apply (x := raw x) x.2.1.2.2 x.2.2.2.2 rfl rfl y).trans ?_
  rw [submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Front o c)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_eq_single (split (size + 1) true (fetch (hashOf f) x)).2
    fun v other => mul_eq_zero_of_right _ (not_not.1 (mt behind_eq other)), basisMap_apply, joined_split size.le_succ,
    ite_mul, one_mul, zero_mul]
  exact if_congr .rfl ((mul_one _).symm.trans (congrArg _ (one_apply_eq _).symm)) rfl

/-- The simulator of the sponge paper (note 000094). -/
@[reducible] def simulator : StatefulOracle (Word (o + c + 1) × Word (o + c)) where
  Memory := (setting ℓ o c).Memory
  start := ket (fun _ => none, ∅)
  call _ := Reading.query ((setting ℓ o c).reading id f)

/-- Small tables in the memory of that simulator. -/
def memoryOf (T : Tables ℓ o c size) : (setting ℓ o c).Memory := (cells o T.1.1, T.2.1)

theorem memoryOf_injective : Function.Injective (memoryOf (ℓ := ℓ) (o := o) (c := c) (size := size)) := by
  rintro ⟨g, D⟩ ⟨g', D'⟩ same
  obtain ⟨sameCells, sameCopy⟩ := Prod.mk.inj same
  refine Prod.ext (Subtype.ext (Finset.ext fun ⟨w, a⟩ => ?_)) (Subtype.ext sameCopy)
  have cell : lookup g.1 w = lookup g'.1 w := by
    simpa only [cells, ofNumeral_numeral] using congrFun sameCells ⟨_, numeral_mem w⟩
  rw [← lookup_eq_some g.2.2, cell, lookup_eq_some g'.2.2]

theorem memoryOf_empty : memoryOf ((clip 0 ∅, clip 0 ∅) : Tables ℓ o c 0) = (fun _ => none, ∅) := by
  have empty (w : Word ℓ) : lookup (∅ : Finset (Word ℓ × Word c)) w = none :=
    Option.eq_none_iff_forall_ne_some.2 fun _ full => by simpa using (lookup_eq_some (by simp [IsTable])).1 full
  simp only [memoryOf, clip, ite_self]
  exact congrArg (·, _) (funext fun _ => empty _)

/-- That simulator keeps small tables, and its calls are our calls. -/
theorem simulator_keeps (q : ℕ) : Growth.Keeps (M := Tables ℓ o c) (G := fun _ => Unit) (fun j _ => call c j (hashOf f))
    (clip 0 ∅, clip 0 ∅) (simulator f) q fun _ _ => basisMap memoryOf := by
  have noJunk (j) : Subsingleton (Growth.Past (fun _ => Unit) j) := by
    induction j with
    | zero => exact inferInstanceAs (Subsingleton Unit)
    | succ j _ => exact inferInstanceAs (Subsingleton (Unit × _))
  refine ⟨fun j _ => ?_, fun x => ?_, fun j _ _ => ?_⟩
  · exact isIsometry_basisMap (f := fun p : Tables ℓ o c j × Growth.Past (fun _ => Unit) j => memoryOf p.1)
      fun _ _ same => Prod.ext (memoryOf_injective same) (Subsingleton.elim _ _)
  · simp only [basisMap_apply, memoryOf_empty, ket_apply]
  · rw [Fintype.sum_unique, beside_basisMap, beside_basisMap]
    exact query_mul_spread f

end QuantumIdealCipher.MerkleDamgard
