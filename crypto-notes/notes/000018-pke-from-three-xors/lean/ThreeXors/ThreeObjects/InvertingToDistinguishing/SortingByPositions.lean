import ThreeXors.ThreeObjects.InvertingToDistinguishing.SortingByTags

/-! # Sorting by blocks and by one position

The two uses of the sorting lemma. The key of a one-way function stays list-unpredictable when the samples are sorted

* by the blocks of the key that their arguments read (Corollary 15.12, `sorting_by_blocks`), which the step from
  inverting to distinguishing needs, or
* by the position read by one argument on which the predicate depends (Corollary 15.11, `sorting_by_one_position`),
  which the labels of Section 16.1 need.

Such an argument exists because a constant function is easy to invert. -/

open scoped Classical

set_option synthInstance.maxSize 4096
namespace AnyPredicate
open Pke KeySearch

/-! ## Sorting by blocks -/

/-- A position in the long key is a position within a block, followed by the name of the block. -/
theorem append_left_right_eq {u j : ℕ} (z : V (u + j)) : Fin.append (left z) (right z) = z := Fin.append_castAdd_natAdd

/-- So the long key is a family of 2^j blocks, each a key of 2^u bits. -/
def blocksOfLongKey (u j : ℕ) : Key (u + j) ≃ (V j → Key u) where
  toFun x h v := x (Fin.append v h)
  invFun blocks z := blocks (right z) (left z)
  left_inv x := by simp only [append_left_right_eq]
  right_inv blocks := by simp

/-- A hyperedge for the long key consists of a pattern, which says for each argument which block it reads, and the
positions within these blocks. -/
def patternAndPositions (u j k : ℕ) : Hyperedge (u + j) k ≃ (Fin k → V j) × Hyperedge u k where
  toFun a := (fun i => right (a i), fun i => left (a i))
  invFun p i := Fin.append (p.2 i) (p.1 i)
  left_inv a := by simp only [append_left_right_eq]
  right_inv p := by simp

/-- Corollary 15.12. The tag of a hyperedge is its pattern, and one sample for every pattern makes a sheet. -/
theorem sorting_by_blocks : SortingByBlocks := by
  refine ⟨11, fun u j k G B M s τ P hu hk hj hM enough largeGroups oneWay => ?_⟩
  have free : IsProj (patternAndPositions u j k) := by
    dsimp only [patternAndPositions, Equiv.coe_fn_mk]
    fun_prop
  have patterns : Fintype.card (Fin k → V j) = 2 ^ (j * k) := by simp [pow_mul]
  have sorted := sorting_by_tags _ free (by simp [mul_add, add_comm]) patterns (Nat.pow_le_pow_right two_pos hj)
    hu hk hM enough largeGroups oneWay
  -- It remains to collect the samples of each group into a sheet, and to cut the key into its blocks.
  let sheets : ((Fin k → V j) × Fin G → Hyperedge u k) ≃ (Fin G → SheetOf (V j) (V u) k) :=
    (Equiv.curry ..).trans (Equiv.piComm _)
  have joinBlocks : IsProj (blocksOfLongKey u j).symm := by
    dsimp only [blocksOfLongKey, Equiv.coe_fn_symm_mk]
    fun_prop
  exact list_unpredictable_transfer sorted _ (fun w => (fun g t => w.1 (t, g), fun g t => w.2 (t, g))) _
    (law_bijective (sheets.prodCongr (blocksOfLongKey u j)).bijective) (by fun_prop) joinBlocks
    (fun _ => rfl) fun ω => Equiv.symm_apply_apply _ ω.2

/-! ## Sorting by one position -/

/-- A predicate is constant if changing a single argument never changes its value. -/
theorem constant_of_no_argument_matters {k : ℕ} (P : V k → F2)
    (h : ∀ (i : Fin k) (w : V k), (P fun a => if a = i then 0 else w a) = P fun a => if a = i then 1 else w a)
    (w : V k) : P w = P 0 := by
  have clearOne (i : Fin k) (w : V k) : P (Function.update w i 0) = P w := by
    have same : P (Function.update w i 0) = P (Function.update w i 1) := by
      simpa only [← Function.update_apply] using h i w
    obtain bit | bit := F2.eq_zero_or_one (w i)
    · rw [← bit, Function.update_eq_self]
    · rw [same, ← bit, Function.update_eq_self]
  -- Clear the arguments one after the other.
  have clearAll (S : Finset (Fin k)) : P (S.piecewise 0 w) = P w := by
    induction S using Finset.induction with
    | empty => rw [Finset.piecewise_empty]
    | insert i S _ ih => rw [Finset.piecewise_insert, Pi.zero_apply, clearOne, ih]
  simpa using (clearAll Finset.univ).symm

/-- A form of Lemma 15.4(e). A one-way predicate takes different values at two strings that differ in one argument only.
Otherwise it would be constant, and every key would be a preimage. -/
theorem argument_matters_of_one_way {u k M S : ℕ} {P : V k → F2} (inv : Inv P u M S) :
    ∃ (i : Fin k) (w : V k), (P fun a => if a = i then 0 else w a) ≠ P fun a => if a = i then 1 else w a := by
  by_contra! noneMatters
  have constant (x : Key u) (A : Fin M → Hyperedge u k) : labs P x A = fun _ => P 0 :=
    funext fun _ => constant_of_no_argument_matters P noneMatters _
  have zeroKeyRarelyFits := inv (fun _ => 0) (IsProj.const _).hasCirc
  norm_num [constant, Law.pr_eq] at zeroKeyRarelyFits

/-- Corollary 15.11. The tag of a hyperedge is its position in an argument on which the predicate depends, and the body
consists of the other positions. -/
theorem sorting_by_one_position : SortingByOnePosition := by
  refine ⟨11, fun u k G B M s τ P hu hk hM enough largeGroups oneWay => ?_⟩
  obtain ⟨i, w, matters⟩ := argument_matters_of_one_way oneWay
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 i.pos
  -- The predicate Q takes argument i of P last.
  refine ⟨k, k.le_succ, fun others b => P (i.insertNth b others), i.removeNth w, ?sensitive, ?hidden⟩
  case sensitive => simpa only [Fin.insertNth_removeNth, ← Function.update_apply] using matters
  case hidden =>
    let split : Hyperedge u (k + 1) ≃ V u × Hyperedge u k := (i.insertNthEquiv fun _ => V u).symm
    have free : IsProj split :=
      show IsProj fun a : Hyperedge u (k + 1) => (a i, fun l => a (i.succAbove l)) by fun_prop
    have output (x : Key u) (a : V u × Hyperedge u k) :
        edgeOutput P x (split.symm a) = P (i.insertNth (x a.1) fun l => x (a.2 l)) :=
      congrArg P (funext (i.succAboveCases (by simp [split]) (by simp [split])))
    have sorted := sorting_by_tags split free (by simp [add_mul, add_comm]) (n := 2 ^ u) (by simp)
      (Nat.pow_le_pow_right two_pos hu) hu hk hM enough largeGroups oneWay
    simp only [output] at sorted
    exact sorted

end AnyPredicate
