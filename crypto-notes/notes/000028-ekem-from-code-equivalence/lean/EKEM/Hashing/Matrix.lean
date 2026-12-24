import EKEM.Hashing.Symbols
import EKEM.Background.Parameters

/-! # From symbols to a first code

An admissible matrix with a pad is the same as a list of 43 983 655 symbols. -/

noncomputable section
namespace EKEM
open Finset

/-- An entry of the matrix or of the pad. -/
abbrev Entry : Type := (Fin R × Fin R) ⊕ Fin R

def entryOf (M : FirstCode) : Entry → F := Sum.elim (fun p => M.1 p.1 p.2) M.2

/-- The entries that are read, in order. -/
def freeEntries : List Entry :=
  (List.finRange (half + w)).flatMap
    (fun i => ({j | i.castAdd w < j} : Finset (Fin R)).sort.map fun j => .inl (i.castAdd w, j)) ++ .ofFn .inr

theorem matrixSymbols_eq (M : FirstCode) : matrixSymbols M = freeEntries.map (entryOf M) := by
  simp only [freeEntries, List.map_append, List.map_flatMap, List.map_map, List.map_ofFn]
  rfl

theorem inr_mem_freeEntries (i : Fin R) : .inr i ∈ freeEntries := by simp [freeEntries]

theorem inl_mem_freeEntries {i j : Fin R} : .inl (i, j) ∈ freeEntries ↔ i.val < half + w ∧ i < j := by
  simp only [freeEntries, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map, mem_sort, mem_filter,
    mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, List.mem_ofFn, reduceCtorEq, exists_false, or_false]
  exact ⟨by rintro ⟨a, b, h, rfl, rfl⟩; exact ⟨a.2, h⟩, fun h => ⟨⟨i, h.1⟩, j, h.2, rfl, rfl⟩⟩

theorem nodup_freeEntries : freeEntries.Nodup := by
  refine List.nodup_append.2 ⟨List.pairwise_flatMap.2 ⟨fun i _ => ?_, (List.nodup_finRange _).imp ?_⟩,
    List.nodup_ofFn.2 Sum.inr_injective, by grind⟩
  · exact List.Nodup.map (fun _ _ h => by simpa using h) (sort_nodup ..)
  · simp only [List.forall_mem_map]
    exact fun ne _ _ _ _ h => ne (Fin.castAdd_inj.1 (congrArg Prod.fst (Sum.inl_injective h)))

theorem length_freeEntries : freeEntries.length = 43983655 := by
  have row (i : Fin R) : #{j | i < j} = R - 1 - i := by
    rw [← Fin.card_Ioi]
    exact congrArg _ (by ext; simp)
  have sum (k : ℕ) (hk : k < R) : 2 * ∑ i ∈ range k, (R - 1 - i) + k * (k + 1) = 2 * (k * R) := by
    induction k with
    | zero => simp
    | succ k ih => have := ih (by omega); rw [sum_range_succ]; grind
  have total := sum (half + w) (by simp [R, w_eq])
  simp only [freeEntries, List.length_append, List.length_flatMap, List.length_map, length_sort, row, List.length_ofFn,
    ← Fin.sum_univ_def, Fin.val_castAdd]
  rw [← sum_range fun i => R - 1 - i]
  generalize ∑ i ∈ range (half + w), (R - 1 - i) = S at total
  rw [R_eq] at total ⊢
  rw [half_eq, w_eq] at total
  omega

variable {M M' : FirstCode} {T T' : Matrix (Fin R) (Fin R) F} {s : ℕ → Bool}

theorem Admissible.add (h : Admissible T) (h' : Admissible T') : Admissible (T + T') :=
  ⟨by rw [Matrix.transpose_add, h.1, h'.1, neg_add], fun i j => by rw [Matrix.add_apply, h.2, h'.2, add_zero]⟩

theorem Admissible.neg (h : Admissible T) : Admissible (-T) :=
  ⟨by rw [Matrix.transpose_neg, h.1], fun i j => by rw [Matrix.neg_apply, h.2, neg_zero]⟩

theorem eq_of_matrixSymbols (hM : Admissible M.1) (hM' : Admissible M'.1) (h : matrixSymbols M = matrixSymbols M') :
    M = M' := by
  simp only [matrixSymbols_eq, List.map_inj_left] at h
  have skew {T} (hT : Admissible T) (i j) : T j i = -T i j := congrFun (congrFun hT.1 i) j
  have corner {T} (hT : Admissible T) (i j : Fin R) (hi : ¬ i.val < half + w) (lt : i < j) : T i j = 0 := by
    convert hT.2 ⟨i - (half + w), by grind⟩ ⟨j - (half + w), by grind⟩ <;> ext <;> grind
  have upper (i j : Fin R) (lt : i < j) : M.1 i j = M'.1 i j := by
    by_cases hi : i.val < half + w
    exacts [h _ (inl_mem_freeEntries.2 ⟨hi, lt⟩), (corner hM i j hi lt).trans (corner hM' i j hi lt).symm]
  refine Prod.ext (Matrix.ext fun i j => ?_) (funext fun i => h _ (inr_mem_freeEntries i))
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact upper i j lt
  · have zero : ∀ x : F, x = -x → x = 0 := by decide
    rw [zero _ (skew hM i i), zero _ (skew hM' i i)]
  · rw [skew hM, upper j i lt, ← skew hM']

theorem exists_matrixSymbols (v : Entry → F) : ∃ M :
    FirstCode, Admissible M.1 ∧ matrixSymbols M = freeEntries.map v := by
  let upper (i j : Fin R) := if i.val < half + w ∧ i < j then v (.inl (i, j)) else 0
  refine ⟨(.of fun i j => upper i j - upper j i, v ∘ .inr), ⟨by ext; simp, fun i j => by simp [upper]⟩, ?_⟩
  rw [matrixSymbols_eq, List.map_inj_left]
  rintro (⟨i, j⟩ | i) h
  · have h := inl_mem_freeEntries.1 h
    simp [entryOf, upper, h, h.2.not_gt]
  · rfl

theorem length_matrixSymbols (M : FirstCode) : (matrixSymbols M).length = freeEntries.length := by
  rw [matrixSymbols_eq, List.length_map]

theorem readMatrix_eq_some : readMatrix s = some M ↔ Admissible M.1 ∧ matrixSymbols M <+: readSymbols s := by
  change solution (fun M : FirstCode => Admissible M.1 ∧ matrixSymbols M <+: readSymbols s) = _ ↔ _
  refine ⟨fun h => solution_spec (a := M) h, fun h => solution_eq_some h fun M' h' => eq_of_matrixSymbols h'.1 h.1 ?_⟩
  rw [List.prefix_iff_eq_take.1 h.2, List.prefix_iff_eq_take.1 h'.2, length_matrixSymbols, length_matrixSymbols]

theorem readMatrix_eq_none : readMatrix s = none ↔ 3 * accepted s samples < freeEntries.length := by
  rw [← length_symbolsUpTo, ← readSymbols_eq, Option.eq_none_iff_forall_ne_some, ← not_exists, ← not_le, not_iff_not]
  simp only [readMatrix_eq_some]
  refine ⟨fun ⟨M, h⟩ => length_matrixSymbols M ▸ h.2.length_le, fun h => ?_⟩
  classical
  let _ : BEq Entry := instBEqOfDecidableEq
  obtain ⟨M, hM, eq⟩ := exists_matrixSymbols fun e => (readSymbols s).getD (freeEntries.idxOf e) 0
  refine ⟨M, hM, eq ▸ List.prefix_iff_getElem.2 ⟨by simpa using h, fun k hk => ?_⟩⟩
  have hk : k < freeEntries.length := by simpa using hk
  simp [nodup_freeEntries.idxOf_getElem, hk.trans_le h]

theorem readMatrix_addSymbols (hM : Admissible M.1) (s : ℕ → Bool) :
    readMatrix (addSymbols (matrixSymbols M) s) = (readMatrix s).map (· + M) := by
  cases h : readMatrix s with
  | none => rwa [Option.map_none, readMatrix_eq_none, accepted_addSymbols, ← readMatrix_eq_none]
  | some M₀ =>
    obtain ⟨h₀, rest, eq⟩ := readMatrix_eq_some.1 h
    rw [Option.map_some, readMatrix_eq_some, readSymbols_addSymbols, ← eq, List.mapIdx_append]
    refine ⟨h₀.add hM, ?_⟩
    convert List.prefix_append _ _
    refine List.ext_getElem (by simp only [List.length_mapIdx, length_matrixSymbols]) fun k hk _ => ?_
    have add (e) : entryOf (M₀ + M) e = entryOf M₀ e + entryOf M e := by cases e <;> rfl
    rw [List.length_mapIdx, length_matrixSymbols] at hk
    simp [matrixSymbols_eq, add, hk]

end EKEM
