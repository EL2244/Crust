import EitherKEM.Background.RandomStrings
import EitherKEM.Hashing.Hiding
import EitherKEM.LWE.Domains
import Shared.Probability.Concentration.CountingEvents
/-!
# Programming the matrix (Section 11.2)

A test has to make the streams of domain 58 yield its own matrix. Fix the places of the numbers 8191. Unless the matrix
overflows, its entries are read from distinct places that hold other numbers. So the test draws uniform streams and
overwrites these places.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (bin bin_num num num_bin num_injective num_lt)
open OneInstance (Zq)

/-- Where the entries of a column come from, if there are enough spare numbers. -/
structure AreSources {n M : ℕ} (rejected : Finset (Fin M)) (source : Fin n → Fin M) : Prop where
  distinct : Injective source
  accepted : ∀ i, source i ∉ rejected
  column_eq : ∀ numbers : Fin M → ℕ, (∀ p, numbers p = 8191 ↔ p ∈ rejected) →
    ∀ i, column n (.ofFn numbers) i = numbers (source i)

theorem exists_sources {n M : ℕ} (rejected : Finset (Fin M)) (few : n + rejected.card ≤ M) :
    ∃ source : Fin n → Fin M, AreSources rejected source := by
  let own (i : Fin n) : Fin M := ⟨i, by omega⟩
  let spare := ((List.finRange M).drop n).filter (· ∉ rejected)
  let before (i : ℕ) := ((List.finRange M).take i).countP (· ∈ rejected)
  have grows (i : Fin n) (j : ℕ) (lt : i < j) (h : own i ∈ rejected) : before i < before j := by
    refine lt_of_lt_of_le ?_ (List.take_sublist_take_left (Nat.succ_le_of_lt lt)).countP_le
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.countP_append]
    exact Nat.lt_add_of_pos_right (by simp [show (⟨i, _⟩ : Fin M) ∈ rejected from h])
  have enough : before n ≤ spare.length := by
    have total : (List.finRange M).countP (· ∈ rejected) = rejected.card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
      exact congrArg _ (by ext; simp)
    rw [← List.take_append_drop n (List.finRange M), List.countP_append] at total
    have rest := List.length_eq_countP_add_countP (· ∈ rejected) (l := (List.finRange M).drop n)
    simp only [List.length_drop, List.length_finRange, decide_eq_true_eq] at rest
    simp only [before, spare, ← List.countP_eq_length_filter]
    omega
  have isSpare (p) (h : p ∈ spare) : n ≤ p.val ∧ p ∉ rejected := by
    obtain ⟨late, accepted⟩ := List.mem_filter.1 h
    obtain ⟨_, _, rfl⟩ := List.mem_drop_iff_getElem.1 late
    exact ⟨by simp, of_decide_eq_true accepted⟩
  have late (k) (h : k < spare.length) (i) : spare[k] ≠ own i := fun same =>
    absurd (isSpare _ (same ▸ List.getElem_mem h)).1 (not_le.2 i.2)
  refine ⟨fun i => if h : own i ∈ rejected then spare[before i]'((grows i n i.2 h).trans_le enough) else own i,
    fun i j same => ?_, fun i => ?_, fun numbers pattern i => ?_⟩
  · split_ifs at same with hi hj hj
    · have same := (((List.nodup_finRange M).sublist (List.drop_sublist ..)).filter _).getElem_inj_iff.1 same
      exact le_antisymm (not_lt.1 fun lt => (grows j i lt hj).ne' same) (not_lt.1 fun lt => (grows i j lt hi).ne same)
    · exact (late _ _ _ same).elim
    · exact (late _ _ _ same.symm).elim
    · exact Fin.ext (Fin.mk.inj same)
  · split_ifs with h
    exacts [(isSpare _ (List.getElem_mem _)).2, h]
  · have entry : (List.ofFn numbers).getD i 0 = numbers (own i) := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have spares : ((List.ofFn numbers).drop n).filter (· ≠ 8191) = spare.map numbers := by
      simp only [List.ofFn_eq_map, ← List.map_drop, List.filter_map, comp_def, ne_eq, pattern, spare]
    have count : ((List.ofFn numbers).take i).count 8191 = before i := by
      simp only [List.ofFn_eq_map, ← List.map_take, List.count_eq_countP, List.countP_map]
      exact List.countP_congr fun p _ => by simp [pattern]
    simp only [column, entry, spares, count, pattern]
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ (by simpa using (grows i n i.2 h).trans_le enough), List.getElem_map]
    · rfl

variable {L : Level}

/-! ## One column -/

/-- The numbers in the blocks of a column. -/
def numbersOf (T : Bits L.ColumnPosition) (p : Fin (68 * L.blocks)) : ℕ := num fun b => T (L.numberPosition (p, b))

def rejectedIn (T : Bits L.ColumnPosition) : Finset (Fin (68 * L.blocks)) := {p | numbersOf T p = 8191}

/-- The column has too few spare numbers. -/
def Overflows (T : Bits L.ColumnPosition) : Prop := 68 * L.blocks < L.n + (rejectedIn T).card

/-- Write the entries of `a` at the places from which a column with these rejected numbers is read. -/
def overwrite (rejected : Finset (Fin (68 * L.blocks))) (a : Fin L.n → Zq) (T : Bits L.ColumnPosition) :
    Bits L.ColumnPosition :=
  if h : ∃ source : Fin L.n → _, AreSources rejected source then
    extend (L.numberPosition ∘ Prod.map h.choose id) (pack a) T
  else T

/-- The new blocks give the column `a`. The same numbers are rejected, so writing the old column restores the old
blocks. -/
theorem overwrite_spec {T : Bits L.ColumnPosition} (fits : ¬ Overflows T) (a : Fin L.n → Zq) :
    let T' := overwrite (rejectedIn T) a T
    (∀ i, (column L.n (.ofFn (numbersOf T')) i : Zq) = a i) ∧ rejectedIn T' = rejectedIn T ∧
      overwrite (rejectedIn T) (fun i => column L.n (.ofFn (numbersOf T)) i) T' = T := by
  have h := exists_sources (n := L.n) (rejectedIn T) (not_lt.1 fits)
  simp only [overwrite, dite_eq_left h]
  obtain ⟨distinct, accepted, column_eq⟩ := h.choose_spec
  generalize h.choose = source at distinct accepted column_eq
  have places : Injective (L.numberPosition ∘ Prod.map source id) :=
    L.numberPosition_injective.comp (distinct.prodMap injective_id)
  set T' := extend (L.numberPosition ∘ Prod.map source id) (pack a) T
  have written (i) : numbersOf T' (source i) = (a i).val :=
    (congrArg num (funext fun b => places.extend_apply (pack a) T (i, b))).trans
      (num_bin ((a i).val_lt.trans (by decide)))
  have pattern (p) : numbersOf T' p = 8191 ↔ p ∈ rejectedIn T := by
    by_cases used : ∃ i, source i = p
    · obtain ⟨i, rfl⟩ := used
      exact iff_of_false ((written i).trans_ne (a i).val_lt.ne) (accepted i)
    · rw [show numbersOf T' p = numbersOf T p from congrArg num <| funext fun b => extend_apply' _ _ _
        fun ⟨q, same⟩ => used ⟨q.1, congrArg Prod.fst (L.numberPosition_injective same)⟩]
      simp [rejectedIn]
  refine ⟨fun i => by rw [column_eq _ pattern, written, ZMod.natCast_zmod_val], Finset.ext fun p => ?_, ?_⟩
  · rw [← pattern]
    simp [rejectedIn]
  have old : pack (fun i => (column L.n (.ofFn (numbersOf T)) i : Zq)) =
      fun q => T ((L.numberPosition ∘ Prod.map source id) q) := by
    funext (i, b)
    have small : numbersOf T (source i) < 8191 :=
      lt_of_le_of_ne (Nat.le_of_lt_succ (num_lt _)) (by simpa [rejectedIn] using accepted i)
    simp only [pack]
    rw [column_eq _ (by simp [rejectedIn]), ZMod.val_natCast, Nat.mod_eq_of_lt small]
    exact congrFun (bin_num _) b
  rw [old]
  exact ((isPart_extend places).set_set ..).trans ((isPart_extend places).set_get T)

/-! ## The whole matrix -/

/-- The blocks of all the columns. -/
abbrev Blocks (L : Level) : Type := Fin L.n → Bits L.ColumnPosition

/-- The blocks `T`, overwritten so that they give the matrix `A`. -/
def blocksFor (T : Blocks L) (A : L.SquareMatrix) : Blocks L := fun j => overwrite (rejectedIn (T j)) (A · j) (T j)

variable [L.Listed]

set_option exponentiation.threshold 700 in
/-- **The matrix overflows with probability below 2^-700.** -/
theorem overflow_is_rare : (unif (Blocks L)).pr (fun T => ∃ j, Overflows (T j)) ≤ 1 / 2 ^ 700 := by
  obtain ⟨k, excess, numbers⟩ : ∃ k, L.n + k = 68 * L.blocks + 1 ∧
      L.n * (68 * L.blocks) ^ k * 2 ^ 700 ≤ 8192 ^ k * k.factorial :=
    ⟨68 * L.blocks + 1 - L.n, by rcases L.cases with rfl | rfl | rfl <;> decide +kernel⟩
  have one : (unif (Bits (Fin 13))).pr (num · = 8191) = 1 / 8192 := by
    refine Eq.trans (Law.pr_congr _ fun x => ?_) ((pr_bits_eq (bin 13 8191)).trans (by norm_num))
    rw [← num_injective.eq_iff, num_bin (by decide)]
  have column : (unif (Bits L.ColumnPosition)).pr Overflows ≤ ((68 * L.blocks : ℕ) / 8192 : ℝ) ^ k / k.factorial := by
    have many := Law.pr_le_card_le_pow_div_factorial (fun _ : Fin (68 * L.blocks) => unif (Bits (Fin 13))) .univ
      (fun _ x => num x = 8191) k
    rw [← Law.iid, ← unif_fun, ← law_table L.numberPosition_injective, pr_law, one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div] at many
    exact (Law.pr_mono _ fun T (overflows : _ < _) => (by omega : k ≤ (rejectedIn T).card)).trans many
  refine (Law.pr_exists_le_card_mul_const _ fun j =>
    (pr_unif_comp (law_apply (K := fun _ => Bits L.ColumnPosition) j) Overflows).trans_le column).trans ?_
  have positive : (0 : ℝ) < k.factorial := Nat.cast_pos.2 k.factorial_pos
  rw [Fintype.card_fin, div_pow, div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast numbers

/-- The blocks of the matrix for one seed. -/
def columnsAt (seed : Seed) : Region L.code (Fin L.n) L.ColumnPosition :=
  L.matrixRegion.comap (Prod.mk seed) fun _ _ same => (Prod.mk.inj same).2

/-- The hash function with the matrix `A` programmed into it. -/
def programmed (seed : Seed) (T : Blocks L) (A : L.SquareMatrix) (H : L.Hash) : L.Hash :=
  (columnsAt seed).write H (blocksFor T A)

/-- **One may draw a uniform matrix first, and then program the hash function to give it.** -/
theorem matrix_can_be_programmed (seed : Seed) (φ : L.SquareMatrix → L.Hash → ℝ) (prob : ∀ A H, φ A H ∈ Set.Icc 0 1) :
    |(unif L.Hash).ex (fun H => φ (L.matrix H seed) H) - (unif L.SquareMatrix).ex fun A =>
      (unif (Blocks L)).ex fun T => (unif L.Hash).ex fun H => φ A (programmed seed T A H)| ≤ 1 / 2 ^ 700 := by
  have matrix (H T) : L.matrix ((columnsAt seed).write H T) seed = L.matrixOf T :=
    (L.matrix_eq _ seed).trans (congrArg L.matrixOf ((columnsAt seed).read_write H T))
  rw [(columnsAt seed).ex_write]
  simp only [matrix, Law.ex_comm _ (unif L.Hash)]
  refine Law.abs_ex_sub_le_const _ fun H => le_trans ?_ (overflow_is_rare (L := L))
  -- Exchanging the matrix in the blocks for another is an involution on pairs of blocks and matrices.
  let exchange (p : Blocks L × L.SquareMatrix) :=
    if ∃ j, Overflows (p.1 j) then p else (blocksFor p.1 p.2, L.matrixOf p.1)
  have gives {T : Blocks L} (fits : ¬ ∃ j, Overflows (T j)) (A) : L.matrixOf (blocksFor T A) = A :=
    Matrix.ext fun i j => (overwrite_spec (not_exists.1 fits j) (A · j)).1 i
  have twice : Involutive exchange := fun (T, A) => by
    by_cases fits : ∃ j, Overflows (T j)
    · simp only [exchange, ite_eq_left fits]
    have spec (j) := (overwrite_spec (not_exists.1 fits j) (A · j)).2
    have same (j) : rejectedIn (blocksFor T A j) = rejectedIn (T j) := (spec j).1
    have still : ¬ ∃ j, Overflows (blocksFor T A j) := by simpa only [Overflows, same] using fits
    simp only [exchange, ite_eq_right fits, ite_eq_right still, gives fits]
    exact congrArg (·, A) (funext fun j => by rw [blocksFor, same]; exact (spec j).2)
  have exchanged := ex_unif_comp (law_bijective twice.bijective) fun p =>
    φ (L.matrixOf p.1) ((columnsAt seed).write H p.1)
  simp only [ex_unif_pair, Law.ex_const] at exchanged
  rw [← exchanged, Law.ex_comm (unif L.SquareMatrix)]
  exact abs_ex_sub_le_pr _ _ (fun _ => ex_mem_Icc fun _ => prob _ _) (fun _ => ex_mem_Icc fun _ => prob _ _)
    fun T fits => Law.ex_congr _ fun A => by simp only [exchange, ite_eq_right fits, gives fits, programmed]

end EitherKEM.LWE
