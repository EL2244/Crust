import Homomorphic.Background.Scan
import Homomorphic.Background.Vectors

/-!
# The path rule (Section 6.1)

A path is a sequence of rows, each linked to the next by a shared position. It begins and ends in the support of a vector, and in
between it cancels about as many ones as it brings in, so adding it lowers the weight. A breadth-first search finds it.

Steps are numbered from 0 here, and from 1 in the paper. A set of rows is given by its indicator vector `x`, and its sum is
`x ᵥ* of rows`.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset
open Matrix (of)
open scoped Matrix

variable {n m m' k ℓ : ℕ}

/-! ## Construction 6.1 -/

/-- The number `t` of rows in a path. -/
def pathLength (n : ℕ) : ℕ := 2 * Nat.clog 2 n + 1

/-- How many ones of the vector the row of step `i` has to cancel: alternately `⌊(k - 2) / 2⌋` and `⌈(k - 2) / 2⌉`. -/
def hits (k i : ℕ) : ℕ := (k - 2 + i % 2) / 2

/-- The set `Pᵢ`: the `i`-th stretch of `ℓ'` positions in the list `l`. -/
def piece (ℓ' : ℕ) (l : List (Fin n)) (i : ℕ) : Finset (Fin n) := {q | q ∈ l ∧ l.idxOf q / ℓ' = i}

/-- The index of the `j`-th row in the `i`-th of `t` disjoint groups. -/
def member (m : ℕ) {t : ℕ} (i : Fin t) (j : Fin (m / t)) : Fin m :=
  ⟨i + t * j, by nlinarith [i.2, j.2, Nat.mul_div_le m t]⟩

/-- The row `a` leads from the position `q` to the exit `q'`, and `h` of its other positions lie in `P`. -/
def Links (P : Finset (Fin n)) (h : ℕ) (a : Str n) (q q' : Fin n) : Prop :=
  q ≠ q' ∧ a q = 1 ∧ a q' = 1 ∧ h ≤ #{p ∈ P | p ≠ q ∧ p ≠ q' ∧ a p = 1}

/-- The state of the search: for each position that has been reached, the rows of one path that leads to it. -/
abbrev Frontier (n m : ℕ) : Type := Fin n → Option (Str m)

open Classical in
/-- One step of the search extends the paths by the rows of one group. -/
def advance (P : Finset (Fin n)) (h : ℕ) (index : Fin m' → Fin m) (group : Fin m' → Str n) (F : Frontier n m) : Frontier n m :=
  fun q' => (allOf (Fin m' × Fin n)).findSome? fun (j, q) =>
    if Links P h (group j) q q' then (F q).map (· + mark {index j}) else none

/-- The frontier after `j` steps. The search starts in `P 0`, and step `i` cancels positions in `P (i + 1)`. -/
def search (k : ℕ) (P : ℕ → Finset (Fin n)) (rows : Fin m → Str n) (j : ℕ) (le : j ≤ pathLength n) : Frontier n m :=
  scan (X := fun _ => Frontier n m) (fun i => advance (P (i + 1)) (hits k i) (member m i) fun j => rows (member m i j))
    (fun q => if q ∈ P 0 then some 0 else none) j le

/-- A path that ends in the last of the sets, if the search finds one. -/
def findPath (k : ℕ) (P : ℕ → Finset (Fin n)) (rows : Fin m → Str n) : Option (Str m) :=
  (List.finRange n).findSome? fun q => if q ∈ P (pathLength n + 1) then search k P rows (pathLength n) le_rfl q else none

/-- **The path rule.** The sets of the search are cut from the first `ℓ` ones of `v`. -/
def pathRule (k ℓ : ℕ) (rows : Fin m → Str n) (v : Str n) : Option (Str m) :=
  findPath k (piece (ℓ / (pathLength n + 2)) ((ones v).take ℓ)) rows

/-- Add paths for as long as the weight is at least `ℓ`, and return the rows that were added. Every path lowers the weight, so
there are no more rounds than `v` has ones. -/
def reduce (k ℓ : ℕ) (rows : Fin m → Str n) (v : Str n) : Str m :=
  (fun x => if hammingNorm (v + x ᵥ* of rows) < ℓ then x
    else x + (pathRule k ℓ rows (v + x ᵥ* of rows)).getD 0)^[hammingNorm v] 0

/-- With these rows, the path rule succeeds on every vector of weight at least `ℓ`. -/
def AlwaysSucceeds (k ℓ : ℕ) (rows : Fin m → Str n) : Prop := ∀ v, ℓ ≤ hammingNorm v → pathRule k ℓ rows v ≠ none

/-! ## A path lowers the weight -/

variable {rows : Fin m → Str n} {P : ℕ → Finset (Fin n)}

/-- The sum of a path to `q` consists of `q`, a set `A` of positions that cancel, and a remainder. The remainder is smaller than
`A`, except that for odd `k` it may be as large after a step up. -/
theorem search_invariant (light : ∀ i, hammingNorm (rows i) ≤ k) (disjoint : ∀ i j, ∀ q ∈ P i, q ∈ P j → i = j) {j : ℕ}
    {le : j ≤ pathLength n} {q : Fin n} {x : Str m} (found : search k P rows j le q = some x) :
    hammingNorm x ≤ j ∧ ∃ A : Finset (Fin n), (∀ p ∈ A, ∃ i ≤ j, p ∈ P i) ∧
      hammingNorm (x ᵥ* of rows + mark {q} + mark A) < #A + min (j % 2) (k % 2) := by
  induction j generalizing q x with
  | zero =>
    obtain ⟨mem, rfl⟩ : q ∈ P 0 ∧ 0 = x := by simpa [search, scan] using found
    exact ⟨by simp, {q}, by simpa using mem, by simp [ZModModule.add_self]⟩
  | succ j ih =>
    obtain ⟨⟨r, q₀⟩, -, extended⟩ := List.exists_of_findSome?_eq_some found
    simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at extended
    obtain ⟨⟨ne, entry, exit, many⟩, x₀, earlier, rfl⟩ := extended
    obtain ⟨short, A, inside, remainder⟩ := ih (le := Nat.le_of_succ_le le) earlier
    generalize member m ⟨j, le⟩ r = i at *
    set B : Finset (Fin n) := {p ∈ P (j + 1) | p ≠ q₀ ∧ p ≠ q ∧ rows i p = 1}
    have fresh : Disjoint A B := disjoint_left.2 fun p hA hB =>
      let ⟨i, _, mem⟩ := inside p hA
      absurd (disjoint _ _ p mem (mem_filter.1 hB).1) (by omega)
    have row := weight_add_mark (v := rows i) (P := insert q₀ (insert q B)) (by simp [B, entry, exit])
    rw [mark_insert (by simp [B, ne]), mark_insert (by simp [B]), card_insert_of_notMem (by simp [B, ne]),
      card_insert_of_notMem (by simp [B])] at row
    -- The position that links the new row to the path cancels.
    have sum : (x₀ + mark {i}) ᵥ* of rows + mark {q} + mark (A ∪ B) =
        (x₀ ᵥ* of rows + mark {q₀} + mark A) + (rows i + (mark {q₀} + (mark {q} + mark B))) := by
      rw [Matrix.add_vecMul, mark_vecMul, sum_singleton, mark_union fresh]
      linear_combination -ZModModule.add_self (mark {q₀})
    refine ⟨(hammingNorm_add_le _ _).trans (by simpa using short), A ∪ B, fun p mem => ?_, ?_⟩
    · rcases mem_union.1 mem with hA | hB
      exacts [(inside p hA).imp fun i h => ⟨by omega, h.2⟩, ⟨j + 1, le_rfl, (mem_filter.1 hB).1⟩]
    · rw [sum, card_union_of_disjoint fresh]
      refine (hammingNorm_add_le _ _).trans_lt ?_
      have := light i
      unfold hits at many
      omega

/-- **Lemma 6.2.** The path rule outputs at most `t` rows, and adding them lowers the weight. -/
theorem pathRule_lowers (light : ∀ i, hammingNorm (rows i) ≤ k) {v : Str n} {x : Str m} (found : pathRule k ℓ rows v = some x) :
    hammingNorm x ≤ pathLength n ∧ hammingNorm (v + x ᵥ* of rows) < hammingNorm v := by
  unfold pathRule at found
  generalize hP : piece (ℓ / (pathLength n + 2)) ((ones v).take ℓ) = P at found
  have disjoint : ∀ i j, ∀ q ∈ P i, q ∈ P j → i = j := by simp +contextual [← hP, piece]
  have support : ∀ i, ∀ q ∈ P i, v q = 1 := fun i q mem => by
    rw [← hP] at mem
    exact mem_ones.1 (List.mem_of_mem_take (mem_filter.1 mem).2.1)
  obtain ⟨q, -, last⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨mem, reached⟩ := Option.ite_none_right_eq_some.1 last
  obtain ⟨short, A, inside, remainder⟩ := search_invariant light disjoint reached
  have fresh : q ∉ A := fun hA => let ⟨i, _, hi⟩ := inside q hA; absurd (disjoint _ _ q hi mem) (by omega)
  have cancel := weight_add_mark (v := v) (P := insert q A) fun p hp =>
    (mem_insert.1 hp).elim (· ▸ support _ q mem) fun hA => let ⟨i, _, hi⟩ := inside p hA; support i p hi
  rw [mark_insert fresh, card_insert_of_notMem fresh] at cancel
  have sum : v + x ᵥ* of rows = (v + (mark {q} + mark A)) + (x ᵥ* of rows + mark {q} + mark A) := by
    linear_combination -ZModModule.add_self (mark {q} + mark A)
  exact ⟨short, sum ▸ (hammingNorm_add_le _ _).trans_lt (by omega)⟩

/-- If the rule never fails, the weight falls below `ℓ`, and the number of rows added is at most `t` times the
weight of `v`. -/
theorem AlwaysSucceeds.reduce (succeeds : AlwaysSucceeds k ℓ rows) (light : ∀ i, hammingNorm (rows i) ≤ k) (pos : 0 < ℓ)
    (v : Str n) :
    hammingNorm (v + reduce k ℓ rows v ᵥ* of rows) < ℓ ∧ hammingNorm (reduce k ℓ rows v) ≤ pathLength n * hammingNorm v := by
  unfold Homomorphic.reduce
  set round := fun x => if hammingNorm (v + x ᵥ* of rows) < ℓ then x else x + (pathRule k ℓ rows (v + x ᵥ* of rows)).getD 0
  suffices progress : ∀ j, hammingNorm (v + round^[j] 0 ᵥ* of rows) ≤ max (ℓ - 1) (hammingNorm v - j) ∧
      hammingNorm (round^[j] 0) ≤ pathLength n * j from (progress _).imp_left fun _ => by omega
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ]
    generalize round^[j] 0 = x at *
    simp only [round]
    split_ifs with done
    · omega
    · obtain ⟨path, found⟩ := Option.ne_none_iff_exists'.1 (succeeds _ (not_lt.1 done))
      have := pathRule_lowers light found
      have := hammingNorm_add_le x path
      rw [found, Option.getD_some, Matrix.add_vecMul, ← add_assoc]
      omega

/-! ## The rule takes polynomial time -/

section
variable {α : Type} {e : α → Tree} {n m m' k ℓ : α → ℕ} {rows : ∀ a, Fin (m a) → Str (n a)} {v : ∀ a, Str (n a)}

@[ptime] theorem ptime_advance {P : ∀ a, Finset (Fin (n a))} {index : ∀ a, Fin (m' a) → Fin (m a)}
    {group : ∀ a, Fin (m' a) → Str (n a)} {F : ∀ a, Frontier (n a) (m a)} (hn : PTime e n) (hm : PTime e m) (hP : PTime e P)
    (hk : PTime e k) (hindex : PTime e index) (hgroup : PTime e group) (hF : PTime e F) :
    PTime e fun a => advance (P a) (k a) (index a) (group a) (F a) := by
  have := hindex.listed
  unfold advance Links
  ptime

@[ptime] theorem ptime_pathRule (hn : PTime e n) (hm : PTime e m) (hk : PTime e k) (hℓ : PTime e ℓ) (hrows : PTime e rows)
    (hv : PTime e v) : PTime e fun a => pathRule (k a) (ℓ a) (rows a) (v a) := by
  unfold pathRule findPath search piece member hits pathLength
  ptime

@[ptime] theorem ptime_reduce (hn : PTime e n) (hm : PTime e m) (hk : PTime e k) (hℓ : PTime e ℓ) (hrows : PTime e rows)
    (hv : PTime e v) : PTime e fun a => reduce (k a) (ℓ a) (rows a) (v a) := by
  unfold reduce
  ptime

end

end Homomorphic
