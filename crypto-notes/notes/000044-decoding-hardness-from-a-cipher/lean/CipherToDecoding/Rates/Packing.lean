import CipherToDecoding.Rates.Basic

/-!
# Packing many small matrices into one of low rank

Lemma 14.4. Cut a matrix into cells, whose rows and columns are indexed by integer vectors `a` and `b`. Following
Behrend, give the cell `(a, b)` the *level* `‖a - b‖²` and the *class* `(a + b, ‖a - b‖²)`. One product of two thin
matrices serves all the cells of a class. Its unwanted terms fall on cells of lower level, because a sphere is strictly
convex.
-/

noncomputable section
namespace CipherToDecoding.Rates.Packing
open Complexity Function Matrix
open Fintype (card)

variable {u v : ℕ}

/-- Vectors of `v` digits below `u`. -/
abbrev Digits (u v : ℕ) : Type := Fin v → Fin u

/-- The level of the cell `(a, b)`. -/
def level (a b : Digits u v) : ℕ := ∑ k, ((a k : ℤ) - b k).natAbs ^ 2

theorem level_le (a b : Digits u v) : level a b ≤ v * u ^ 2 :=
  (Finset.sum_le_sum (g := fun _ => u ^ 2) fun k _ => Nat.pow_le_pow_left (by omega) 2).trans (by simp)

/-- The names of the classes. -/
abbrev Class (u v : ℕ) : Type := Digits (2 * u) v × Fin (v * u ^ 2 + 1)

/-- The class of the cell `(a, b)`. -/
def classOf (a b : Digits u v) : Class u v :=
  (fun k => ⟨a k + b k, by omega⟩, ⟨level a b, Nat.lt_succ_of_le (level_le a b)⟩)

/-- If two different cells have the same class, the row of one meets the column of the other at a lower level. -/
theorem level_lt {a b a' b' : Digits u v} (same : classOf a b' = classOf a' b) (ne : (a', b') ≠ (a, b)) :
    level a b < level a b' ∧ level a b < level a' b := by
  have sums (k) : (a k : ℕ) + b' k = a' k + b k := congrArg (fun c => (c.1 k).val) same
  have levels : level a b' = level a' b := congrArg (·.2.val) same
  have parallelogram : level a b' + level a' b = 2 * level a b + 2 * level a a' := by
    simp only [level, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Int.natCast_inj.1 ?_
    have : (b' k : ℤ) = a' k + b k - a k := by have := sums k; omega
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs, sq_abs, this]
    ring
  have apart : level a a' ≠ 0 := fun zero => by
    have digits (k : Fin v) : (a' k : ℕ) = a k ∧ (b' k : ℕ) = b k := by
      have := (Nat.pow_eq_zero.1 (Finset.sum_eq_zero_iff.1 zero k (Finset.mem_univ k))).1
      have := sums k
      omega
    exact ne (Prod.ext (funext fun k => Fin.ext (digits k).1) (funext fun k => Fin.ext (digits k).2))
  omega

variable {α β : Type} [Fintype α] [Fintype β]

/-- A vector that is indexed by pairs, read as a matrix. -/
def asMatrix (N : α × β → F2) : Matrix α β F2 := of (curry N)

/-- A sparse matrix has low rank. -/
theorem rank_le_hammingNorm (N : α × β → F2) : (asMatrix N).rank ≤ hammingNorm N := by
  classical
  refine (rank_le_card_of_row_eq_zero ((Finset.univ.filter (N · ≠ 0)).image Prod.fst) fun i hi => ?_).trans
    Finset.card_image_le
  exact funext fun j => by_contra fun h =>
    hi (Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)

/-- The entries of a matrix that is cut into cells of shape `α × β`. -/
abbrev Entry (u v : ℕ) (α β : Type) : Type := (Digits u v × α) × Digits u v × β

/-- The cell `(a, b)`. -/
def cell (N : Entry u v α β → F2) (a b : Digits u v) : α × β → F2 := fun p => N ((a, p.1), b, p.2)

/-- **Lemma 14.4.** If no cell of `N` has more than `w` ones, then adding to each entry a function of the cells of
higher level gives a matrix whose rank is at most `w` for each class. -/
theorem exists_packing (u v w : ℕ) (α β : Type) [Fintype α] [Fintype β] :
    ∃ spill : (Entry u v α β → F2) → Entry u v α β → F2,
      (∀ i N N', (∀ j : Entry u v α β, level i.1.1 i.2.1 < level j.1.1 j.2.1 → N j = N' j) → spill N i = spill N' i) ∧
      ∀ N, (∀ a b, hammingNorm (cell N a b) ≤ w) → (asMatrix (N + spill N)).rank ≤ card (Class u v) * w := by
  have factor (M : α × β → F2) :
      ∃ (U : Matrix α (Fin w) F2) (V : Matrix (Fin w) β F2), hammingNorm M ≤ w → asMatrix M = U * V := by
    by_cases light : hammingNorm M ≤ w
    · obtain ⟨U, V, h⟩ := rank_le_iff_exists_mul.1 ((rank_le_hammingNorm M).trans light)
      exact ⟨U, V, fun _ => h⟩
    · exact ⟨0, 0, fun h => (light h).elim⟩
  choose U V factor using factor
  let term (N : Entry u v α β → F2) (i : Entry u v α β) (p : Digits u v × Digits u v) : F2 :=
    if classOf i.1.1 p.2 = classOf p.1 i.2.1 then (U (cell N i.1.1 p.2) * V (cell N p.1 i.2.1)) i.1.2 i.2.2 else 0
  refine ⟨fun N i => ∑ p ∈ Finset.univ.erase (i.1.1, i.2.1), term N i p,
    fun i N N' agree => Finset.sum_congr rfl fun p hp => ite_congr rfl (fun same => ?_) fun _ => rfl, fun N light => ?_⟩
  · obtain ⟨row, column⟩ := level_lt same (Finset.ne_of_mem_erase hp)
    rw [show cell N i.1.1 p.2 = cell N' i.1.1 p.2 from funext fun _ => agree _ row,
      show cell N p.1 i.2.1 = cell N' p.1 i.2.1 from funext fun _ => agree _ column]
  · refine (rank_le_card_of_eq_sum (Finset.univ : Finset (Fin w × Class u v))
      (fun c x => ∑ b', if classOf x.1 b' = c.2 then U (cell N x.1 b') x.2 c.1 else 0)
      (fun c y => ∑ a', if classOf a' y.1 = c.2 then V (cell N a' y.1) c.1 y.2 else 0) fun x y => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm])
    have own : N (x, y) = term N (x, y) (x.1, y.1) := by
      simp only [term, ite_true, ← factor _ (light _ _)]
      rfl
    change N (x, y) + ∑ p ∈ Finset.univ.erase (x.1, y.1), term N (x, y) p = _
    rw [own, Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => Eq.trans (Finset.sum_congr rfl fun b' _ => ?_) Finset.sum_comm
    rw [Fintype.sum_prod_type]
    by_cases same : classOf x.1 b' = classOf a' y.1 <;> simp [term, same, Matrix.mul_apply]

end CipherToDecoding.Rates.Packing
