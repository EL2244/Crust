import ShiftConjugacy.Arithmetic.Patterns
import ShiftConjugacy.Arithmetic.Pigeonhole
/-!
# Small solutions of linear equations

Linear equations with small coefficients have small integer solutions, in every residue class that has any. The unknown
is a square matrix X. If X is large, then some integer matrix Y lies very near the segment from 0 to X. The left sides
of the equations are small along the segment, which forces them to vanish at Y. So X - Y is a shorter solution.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
variable {ι κ : Type} {n n' d m : ℕ} {X Y : Matrix ι ι ℤ} {L L' : Matrix ι ι ℤ → Matrix ι ι ℤ}

theorem entriesLE_mono {X : Matrix ι κ ℤ} (h : EntriesLE n X) (le : n ≤ n') : EntriesLE n' X :=
  fun i j => (h i j).trans (Nat.cast_le.2 le)

theorem entriesLE_zero : EntriesLE n (0 : Matrix ι ι ℤ) := fun _ _ => by simp

theorem entriesLE_one [DecidableEq ι] : EntriesLE 1 (1 : Matrix ι ι ℤ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem entriesLE_add (h : EntriesLE n X) (h' : EntriesLE n' Y) : EntriesLE (n + n') (X + Y) :=
  fun i j => (abs_add_le _ _).trans (by push_cast; exact add_le_add (h i j) (h' i j))

theorem entriesLE_sub (h : EntriesLE n X) (h' : EntriesLE n' Y) : EntriesLE (n + n') (X - Y) := by
  rw [sub_eq_add_neg]; exact entriesLE_add h fun i j => (abs_neg _).trans_le (h' i j)

theorem abs_sum_le [Fintype ι] (hd : Fintype.card ι ≤ d) {f : ι → ℤ} (h : ∀ i, |f i| ≤ n) : |∑ i, f i| ≤ (d * n : ℕ) :=
  (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun i _ => h i).trans <| by
    rw [sum_const, card_univ, nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right n hd

theorem entriesLE_mul [Fintype ι] {Y : Matrix ι κ ℤ} (hd : Fintype.card ι ≤ d) (h : EntriesLE n X)
    (h' : EntriesLE n' Y) : EntriesLE (d * n * n') (X * Y) := fun i k => by
  rw [mul_assoc]
  exact abs_sum_le hd fun j => by
    rw [abs_mul, Nat.cast_mul]; exact mul_le_mul (h i j) (h' j k) (abs_nonneg _) (Nat.cast_nonneg _)

theorem entriesLE_pow [Fintype ι] [DecidableEq ι] (hd : Fintype.card ι ≤ d) (h : EntriesLE n X) (k : ℕ) :
    EntriesLE ((d * n) ^ k) (X ^ k) := by
  induction k with
  | zero => exact entriesLE_one
  | succ k ih => rw [pow_succ', pow_succ']; exact entriesLE_mul hd h ih

/-- The left side of a linear equation with small coefficients: an additive map of integer matrices that enlarges the
entries by a factor of at most `n`. A scalar equation is written as a matrix whose entries are all the same. -/
structure Tame (n : ℕ) (L : Matrix ι ι ℤ → Matrix ι ι ℤ) : Prop where
  map_add : ∀ X Y, L (X + Y) = L X + L Y
  le : ∀ {k X}, EntriesLE k X → EntriesLE (n * k) (L X)

namespace Tame

theorem map_sub (h : Tame n L) (X Y) : L (X - Y) = L X - L Y := (AddMonoidHom.mk' L h.map_add).map_sub X Y

theorem map_smul (h : Tame n L) (c : ℤ) (X) : L (c • X) = c • L X := (AddMonoidHom.mk' L h.map_add).map_zsmul ..

theorem mono (h : Tame n L) (le : n ≤ n') : Tame n' L :=
  ⟨h.map_add, fun hX => entriesLE_mono (h.le hX) (Nat.mul_le_mul_right _ le)⟩

theorem sub (h : Tame n L) (h' : Tame n' L') : Tame (n + n') fun X => L X - L' X :=
  ⟨fun X Y => by rw [h.map_add, h'.map_add]; abel, fun hX => by rw [add_mul]; exact entriesLE_sub (h.le hX) (h'.le hX)⟩

theorem entry (i j : ι) : Tame 1 fun X : Matrix ι ι ℤ => of fun _ _ => X i j :=
  ⟨fun _ _ => rfl, fun hX _ _ => by rw [one_mul]; exact hX i j⟩

variable [Fintype ι] (hd : Fintype.card ι ≤ d) (hY : EntriesLE n Y)
include hd hY

theorem mul_left : Tame (d * n) (Y * ·) := ⟨Matrix.mul_add Y, entriesLE_mul hd hY⟩

theorem mul_right : Tame (d * n) (· * Y) :=
  ⟨fun _ _ => Matrix.add_mul .., fun hX => by rw [mul_right_comm]; exact entriesLE_mul hd hX hY⟩

theorem trace_mul : Tame (d * (d * n)) fun X : Matrix ι ι ℤ => of fun _ _ => (Y * X).trace :=
  ⟨fun _ _ => by rw [Matrix.mul_add, trace_add]; rfl,
    fun hX _ _ => by rw [mul_assoc]; exact abs_sum_le hd fun i => entriesLE_mul hd hY hX i i⟩

end Tame

/-- `Y` is within 1 of the point (δ/M) X of the segment from 0 to `X`. -/
structure NearSegment (X Y : Matrix ι ι ℤ) (δ : ℤ) (M : ℕ) : Prop where
  one_le : 1 ≤ δ
  le : δ ≤ M
  error : ∀ i j, |δ * X i j - M * Y i j| < M

namespace NearSegment
variable {δ : ℤ} {M q : ℕ}

/-- Subtracting `Y` shrinks each entry of `X` by the factor 1 - δ/M, up to an error of less than 1. -/
theorem shrinks (h : NearSegment X Y δ M) (i j : ι) : M * |X i j - Y i j| < (M - δ) * |X i j| + M := calc
  _ = |(M - δ) * X i j + (δ * X i j - M * Y i j)| := by
    conv_lhs => rw [← Nat.abs_cast M, ← abs_mul]
    congr 1; ring
  _ ≤ _ := abs_add_le _ _
  _ < _ := by rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h.le)]; linarith [h.error i j]

/-- A tame map that is at most `n` at `X` is at most 2n near the segment. At a multiple of a larger number, it is 0. -/
theorem tame_eq_zero (h : NearSegment X ((q : ℤ) • Y) δ M) (hq : 2 * n < q) (hL : Tame n L)
    (small : EntriesLE n (L X)) : L Y = 0 := by
  refine Matrix.ext fun i j => Int.abs_lt_one_iff.1 (not_le.1 fun nonzero => ?_)
  have on_segment : δ * |L X i j| ≤ M * n := mul_le_mul h.le (small i j) (abs_nonneg _) (Nat.cast_nonneg _)
  have too_large : (M * ((2 * n + 1) * 1) : ℤ) ≤ M * (q * |L Y i j|) := by gcongr; omega
  have error := hL.le (k := M) (X := δ • X - (M : ℤ) • (q : ℤ) • Y) (fun i j => (h.error i j).le) i j
  simp only [hL.map_sub, hL.map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at error
  rw [abs_sub_comm] at error
  replace error := (abs_sub_abs_le_abs_sub _ _).trans error
  simp only [abs_mul, Nat.abs_cast, abs_of_pos (one_pos.trans_le h.one_le), Nat.cast_mul] at error
  linarith [h.one_le, h.le]

end NearSegment

variable [Fintype ι]

/-- Walk from 0 to `X` in `M` steps, rounding down. Two points on the way are congruent modulo `q`, and their difference
is again near the segment. -/
theorem exists_multiple_near_segment {q M : ℕ} (hd : Fintype.card ι ≤ d) (hq : 0 < q) (large : q ^ (d * d) < M)
    (X : Matrix ι ι ℤ) : ∃ δ Y, NearSegment X ((q : ℤ) • Y) δ M := by
  have pos : (0 : ℤ) < M := by omega
  obtain ⟨s, t, lt, le, congruent⟩ := exists_congruent (d := d * d) (by simpa using Nat.mul_le_mul hd hd) hq
    fun t (p : ι × ι) => t * X p.1 p.2 / M
  choose z hz using congruent
  refine ⟨t - s, of fun i j => z (i, j), by omega, by omega, fun i j => ?_⟩
  have floor (x : ℤ) := And.intro (Int.mul_ediv_self_le (x := x) pos.ne') (Int.lt_mul_ediv_self_add (x := x) pos)
  rw [Matrix.smul_apply, of_apply, smul_eq_mul, ← hz (i, j), abs_lt]
  constructor <;> linarith [floor (t * X i j), floor (s * X i j)]

/-- The size of a solution, for d × d unknowns, coefficients of size `n` and a prescribed residue modulo `m`. -/
def solutionBound (d n m : ℕ) : ℕ := (m * (2 * n + 1)) ^ (d * d)

/-- A large matrix can be shortened by a multiple of `m`, without disturbing any small equation that it satisfies. -/
theorem exists_shortcut (hd : Fintype.card ι ≤ d) (hm : 0 < m) (large : ¬ EntriesLE (solutionBound d n m) X) :
    ∃ Y, ∑ p : ι × ι, ((X - (m : ℤ) • Y) p.1 p.2).natAbs < ∑ p : ι × ι, (X p.1 p.2).natAbs ∧
      ∀ L, Tame n L → EntriesLE n (L X) → L Y = 0 := by
  -- Let the number of steps M be the size of a large entry. That entry shrinks, and no other grows.
  simp only [EntriesLE, not_forall, not_le] at large
  obtain ⟨i, j, large⟩ := large
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg (X i j))
  rw [hM, Nat.cast_lt] at large
  obtain ⟨δ, Z, near⟩ := exists_multiple_near_segment hd (by positivity) large X
  refine ⟨(2 * n + 1 : ℤ) • Z, ?_, fun L hL small => ?_⟩
  · rw [smul_smul, show (m * (2 * n + 1) : ℤ) = (m * (2 * n + 1) : ℕ) by push_cast; rfl]
    have one_le := near.one_le
    have pos : (0 : ℤ) < M := by omega
    refine sum_lt_sum (fun p _ => ?_) ⟨(i, j), mem_univ _, ?_⟩
    · rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs, ← Int.lt_add_one_iff]
      exact lt_of_mul_lt_mul_left ((near.shrinks p.1 p.2).trans_le (by nlinarith [abs_nonneg (X p.1 p.2)])) pos.le
    · rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
      exact lt_of_mul_lt_mul_left ((near.shrinks i j).trans_le (by rw [hM]; nlinarith)) pos.le
  · rw [hL.map_smul, near.tame_eq_zero (Nat.le_mul_of_pos_left _ hm) hL small, smul_zero]

/-- **Small solutions.** Every integer matrix is congruent modulo `m` to a bounded one that satisfies the same small
linear equations. -/
theorem exists_small_solution (hd : Fintype.card ι ≤ d) (n : ℕ) (hm : 0 < m) (X : Matrix ι ι ℤ) :
    ∃ Y, EntriesLE (solutionBound d n m) (X - (m : ℤ) • Y) ∧ ∀ L, Tame n L → EntriesLE n (L X) → L Y = 0 := by
  induction size : ∑ p : ι × ι, (X p.1 p.2).natAbs using Nat.strong_induction_on generalizing X with
  | _ _ ih =>
    by_cases small : EntriesLE (solutionBound d n m) X
    · exact ⟨0, by simpa using small, fun L hL _ => by simpa using hL.map_sub 0 0⟩
    obtain ⟨Y, lt, hY⟩ := exists_shortcut hd hm small
    obtain ⟨Y', small, hY'⟩ := ih _ (size ▸ lt) _ rfl
    refine ⟨Y + Y', by rwa [smul_add, ← sub_sub], fun L hL h => ?_⟩
    rw [hL.map_add, hY L hL h, zero_add]
    exact hY' L hL (by rwa [hL.map_sub, hL.map_smul, hY L hL h, smul_zero, sub_zero])

end ShiftConjugacy.Arithmetic
