import BeyondAlekhnovich.Conventions.Rank
import Shared.LinearAlgebra.GrowthTactic

/-!
# Packing blocks of low rank (Section 4 and Lemma 11.2)

The block rows and the block columns of a matrix are labelled by the points of a box. Blocks `(u, v)` whose segments
have the same midpoint and the same length share one product. This costs cross terms, but those fall into blocks with
shorter segments, because the midpoint of two points of a sphere lies inside it.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Finset

variable {D : Type} [Fintype D] {n : ℕ}

/-- The squared distance of two points of a box with coordinates `D` and side `n`. -/
def sqDist (u v : D → Fin n) : ℕ := ∑ i, ((u i : ℤ) - v i).natAbs ^ 2

theorem cast_sqDist (u v : D → Fin n) : (sqDist u v : ℤ) = ∑ i, ((u i : ℤ) - v i) ^ 2 := by
  simp only [sqDist, Nat.cast_sum, sq, Int.natAbs_mul_self]

theorem sqDist_lt (u v : D → Fin n) : sqDist u v < Fintype.card D * n ^ 2 + 1 :=
  Nat.lt_succ_of_le <| (sum_le_sum fun i _ => Nat.pow_le_pow_left (show ((u i : ℤ) - v i).natAbs ≤ n by omega) 2).trans
    (by simp)

theorem sqDist_pos {u v : D → Fin n} (h : u ≠ v) : 0 < sqDist u v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : 0 < ((u i : ℤ) - v i).natAbs := by have := Fin.val_ne_of_ne hi; omega
  exact (Nat.pow_pos this).trans_le
    (single_le_sum (f := fun i => ((u i : ℤ) - v i).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem sqDist_elim {D' : Type} [Fintype D'] (u v : D → Fin n) (u' v' : D' → Fin n) :
    sqDist (Sum.elim u u') (Sum.elim v v') = sqDist u v + sqDist u' v' :=
  Fintype.sum_sum_type _

/-- The class of a pair of points: their sum and their squared distance. -/
def classOf (u v : D → Fin n) : (D → Fin (2 * n)) × Fin (Fintype.card D * n ^ 2 + 1) :=
  (fun i => ⟨u i + v i, by omega⟩, ⟨sqDist u v, sqDist_lt u v⟩)

/-- The number of classes in a box of dimension `h` and side `n`. -/
def classes (h n : ℕ) : ℕ := (2 * n) ^ h * (h * n ^ 2 + 1)

/-- **Lemma 11.2(a).** There are hardly more classes than points. -/
theorem classes_le (h : ℕ) : ∀ᶠ n in Filter.atTop, classes h (n + 1) ≤ n ^ (h + 3) := by
  unfold classes
  growth

/-- **Lemma 11.2(c).** The cross term of two different blocks of one class lies at a smaller distance than both. -/
theorem closer_of_classOf_eq {u v u' v' : D → Fin n} (h : classOf u' v = classOf u v') (ne : (v', u') ≠ (v, u)) :
    sqDist u v < sqDist u v' ∧ sqDist u v < sqDist u' v := by
  have midpoint (i : D) : (u' i : ℕ) + v i = u i + v' i := congrArg (fun c => (c.1 i).val) h
  have length : sqDist u' v = sqDist u v' := congrArg (fun c => c.2.val) h
  have parallelogram : (sqDist u v' + sqDist u' v : ℤ) = 2 * (sqDist u v + sqDist v' v) := by
    simp only [cast_sqDist, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show (u' i : ℤ) = u i + v' i - v i by have := midpoint i; omega]
    ring
  have : 0 < sqDist v' v := sqDist_pos fun e =>
    ne (Prod.ext e (funext fun i => Fin.ext (by have := midpoint i; rw [e] at this; exact Nat.add_right_cancel this)))
  omega

/-- Stack the columns `a x` and join the rows `b y` by classes. Their product pairs up all `x` and `y` of the same
class. -/
theorem sum_by_classes {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] (f : α → γ) (g : β → γ)
    (a : α → F2) (b : β → F2) : ∑ z, (∑ x, if f x = z then a x else 0) * (∑ y, if g y = z then b y else 0) =
      ∑ p : α × β, if g p.2 = f p.1 then a p.1 * b p.2 else 0 := by
  simp only [sum_mul]
  rw [sum_comm, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [mul_sum, mul_ite, mul_zero]

variable [DecidableEq D] {R C : Type} [Fintype C] (row : R → D → Fin n) (col : C → D → Fin n)

/-- **Packing.** Let the block `b` be taken from a matrix `E b` of rank at most `ℓ`. After cross terms are added, which
depend only on the blocks at larger distances, the whole matrix has rank at most `ℓ` times the number of classes. -/
theorem packing {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ∃ cross : ((D → Fin n) × (D → Fin n) → R → C → F2) → R → C → F2,
    (∀ E E' r c, (∀ b, sqDist (row r) (col c) < sqDist b.1 b.2 → E b = E' b) → cross E r c = cross E' r c) ∧
    ∀ E, (∀ b, RankLE (E b) ℓ) →
      RankLE (fun r c => E (row r, col c) r c + cross E r c) (classes (Fintype.card D) n * ℓ) := by
  choose! P Q factors using fun (M : R → C → F2) (h : RankLE M ℓ) => h.exists_factors _ (Fintype.card_fin _).ge
  let term (E : (D → Fin n) × (D → Fin n) → R → C → F2) (r : R) (c : C) (k : Fin ⌊ℓ⌋₊) (p : (D → Fin n) × (D → Fin n)) : F2 :=
    if classOf p.2 (col c) = classOf (row r) p.1 then P (E (row r, p.1)) r k * Q (E (p.2, col c)) k c else 0
  refine ⟨fun E r c => ∑ k, ∑ p ∈ univ.erase (col c, row r), term E r c k p, fun E E' r c same => ?_, fun E low => ?_⟩
  · refine sum_congr rfl fun k _ => sum_congr rfl fun p hp => ite_congr rfl (fun h => ?_) fun _ => rfl
    have closer := closer_of_classOf_eq h (ne_of_mem_erase hp)
    rw [same (row r, p.1) closer.1, same (p.2, col c) closer.2]
  · refine .of_factors (κ := Fin ⌊ℓ⌋₊ × (D → Fin (2 * n)) × Fin (Fintype.card D * n ^ 2 + 1))
      (fun r k => ∑ v, if classOf (row r) v = k.2 then P (E (row r, v)) r k.1 else 0)
      (fun k c => ∑ u, if classOf u (col c) = k.2 then Q (E (u, col c)) k.1 c else 0) ?_ fun r c => ?_
    · rw [Fintype.card_prod, Nat.cast_mul, mul_comm]
      exact mul_le_mul (by simp [classes]) (by simpa using Nat.floor_le hℓ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · rw [Fintype.sum_prod_type, factors _ (low _), ← sum_add_distrib]
      refine sum_congr rfl fun k _ => Eq.trans ?_ (sum_by_classes (classOf (row r)) (classOf · (col c))
        (fun v => P (E (row r, v)) r k) fun u => Q (E (u, col c)) k c).symm
      rw [← add_sum_erase _ _ (mem_univ (col c, row r)), ite_eq_left rfl]

/-- The rank of a matrix is at most the number of its nonzero entries. -/
theorem rankLE_of_sparse {M : R → C → F2} (s : Finset (R × C)) (h : ∀ r c, M r c ≠ 0 → (r, c) ∈ s) : RankLE M #s := by
  classical
  refine .of_rank_le (Matrix.rank_le_card_of_row_eq_zero (s.image Prod.fst) fun r hr => funext fun c => ?_)
    (Nat.cast_le.2 card_image_le)
  exact not_not.1 fun nonzero => hr (mem_image_of_mem Prod.fst (h r c nonzero))

/-- Packing a matrix `e` of errors that has at most `ℓ` errors in each block. -/
theorem packing_errors [Fintype R] (ℓ : ℕ) : ∃ cross : (R × C → F2) → R × C → F2,
    (∀ e e' p, (∀ q : R × C, sqDist (row p.1) (col p.2) < sqDist (row q.1) (col q.2) → e q = e' q) → cross e p = cross e' p) ∧
    ∀ e, (∀ b, #{p ∈ ({p | (row p.1, col p.2) = b} : Finset (R × C)) | e p ≠ 0} ≤ ℓ) →
      RankLE (fun r c => e (r, c) + cross e (r, c)) (classes (Fintype.card D) n * ℓ) := by
  obtain ⟨cross, higher, low⟩ := packing row col (Nat.cast_nonneg ℓ)
  let blocks (e : R × C → F2) (b : (D → Fin n) × (D → Fin n)) (r : R) (c : C) := if (row r, col c) = b then e (r, c) else 0
  refine ⟨fun e p => cross (blocks e) p.1 p.2, fun e e' p same => higher _ _ _ _ fun b far => ?_, fun e few => ?_⟩
  · exact funext₂ fun r c => ite_congr rfl (fun h => same (r, c) (by subst h; exact far)) fun _ => rfl
  · refine (low (blocks e) fun b => (rankLE_of_sparse _ fun r c h => ?_).mono (Nat.cast_le.2 (few b))).congr
      (by simp [blocks])
    simpa [blocks] using h

end BeyondAlekhnovich
