import MappingClasses.Cover.Lifts
import MappingClasses.Pieces.Dissection

/-!
# Powers of a class in pieces

The restrictions of the powers of a class are products of the maps of its dissection. The first-return maps of the
pieces in one orbit are conjugate.
-/

noncomputable section

namespace MappingClasses

open Equiv Function

namespace Dissection

variable (D : Dissection) (i : Fin D.count)

theorem period_pos : 0 < D.period i := minimalPeriod_pos_of_mem_periodicPts (D.next.injective.mem_periodicPts i)

@[simp] theorem next_pow_period : (D.next ^ D.period i) i = i := iterate_minimalPeriod

theorem isLeast_period : IsLeast {n | 0 < n ∧ (D.next ^ n) i = i} (D.period i) :=
  ⟨⟨D.period_pos i, D.next_pow_period i⟩, fun _ h => IsPeriodicPt.minimalPeriod_le h.1 h.2⟩

theorem next_pow_mod_period (n : ℕ) : (D.next ^ (n % D.period i)) i = (D.next ^ n) i := iterate_mod_minimalPeriod_eq

/-- Within one period, a piece visits different pieces. -/
theorem next_pow_inj {m n : ℕ} (hm : m < D.period i) (hn : n < D.period i) (h : (D.next ^ m) i = (D.next ^ n) i) :
    m = n :=
  iterate_injOn_Iio_minimalPeriod hm hn h

theorem period_le : D.period i ≤ D.count := minimalPeriod_le_card.trans_eq (Fintype.card_fin _)

theorem period_next_pow (k : ℕ) : D.period ((D.next ^ k) i) = D.period i :=
  minimalPeriod_apply_iterate (D.next.injective.mem_periodicPts i) k

@[simp] theorem iterate_zero : D.iterate i 0 = 1 := rfl

theorem iterate_succ (n : ℕ) : D.iterate i (n + 1) = D.map ((D.next ^ n) i) * D.iterate i n := rfl

@[simp] theorem iterate_one : D.iterate i 1 = D.map i := by simp [iterate_succ]

theorem iterate_add (m n : ℕ) : D.iterate i (m + n) = D.iterate ((D.next ^ n) i) m * D.iterate i n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iterate_succ, iterate_succ, ih, mul_assoc, pow_add, Perm.mul_apply]

theorem firstReturn_mul_iterate (n : ℕ) :
    D.firstReturn ((D.next ^ n) i) * D.iterate i n = D.iterate i n * D.firstReturn i := by
  rw [firstReturn, ← iterate_add, period_next_pow, add_comm, iterate_add, next_pow_period, firstReturn]

namespace Valid

variable {D} (h : D.Valid)
include h

theorem isLift_iterate : ∀ n, IsLift (D.piece i) (D.piece ((D.next ^ n) i)) (D.iterate i n).1
  | 0 => .one _
  | n + 1 => by
    rw [pow_succ']
    exact (h.isLift _).mul (isLift_iterate n)

theorem isLift_firstReturn : IsLift (D.piece i) (D.piece i) (D.firstReturn i).1 := by
  simpa [firstReturn] using h.isLift_iterate i (D.period i)

/-- The first-return maps of the pieces in one orbit are conjugate. -/
theorem conjugates_iterate (n : ℕ) : Conjugates (D.piece i) (D.piece ((D.next ^ n) i)) (D.iterate i n).1
    (D.firstReturn i).1 (D.firstReturn ((D.next ^ n) i)).1 := by
  refine ⟨h.isLift_iterate i n, ?_⟩
  rw [← Subgroup.coe_mul, ← firstReturn_mul_iterate]
  simp

theorem conjugates_map :
    Conjugates (D.piece i) (D.piece (D.next i)) (D.map i).1 (D.firstReturn i).1 (D.firstReturn (D.next i)).1 := by
  simpa using h.conjugates_iterate i 1

theorem pieceOf_act_pow (x : Fin D.ends) : ∀ n : ℕ, D.pieceOf ((D.act ^ n) x) = (D.next ^ n) (D.pieceOf x)
  | 0 => rfl
  | n + 1 => by rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, h.pieceOf_act, pieceOf_act_pow x n]

/-- An end is determined by its piece and its name there. -/
theorem end_ext {x y : Fin D.ends} (piece : D.pieceOf x = D.pieceOf y) (name : D.puncture x = D.puncture y) : x = y :=
  (h.existsUnique_end (D.pieceOf y) (D.cusp y)).unique ⟨piece, name⟩ ⟨rfl, rfl⟩

theorem pieceOf_surjective : Function.Surjective D.pieceOf := fun i =>
  (h.existsUnique_end i ⊤).exists.imp fun _ => And.left

end Valid

end Dissection

end MappingClasses
