import ShiftConjugacy.Arithmetic.ModuloRadical
import ShiftConjugacy.Arithmetic.SmallLifts
/-!
# Small isomorphisms in any order

Make the isomorphism small modulo the radical (`ModuloRadical`), and take a small lift (`SmallLifts`). The lift differs
from what it should be by a unipotent element, and this lies in the subgroup (`FiniteIndex`).
-/
namespace ShiftConjugacy.Arithmetic
open Matrix
open scoped Nat
variable {V : Type} [Fintype V] [DecidableEq V] {O : Order V} {e e' u v x x' y : O.ring} {n s l L : ℕ}
  {H : Submonoid O.ring}

/-- Bounds the second member of a pair, when `s` bounds the first and `L` the lag. -/
def partnerBound (n s L : ℕ) : ℕ := solutionBound n (n + n * s + (n * n + 1) ^ L + (n * n + n * n)) 1

/-- The lag of a pair that is made from two lifts with the denominator a^i. -/
def lagBound (n i : ℕ) : ℕ := (i + i + 1) * n + (i + i + 1) * n

/-- Bounds both members and the lag. -/
def pairBound (n s L : ℕ) : ℕ := s + L + partnerBound n s L

/-- Bounds the isomorphism and its inverse in the quotient. -/
def frameBound (c : ℕ) : ℕ := quotientBound c + inverseBound (quotientBound c + c)

/-- Bounds the lifted pair, when `n` bounds the order and `c` its basis. -/
def liftedBound (n c : ℕ) : ℕ :=
  pairBound n (liftBound n c (frameBound c) (n ! * n !)) (lagBound n (periodBound n c (frameBound c) (n ! * n !)))

/-- The bound for an order of size `n` and a subgroup of index `n`. -/
def orderBound (n : ℕ) : ℕ := liftedBound n (basisBound (vectorBound n))

namespace Order

/-- The inverse is a solution of linear equations, so it can be taken small. -/
theorem SizeLE.exists_small_partner (size : O.SizeLE n) (he : EntriesLE n e.val) (he' : EntriesLE n e'.val)
    (pair : IsPair O.a e e' x y l) (hx : EntriesLE s x.val) (le : l ≤ L) :
    ∃ y', IsPair O.a e e' x y' l ∧ EntriesLE (partnerBound n s L) y'.val := by
  have hV := size.card_le
  obtain ⟨z, small, solves⟩ :=
    size.exists_small_solution (t := n + n * s + (n * n + 1) ^ L + (n * n + n * n)) (by omega) one_pos y
  have power {w : O.ring} (h : w = O.a ^ l) : EntriesLE ((n * n + 1) ^ L) w.val :=
    h ▸ entriesLE_mono (entriesLE_pow hV size.a_le l) (by gcongr <;> omega)
  have mul : x * z = 0 := Subtype.ext <|
    solves (x.val * ·) ((Tame.mul_left hV hx).mono (by omega)) (entriesLE_mono (power pair.mul) (by omega))
  have mul' : z * x = 0 := Subtype.ext <|
    solves (· * x.val) ((Tame.mul_right hV hx).mono (by omega)) (entriesLE_mono (power pair.mul') (by omega))
  have back : e' * z = z * e := Subtype.ext <| sub_eq_zero.1 <|
    solves (fun Z => e'.val * Z - Z * e.val) (((Tame.mul_left hV he').sub (Tame.mul_right hV he)).mono (by omega)) <| by
      simpa only [show e'.val * y.val = y.val * e.val from congrArg Subtype.val pair.back, sub_self] using
        entriesLE_zero
  rw [one_smul] at small
  exact ⟨y - z, ⟨pair.forth, by rw [mul_sub, sub_mul, back, pair.back], by rw [mul_sub, mul, sub_zero, pair.mul],
    by rw [sub_mul, mul', sub_zero, pair.mul']⟩, small⟩

/-- Isomorphisms that are congruent modulo n!² are equal modulo a subgroup of index at most `n`. -/
theorem Congruent.mul_mem (h : O.Congruent (n ! * n !) x' x) (index : IndexLE O.a e H n) (forth : e * x' = x' * e')
    (pair : IsPair O.a e e' x y l) : x' * y ∈ H := by
  obtain ⟨k, k', z, radical, eq⟩ := h
  have commute : Commute e (x' * y) := intertwine_mul forth pair.back
  replace eq : O.a ^ k * (x' * y) = O.a ^ (k' + l) + (n ! * n !) • (z * y) := by
    rw [← mul_assoc, eq, add_mul, mul_assoc, pair.mul, pow_add, smul_mul_assoc]
  refine index.cancel commute (eq ▸ index.unipotent_mem ?_ ⟨_, (radical.mul_right y).nilpotent le_rfl⟩ _)
  -- It remains that z y commutes with e. Its multiple does, and the ring has no torsion.
  have multiple := (((O.central e).pow_left k).symm.mul_right commute).sub_right ((O.central e).pow_left (k' + l)).symm
  rw [eq, add_sub_cancel_left, commute_iff_eq, mul_smul_comm, smul_mul_assoc] at multiple
  exact Subtype.ext <| Matrix.ext fun i j =>
    nsmul_right_injective (n := n ! * n !) (by positivity) (congrArg (·.val i j) multiple)

/-- **Modulo a subgroup of bounded index, every isomorphism between two idempotents of Λ[1/a] is small.** -/
theorem SizeLE.exists_small_pair (size : O.SizeLE n) (index : IndexLE O.a e H n) (idem : IsIdempotentElem e)
    (idem' : IsIdempotentElem e') (he : EntriesLE n e.val) (he' : EntriesLE n e'.val) (pair : IsPair O.a e e' u v l) :
    ∃ u' v' l', IsPair O.a e e' u' v' l' ∧
      EntriesLE (orderBound n) u'.val ∧ EntriesLE (orderBound n) v'.val ∧ l' ≤ orderBound n ∧ u' * v ∈ H := by
  obtain ⟨ι, _, _, b, basis⟩ := size.exists_small_basis
  unfold orderBound
  generalize basisBound (vectorBound n) = c at basis
  -- In the quotient, h u and its inverse are small.
  obtain ⟨h, mem, f, lifts, small⟩ := basis.exists_small_image index idem he he' pair
  obtain ⟨h', mem', k, unit⟩ := index.inverse h mem
  have moved := unit.trans O.central pair
  obtain ⟨j, lifts'⟩ := lifts.inv moved.mul
  -- Lift both. The lifts are inverse modulo the radical, so the first has an inverse with a bounded lag.
  obtain ⟨i, le, lift⟩ := basis.exists_small_lift (Nat.mul_pos n.factorial_pos n.factorial_pos) (frameBound c)
  obtain ⟨x, forth, entries, hx, congruent⟩ :=
    lift idem idem' he he' moved.forth lifts (small.mono (Nat.le_add_right ..))
  obtain ⟨y, -, -, hy, -⟩ := lift idem' idem he' he (intertwine_mul ((O.central e').pow_left j).symm moved.back) lifts'
    ((Small.inv (small.mono (Nat.le_add_right _ c)) (basis.card_le.trans (Nat.le_add_left ..))).mono
      (Nat.le_add_left ..))
  obtain ⟨_, inverse⟩ := b.exists_pair_of_right (y := y) (l := i + i) size.card_le forth
    (by rw [map_mul, hx, hy, (lifts'.central.pow_left i).mul_mul_mul_comm, Units.mul_inv, one_mul, pow_add])
    (by rw [map_mul, hx, hy, (lifts.central.pow_left i).mul_mul_mul_comm, Units.inv_mul, one_mul, pow_add])
  have lag : lagBound n i ≤ lagBound n (periodBound n c (frameBound c) (n ! * n !)) := by unfold lagBound; gcongr
  obtain ⟨y, inverse, entries'⟩ := size.exists_small_partner he he' inverse entries lag
  unfold liftedBound pairBound
  refine ⟨x, y, _, inverse, entriesLE_mono entries (by omega), entriesLE_mono entries' (by omega),
    lag.trans (by omega), ?_⟩
  -- The lift is congruent to h u, so it lies in the same coset as u.
  refine index.cancel (k := k) (intertwine_mul forth pair.back) ?_
  rw [(O.central _).pow_left, ← unit.mul', ← mul_assoc, mul_assoc x]
  exact mul_mem (congruent.mul_mem index forth moved) mem

end Order
end ShiftConjugacy.Arithmetic
