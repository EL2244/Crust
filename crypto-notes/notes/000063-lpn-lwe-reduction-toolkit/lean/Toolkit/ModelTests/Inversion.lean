import Toolkit.Background.Matrices.LocalRings
import Toolkit.Background.Programs.Rules
/-! In a finite local ring an inverse is a power, so it takes only a logarithmic number of multiplications. -/
namespace Toolkit.Inversion
open Classical
variable {B : Operations} {R : Type} [CommRing R] [Finite R] {ρ : ℕ}

/-- Square and multiply. -/
theorem power_program [Arith B R] (bits : ℕ) {k : ℕ} (pos : 0 < k) (small : k < 2 * 2 ^ bits) :
    Computes B (fun x : R => x ^ k) (2 * bits) := by
  induction bits generalizing k with
  | zero => exact Computes.id.congr fun x => by rw [show k = 1 by omega, pow_one]
  | succ bits ih =>
    by_cases one : k = 1
    · exact (Computes.id.congr fun x => by rw [one, pow_one]).le (Nat.zero_le _)
    have half := ih (k := k / 2) (by omega) (by omega)
    have square : Computes B (fun x : R => x ^ (k / 2) * x ^ (k / 2)) _ := Program.call (Computes.id.mul Computes.id) half
    rcases Nat.mod_two_eq_zero_or_one k with even | odd
    · exact (square.congr fun x => by rw [← pow_add]; congr 1; omega).le (by omega)
    · exact ((square.mul Computes.id).congr fun x => by rw [← pow_add, ← pow_succ]; congr 1; omega).le (by omega)

/-- If `x` is not a unit, then all `1 - x ^ (i + 1)` are units. Two of them are equal, and so a power of `x` vanishes. -/
theorem nonunit_pow (res : LocalWithResidue R ρ) {x : R} (nonunit : ¬ IsUnit x) : x ^ Nat.card Rˣ = 0 := by
  obtain ⟨_, -⟩ := res
  have unit (i : ℕ) : IsUnit (1 - x ^ (i + 1)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mt isUnit_pow_succ_iff.1 nonunit)
  have := Fintype.ofFinite Rˣ
  obtain ⟨i, j, lt, same⟩ : ∃ i j : Fin (Nat.card Rˣ + 1), i < j ∧ (unit i).unit = (unit j).unit := by
    obtain ⟨i, j, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Nat.card Rˣ + 1) => (unit i).unit) (by simp)
    exact (lt_or_gt_of_ne ne).elim (⟨i, j, ·, same⟩) (⟨j, i, ·, same.symm⟩)
  obtain ⟨d, apart⟩ := Nat.exists_eq_add_of_lt (show i.val < j.val from lt)
  have same : 1 - x ^ (i.val + 1) = 1 - x ^ (j.val + 1) := congrArg Units.val same
  rw [apart] at same
  exact pow_eq_zero_of_le (m := i.val + 1) (by omega) ((unit d).mul_right_eq_zero.1 (by linear_combination -same))

theorem inverse_eq_pow (res : LocalWithResidue R ρ) (x : R) : Ring.inverse x = x ^ (2 * Nat.card Rˣ - 1) := by
  have pos := Nat.card_pos (α := Rˣ)
  by_cases unit : IsUnit x
  · obtain ⟨u, rfl⟩ := unit
    rw [Ring.inverse_unit, ← Units.val_pow_eq_pow_val]
    refine congrArg Units.val (inv_eq_of_mul_eq_one_left ?_)
    rw [← pow_succ, show 2 * Nat.card Rˣ - 1 + 1 = Nat.card Rˣ * 2 by omega, pow_mul, pow_card_eq_one', one_pow]
  · rw [Ring.inverse_non_unit x unit, pow_eq_zero_of_le (by omega) (nonunit_pow res unit)]

/-- Ring arithmetic alone inverts, at two steps for each bit of an element. -/
theorem inverts [Arith B R] (res : LocalWithResidue R ρ) {bits : ℕ} (size : Nat.card R ≤ 2 ^ bits) :
    Inverts B R (2 * bits) := by
  have pos := Nat.card_pos (α := Rˣ)
  have fewer : Nat.card Rˣ ≤ Nat.card R := Nat.card_le_card_of_injective Units.val Units.val_injective
  exact (power_program bits (by omega) (by omega)).congr (inverse_eq_pow res)

end Toolkit.Inversion
