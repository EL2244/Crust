import OneWayActions.Towers.Linear.ShortLists
import OneWayActions.Towers.Nested
import Shared.LinearAlgebra.Logb

/-!
# The linear tower

Level `j` is a linear hash of about `j` bits (Section 7.2). Its samples are fair by Lemma 7.1, and have short lists by
Lemma 7.2. It remains to put in the numbers.
-/

noncomputable section
namespace OneWayActions
open Matrix
open Fintype (card)

/-- The probability of a false winner for linear hashes, if the lists have `N` members and the chances `x` and `y` of a
linear dependence are about `1 / N ^ 3`. -/
theorem linear_errors_le {θ N c x y : ℝ} (pos : 0 < θ) (le_one : θ ≤ 1) (long : 1 ≤ N) (loss : 1 ≤ c) (first : x ≤ c / N ^ 3)
    (second : y ≤ c / N ^ 3) :
    (1 / N + (4 / (1 / N)) ^ 2 * x) / (θ / 4) ^ 4 + y * 2 ^ 2 / (θ / 4) ^ 2 + 1 / (1 / N) * (y * 2 ^ 2) / (θ / 2) ^ 2 ≤
      5000 * c / (θ ^ 4 * N) := by
  have : 0 < N := by linarith
  have : 0 < c := by linarith
  calc _ ≤ (c / N + (4 / (1 / N)) ^ 2 * (c / N ^ 3)) / (θ / 4) ^ 4 + c / N ^ 3 * 2 ^ 2 / (θ / 4) ^ 2 +
        1 / (1 / N) * (c / N ^ 3 * 2 ^ 2) / (θ / 2) ^ 2 := by gcongr
    _ = (4352 + 64 * θ ^ 2 / N ^ 2 + 16 * θ ^ 2 / N) * c / (θ ^ 4 * N) := by
        field_simp
        ring
    _ ≤ (4352 + 64 * 1 ^ 2 / 1 ^ 2 + 16 * 1 ^ 2 / 1) * c / (θ ^ 4 * N) := by gcongr
    _ ≤ _ := by
        gcongr
        norm_num

/-- A hash with `N` values gives a position the share `1 / N` by chance. That is well below the shares in a tower. -/
theorem two_div_le_half {θ N : ℝ} (pos : 0 < θ) (one_le : 1 ≤ N) (large : 10 ^ 4 ≤ θ ^ 2 * N) : 2 / N ≤ θ / 2 := by
  have square : (4 : ℝ) ^ 2 ≤ (θ * N) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ one_le two_ne_zero) (sq_nonneg θ)]
  rw [div_le_div_iff₀ (by linarith) two_pos]
  linarith [(abs_le_of_sq_le_sq' square (mul_nonneg pos.le (by linarith))).2]

/-- The chance of a linear dependence, over a field of size `q`, if `m` rows are worth about `3 g` bits more than `ρ`. -/
theorem dependence_le {q ρ m g k : ℕ} (pos : 0 < q) (gap : q ^ ρ * 2 ^ (3 * g) ≤ q * q ^ m) (le : k ≤ 4 + ρ) :
    (q : ℝ) ^ k / q ^ m ≤ q ^ 5 / (2 ^ g) ^ 3 := by
  have cross : q ^ k * (2 ^ g) ^ 3 ≤ q ^ 5 * q ^ m :=
    calc _ ≤ q ^ (4 + ρ) * (2 ^ g) ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos le)
      _ = q ^ 4 * (q ^ ρ * 2 ^ (3 * g)) := by rw [pow_add, pow_mul', mul_assoc]
      _ ≤ _ := (Nat.mul_le_mul_left _ gap).trans_eq (by ring)
  rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 pos) m) (by positivity)]
  exact_mod_cast cross

variable (F ι : Type) [Field F] [Fintype F] [Fintype ι]

/-- Linear hashes are nested, if the short one has `j` bits and the long one about `3 g` bits more. -/
theorem nested_linearHash {ρ m j g : ℕ} (rows : 2 ^ j ≤ card F ^ ρ) (gap : card F ^ ρ * 2 ^ (3 * g) ≤ card F * card F ^ m) :
    (linearHash F ι ρ).Nested (linearHash F ι m) j g (5000 * card F ^ 5) := by
  have one_le : (1 : ℝ) ≤ card F := Nat.one_le_cast.2 Fintype.card_pos
  have dependent {k : ℕ} := dependence_le (k := k) Fintype.card_pos gap
  have fair := isFair_combineRows (F := F) (ι := ι) ρ m
  refine ⟨combineRows ρ, refines_combineRows ρ m, fair.mono ?_, fun θ pos large => ?_⟩
  · push_cast
    rw [pow_mul', mul_div_assoc]
    linarith [dependent (k := ρ + 1) (by omega), fair.nonneg]
  have enough : 2 / card F ^ ρ ≤ θ / 2 :=
    two_div_le_half pos (one_le_pow₀ one_le) (large.trans (mul_le_mul_of_nonneg_left (mod_cast rows) (sq_nonneg θ)))
  have long : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  have lists := hasShortLists_linearHash (ι := ι) (μ := 1 / 2 ^ g) pos enough (by positivity)
    ((div_le_one (by positivity)).2 long) m
  refine (lists.noFalseWinner (refines_combineRows ρ m) fair pos).mono (div_nonneg (Nat.cast_nonneg _) (by positivity))
    fun le_one => ?_
  push_cast
  exact linear_errors_le pos le_one long (one_le_pow₀ one_le) (dependent (by omega)) (dependent (by omega))

/-- The number of rows at level `j`: a fixed number `base`, and then as few as make up `j` bits. -/
def rowsAt (base j : ℕ) : ℕ := base + Nat.clog (card F) (2 ^ j)

/-- Over `𝔽₂` each row is one bit. -/
theorem rowsAt_two (base j : ℕ) : rowsAt (ZMod 2) base j = base + j := by
  rw [rowsAt, ZMod.card, Nat.clog_pow 2 j one_lt_two]

theorem rowsAt_le_iff {base j k : ℕ} : rowsAt F base j ≤ base + k ↔ 2 ^ j ≤ card F ^ k := by
  rw [rowsAt, Nat.add_le_add_iff_left, Nat.clog_le_iff_le_pow Fintype.one_lt_card]

theorem two_pow_le_pow_rowsAt (base j : ℕ) : card F ^ base * 2 ^ j ≤ card F ^ rowsAt F base j := by
  rw [rowsAt, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog Fintype.one_lt_card _)

theorem pow_rowsAt_le (base j : ℕ) :
    card F ^ rowsAt F base j ≤ card F ^ base * (card F * 2 ^ j) := by
  rw [rowsAt, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_clog_lt_mul Fintype.one_lt_card (Nat.two_pow_pos j)).le

theorem two_pow_le_card_pow_rowsAt (base j : ℕ) : 2 ^ j ≤ card F ^ rowsAt F base j :=
  (Nat.le_mul_of_pos_left _ (Nat.pow_pos Fintype.card_pos)).trans (two_pow_le_pow_rowsAt F base j)

/-- **The linear tower** (Section 7.2), on vectors. For matrices, take `(linearTower F ι base height).tuples r`. -/
@[reducible] def linearTower (base height : ℕ) : Tower (ι → F) where
  level j := linearHash F ι (rowsAt F base j)
  height := height
  loss := 5000 * card F ^ 5
  separates j _ := (separates_linearHash _).mono <|
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast two_pow_le_card_pow_rowsAt F base j)
  nested j j' g gap _ _ := nested_linearHash F ι (two_pow_le_card_pow_rowsAt F base j) <|
    calc _ ≤ card F ^ base * (card F * 2 ^ j) * 2 ^ (3 * g) := Nat.mul_le_mul_right _ (pow_rowsAt_le F base j)
      _ = card F * (card F ^ base * 2 ^ (j + 3 * g)) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos gap)).trans (two_pow_le_pow_rowsAt F base j'))

end OneWayActions
