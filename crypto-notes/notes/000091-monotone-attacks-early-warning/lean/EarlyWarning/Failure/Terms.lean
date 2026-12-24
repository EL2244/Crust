import EarlyWarning.Failure.OneFactor
import EarlyWarning.Failure.Product
import Shared.LinearAlgebra.Numerical

/-!
# The bound on the product, for given weights and overlap

It is never more than `13 ^ J`, and is at most 16 unless a weight is very small or the overlap very large. For the
likely values the kernel evaluates it with natural numbers.
-/

noncomputable section
namespace EarlyWarning.Failure

/-- The bound of Step 3 on the mean of the product of `J` factors, for supports of sizes `m` and `m'` that share `o`
positions. -/
def productBound (m m' o : ℕ) : ℝ := meanPower J (γBar m m' o) (δBar m m' o)

variable {m m' o : ℕ}

theorem miss_nonneg (le : m ≤ n) : (0 : ℝ) ≤ 1 - m / n := sub_nonneg.2 (div_le_one_of_le₀ (Nat.cast_le.2 le) n.cast_nonneg)

theorem η_nonneg (le : m ≤ n) : 0 ≤ η m := pow_nonneg (miss_nonneg le) t

theorem η_anti (h : m ≤ m') (le : m' ≤ n) : η m' ≤ η m := pow_le_pow_left₀ (miss_nonneg le) (by gcongr) t

/-- The ends `γBar ± δBar` are affine functions of four values of `η`. Here their coefficients are rounded. -/
theorem ends_le (fit : m + m' ≤ n) (o : ℕ) :
    10 ^ 10 * (γBar m m' o + δBar m m' o) ≤
      11178051425 + 94856504897 * η (m + m' - o) + 11180011023 * η (m + m' - 2 * o) - 11176603597 * (η m + η m') ∧
    10 ^ 10 * (γBar m m' o - δBar m m' o) ≤
      11178051425 + 117213290125 * η (m + m' - o) - 11176774205 * η (m + m' - 2 * o) - 11176603597 * (η m + η m') := by
  have := η_nonneg (m := m) (by omega)
  have := η_nonneg (m := m') (by omega)
  have := η_nonneg (m := m + m' - o) (by omega)
  have := η_nonneg (m := m + m' - 2 * o) (by omega)
  simp only [γBar, δBar, ζ', ξ, ζ, vanishes, p, q_eq, Nat.cast_ofNat]
  norm_num only
  constructor <;> linarith

/-! ## Rough bounds -/

theorem productBound_le_pow {C : ℝ} (nonneg : 0 ≤ C) (upper : γBar m m' o + δBar m m' o ≤ C)
    (lower : γBar m m' o - δBar m m' o ≤ C) : productBound m m' o ≤ C ^ J := by
  rw [productBound, meanPower]
  linarith [pow_le_pow_left₀ (le_max_left _ _) (max_le nonneg upper) J,
    pow_le_pow_left₀ (le_max_left _ _) (max_le nonneg lower) J]

theorem productBound_le_always (fit : m + m' ≤ n) (o : ℕ) : productBound m m' o ≤ 13 ^ J := by
  have between {a : ℕ} (le : a ≤ n) : 0 ≤ η a ∧ η a ≤ 1 := ⟨η_nonneg le, (η_anti a.zero_le le).trans_eq (by simp [η])⟩
  obtain ⟨_, _⟩ := ends_le fit o
  obtain ⟨_, _⟩ := between (a := m) (by omega)
  obtain ⟨_, _⟩ := between (a := m') (by omega)
  obtain ⟨_, _⟩ := between (a := m + m' - o) (by omega)
  obtain ⟨_, _⟩ := between (a := m + m' - 2 * o) (by omega)
  apply productBound_le_pow <;> linarith

theorem productBound_le_typical (hm : 350 < m ∧ m ≤ 384) (hm' : 350 < m' ∧ m' ≤ 384) (ho : o < 80) :
    productBound m m' o ≤ 16 := by
  have := n_eq
  have full : 0.1 ≤ η 384 := by simp only [η, n_eq, t_eq, Nat.cast_ofNat]; numerical
  have union : η 623 ≤ 0.026 := by simp only [η, n_eq, t_eq, Nat.cast_ofNat]; numerical
  have difference : η 544 ≤ 0.041 := by simp only [η, n_eq, t_eq, Nat.cast_ofNat]; numerical
  obtain ⟨_, _⟩ := ends_le (m := m) (m' := m') (by omega) o
  have := full.trans (η_anti hm.2 (by omega))
  have := full.trans (η_anti hm'.2 (by omega))
  have := (η_anti (m' := m + m' - o) (by omega) (by omega)).trans union
  have := (η_anti (m' := m + m' - 2 * o) (by omega) (by omega)).trans difference
  have := η_nonneg (m := m + m' - 2 * o) (by omega)
  exact (productBound_le_pow (C := 1.2) (by norm_num) (by linarith) (by linarith)).trans (by norm_num [J_eq])

/-! ## The bound in natural numbers -/

/-- `2 ^ 64 η(m)`, rounded down. -/
def ηFloor (m : ℕ) : ℕ := 2 ^ 64 * (n - m) ^ t / n ^ t

theorem ηFloor_spec (le : m ≤ n) : ηFloor m ≤ 2 ^ 64 * η m ∧ 2 ^ 64 * η m ≤ ηFloor m + 1 := by
  have pos : 0 < n := by norm_num [n_eq]
  have quotient : 2 ^ 64 * η m = (2 ^ 64 * (n - m) ^ t : ℕ) / (n ^ t : ℕ) := by
    rw [η, one_sub_div (Nat.cast_ne_zero.2 pos.ne'), div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub le, Nat.cast_ofNat, mul_div_assoc]
  rw [ηFloor, ← Nat.floor_div_eq_div (K := ℝ), ← quotient]
  exact ⟨Nat.floor_le (mul_nonneg (by positivity) (η_nonneg le)), (Nat.lt_floor_add_one _).le⟩

/-- The next two numbers are multiplied by this. -/
def unit : ℕ := 10 ^ 10 * 2 ^ 64

/-- An upper bound on `γBar + δBar`. -/
def upperEnd (m m' o : ℕ) : ℕ :=
  11178051426 * 2 ^ 64 + 94856504897 * ηFloor (m + m' - o) + 11180011023 * ηFloor (m + m' - 2 * o) -
    11176603597 * (ηFloor m + ηFloor m')

/-- An upper bound on `γBar - δBar`. -/
def lowerEnd (m m' o : ℕ) : ℕ :=
  11178051426 * 2 ^ 64 + 117213290125 * ηFloor (m + m' - o) -
    (11176774205 * ηFloor (m + m' - 2 * o) + 11176603597 * (ηFloor m + ηFloor m'))

theorem unit_mul_ends_le (fit : m + m' ≤ n) (o : ℕ) :
    unit * (γBar m m' o + δBar m m' o) ≤ upperEnd m m' o ∧ unit * (γBar m m' o - δBar m m' o) ≤ lowerEnd m m' o := by
  have truncated (a b : ℕ) : (a - b : ℝ) ≤ (a - b : ℕ) := sub_le_iff_le_add.2 (by exact_mod_cast le_tsub_add)
  obtain ⟨_, _⟩ := ends_le fit o
  obtain ⟨_, _⟩ := ηFloor_spec (m := m) (by omega)
  obtain ⟨_, _⟩ := ηFloor_spec (m := m') (by omega)
  obtain ⟨_, _⟩ := ηFloor_spec (m := m + m' - o) (by omega)
  obtain ⟨_, _⟩ := ηFloor_spec (m := m + m' - 2 * o) (by omega)
  rw [upperEnd, lowerEnd, unit]
  refine ⟨le_trans ?_ (truncated _ _), le_trans ?_ (truncated _ _)⟩
  all_goals
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith

/-- A lower bound on how far `productBound` is below 16, multiplied by `2 unit ^ J`. -/
def room (m m' o : ℕ) : ℕ := 32 * unit ^ J - (upperEnd m m' o ^ J + lowerEnd m m' o ^ J)

theorem room_le (fit : m + m' ≤ n) (o : ℕ) : (room m m' o : ℝ) ≤ 2 * unit ^ J * max 0 (16 - productBound m m' o) := by
  have general {u a b : ℕ} {g d : ℝ} (h : u * (g + d) ≤ a ∧ u * (g - d) ≤ b) (j : ℕ) :
      ((32 * u ^ j - (a ^ j + b ^ j) : ℕ) : ℝ) ≤ 2 * u ^ j * max 0 (16 - meanPower j g d) := by
    have power {x : ℝ} {a : ℕ} (h : u * x ≤ a) : u ^ j * max 0 x ^ j ≤ a ^ j := by
      rw [← mul_pow, mul_max_of_nonneg _ _ u.cast_nonneg, mul_zero]
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le a.cast_nonneg h) j
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, meanPower]
    rcases le_total (32 * u ^ j) (a ^ j + b ^ j) with large | small
    · exact le_max_of_le_left (by rw [Nat.sub_eq_zero_of_le large, Nat.cast_zero])
    · refine le_max_of_le_right ?_
      rw [Nat.cast_sub small]
      push_cast
      linarith [power h.1, power h.2]
  rw [room, productBound]
  exact general (unit_mul_ends_le fit o) J

end EarlyWarning.Failure
