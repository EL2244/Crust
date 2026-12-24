import ShannonKEM.DecryptionFailures.PackedTables.Convolution
/-! This file defines `Cdf`, which bounds the distribution function of a random variable `X` by that
of a table of masses. The main result, `abel`, shows that such a bound is preserved when both
distributions are convolved with a nonnegative, nondecreasing function, such as the distribution
function of an independent summand. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Counting ShannonKEM.Tables.Metrics Packed
variable {Ω κ : Type} {N n : ℕ} {P : ℕ → ℚ} {x y : ℕ → ℕ} {σ τ : ℚ}
/-- `P` is nonnegative and nondecreasing, as a distribution function is. -/
def Rise (P : ℕ → ℚ) : Prop := (∀ i, 0 ≤ P i) ∧ ∀ i j, i ≤ j → P i ≤ P j
/-- `P` shifted up by `a`. For a distribution function, this adds `a` to the random variable. -/
def sh (P : ℕ → ℚ) (a i : ℕ) : ℚ := if i < a then 0 else P (i - a)
theorem rise1 : Rise fun _ => 1 := ⟨fun _ => (by decide : (0 : ℚ) ≤ 1), fun _ _ _ => Rat.le_refl⟩
/-- Shifting keeps a function nonnegative and nondecreasing. -/
theorem Rise.sh (h : Rise P) (a : ℕ) : Rise (sh P a) := by
  have z (i) : 0 ≤ NoiseLaw.sh P a i := by unfold NoiseLaw.sh; split; exact Rat.le_refl; exact h.1 _
  refine ⟨z, fun i j q => ?_⟩
  rw [NoiseLaw.sh]; split
  · exact z j
  · rw [NoiseLaw.sh, ite_eq_right (by omega)]; exact h.2 _ _ (by omega)
/-- The constant 1, shifted, is the distribution function of the constant `a`. -/
theorem sh_ind (a i : ℕ) : sh (fun _ => 1) a i = ind (a ≤ i) := by
  unfold sh; split
  · exact (ind_neg (by omega)).symm
  · exact (ind_pos (by omega)).symm
theorem sh_add (a c i : ℕ) : sh P (a + c) i = sh (sh P c) a i := by
  by_cases q : i < a
  · rw [sh, sh, ite_eq_left q, ite_eq_left (by omega)]
  · rw [sh, sh, ite_eq_right q, sh, Nat.sub_sub]; exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
/-- A shifted function is a step of height `P 0`, plus the shifted rest. This is one step of
summation by parts. -/
theorem sh_succ (a i : ℕ) : sh P a (i + 1) = P 0 * sh (fun _ => 1) a (i + 1) + sh (fun j => P (j + 1) - P 0) a i := by
  unfold sh
  by_cases c : i < a
  · by_cases c' : i + 1 < a
    · simp only [ite_eq_left c, ite_eq_left c']; keep; lin
    · simp only [ite_eq_left c, ite_eq_right c', show i + 1 - a = 0 by omega]; keep; lin
  · simp only [ite_eq_right c, ite_eq_right (show ¬ i + 1 < a by omega), show i + 1 - a = i - a + 1 by omega]; keep; lin
theorem sh_zero (a : ℕ) : sh P a 0 = P 0 * sh (fun _ => 1) a 0 := by unfold sh; split; exact (Rat.mul_zero _).symm; rw [Nat.zero_sub, Rat.mul_one]
/-- The convolution of the first `n` masses `x` with the function `P`. -/
def cr (x : ℕ → ℕ) (n : ℕ) (P : ℕ → ℚ) (i : ℕ) : ℚ := ∑ j ∈ Finset.range n, x j * sh P j i
/-- Convolving with masses keeps a function nonnegative and nondecreasing. -/
theorem Rise.cr (h : Rise P) : Rise (cr x n P) :=
  ⟨fun i => Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) ((h.sh j).1 i),
    fun i j q => sum_range_le n fun a _ => mul_le_mul_of_nonneg_left ((h.sh a).2 i j q) Rat.natCast_nonneg⟩
/-- If the table `y` bounds `P` at the scale `σ`, the same holds after both are convolved with `x`. -/
theorem cr_le (h : ∀ i, i < N → P i * σ ≤ y i) (i : ℕ) (q : i < N) : cr x n P i * σ ≤ cv x y n i := by
  rw [cv, ns_eq, cr, Rat.mul_comm, Finset.mul_sum]
  refine sum_range_le _ fun j _ => ?_
  unfold sh; split
  · simp
  · rw [Rat.natCast_mul, Rat.mul_comm σ, Rat.mul_assoc]; exact mul_le_mul_of_nonneg_left (h _ (by omega)) Rat.natCast_nonneg
/-- Convolving with a table of ones gives at most the partial sums of `x`. -/
theorem cv_le (i : ℕ) : (cv x (un N) n i : ℚ) ≤ cr x n (fun _ => 1) i := by
  rw [cv, ns_eq, cr]
  refine sum_range_le _ fun j _ => ?_
  unfold sh; split
  · simp
  · rw [Rat.natCast_mul]; exact mul_le_mul_of_nonneg_left (by show _ ≤ (1 : ℚ); unfold un; split <;> decide +kernel) Rat.natCast_nonneg
/-- At every point below `N`, the distribution function of `X` is at most that of the masses
`x j / σ` for `j < n`. -/
def Cdf (X : Ω → ℕ) (σ : ℚ) (x : ℕ → ℕ) (n N : ℕ) : Prop := ∀ i, i < N → (avg fun ω => sh (fun _ => 1) (X ω) i) * σ ≤ cr x n (fun _ => 1) i
/-- Abel's summation by parts: a bound on the distribution function of `X` is kept when both sides
are convolved with a nonnegative, nondecreasing `P`. -/
theorem abel {X : Ω → ℕ} (c : Cdf X σ x n N) : ∀ i P, Rise P → i < N → (avg fun ω => sh P (X ω) i) * σ ≤ cr x n P i
  | 0, P, h, q => by
    have right : cr x n P 0 = P 0 * cr x n (fun _ => 1) 0 := by
      rw [cr, cr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [sh_zero (P := P)]; ring
    rw [avg_congr fun ω => sh_zero (X ω), avg_mul, right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (c 0 q) (h.1 0)
  | i + 1, P, h, q => by
    have right : cr x n P (i + 1) =
        P 0 * cr x n (fun _ => 1) (i + 1) + cr x n (fun j => P (j + 1) - P 0) i := by
      rw [cr, cr, cr, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [sh_succ (P := P)]; ring
    have rest := abel c i (fun j => P (j + 1) - P 0)
      ⟨fun j => sub_nonneg.2 (h.2 _ _ (by omega)), fun a b _ => sub_le_sub_right (h.2 _ _ (by omega)) _⟩
      (by omega)
    rw [avg_congr fun ω => sh_succ (X ω) i, avg_add, avg_mul, right]
    linarith [mul_le_mul_of_nonneg_left (c _ q) (h.1 0)]
end ShannonKEM.NoiseLaw
