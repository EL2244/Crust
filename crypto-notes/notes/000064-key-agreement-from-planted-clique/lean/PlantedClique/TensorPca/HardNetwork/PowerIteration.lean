import PlantedClique.TensorPca.Solvers
import Shared.LinearAlgebra.OperatorNorm

/-!
# Power iteration

If a matrix is within one percent of a multiple of `v vᵀ`, then the longest column of a high power of it is aligned with
`v`. For a matrix of integers a small circuit computes that column exactly.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Complexity Finset Matrix

variable {m Z : ℕ}

/-! ## Convergence -/

/-- How far `y` lies outside a narrow cone around the line of the unit vector `v`. Inside it, this is negative. -/
def excess (v y : Fin m → ℝ) : ℝ := l2Norm y - 1.05 * |v ⬝ᵥ y|

/-- On a unit vector, the quadratic form of a matrix is at most `m` times the length of its longest column. -/
theorem abs_form_le_longest {P : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ} {j : Fin m} (unit : l2Norm v = 1)
    (longest : ∀ i, l2Norm (P.col i) ≤ l2Norm (P.col j)) : |v ⬝ᵥ P *ᵥ v| ≤ m * l2Norm (P.col j) := by
  have each (i : Fin m) : |(v ⬝ᵥ P.col i) * v i| ≤ l2Norm (P.col j) := by
    grw [abs_mul, abs_dotProduct_le, abs_apply_le_l2Norm v i, unit, longest, one_mul, mul_one]
  calc |v ⬝ᵥ P *ᵥ v| = |∑ i, (v ⬝ᵥ P.col i) * v i| := congrArg _ (dotProduct_mulVec v P v)
    _ ≤ _ := by grw [abs_sum_le_sum_abs, each, Fin.sum_const, nsmul_eq_mul]

/-- After `m + 3` steps, growth at the rate `|t| / 2` is far ahead of growth at the rate `|t| / 25`. -/
private theorem slow_le_fast (m : ℕ) (t : ℝ) : m * (400 * (|t| / 25) ^ (m + 3)) ≤ (|t| / 2) ^ (m + 3) := by
  have steps : (m : ℝ) ≤ 12.5 ^ m := by
    linarith [one_add_mul_sub_le_pow (a := (12.5 : ℝ)) (by norm_num) m, m.cast_nonneg (α := ℝ)]
  rw [show |t| / 2 = 12.5 * (|t| / 25) by ring, mul_pow 12.5, ← mul_assoc, pow_add 12.5]
  gcongr
  norm_num

section

variable {B : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ} {t : ℝ} (unit : l2Norm v = 1)
  (near : (B - t • vecMulVec v v).opNorm ≤ |t| / 100)

include unit near

/-- The matrix stretches the component along `v` by `t`, and does little else. -/
theorem mulVec_bounds (y : Fin m → ℝ) : l2Norm (B *ᵥ y) ≤ |t| * (|v ⬝ᵥ y| + l2Norm y / 100) ∧
    |t| * (|v ⬝ᵥ y| - l2Norm y / 100) ≤ |v ⬝ᵥ B *ᵥ y| := by
  have error : l2Norm (B *ᵥ y - (t * v ⬝ᵥ y) • v) ≤ |t| / 100 * l2Norm y := by
    grw [← near, ← l2Norm_mulVec_le, sub_mulVec, smul_mulVec, rankOne_mulVec, smul_smul]
  have length := (l2Norm_sub_l2Norm_le _ _).trans error
  have along := abs_dotProduct_le v (B *ᵥ y - (t * v ⬝ᵥ y) • v)
  rw [l2Norm_real_smul, unit, abs_mul] at length
  rw [dotProduct_sub, dotProduct_smul, dotProduct_self_of_unit unit, unit, smul_eq_mul, mul_one, abs_sub_comm] at along
  exact ⟨by linarith, by linarith [abs_sub_abs_le_abs_sub (t * v ⬝ᵥ y) (v ⬝ᵥ B *ᵥ y), abs_mul t (v ⬝ᵥ y)]⟩

/-- The excess grows slowly. -/
theorem excess_pow_le (y : Fin m → ℝ) (L : ℕ) : excess v ((B ^ L) *ᵥ y) ≤ (|t| / 25) ^ L * excess v y := by
  induction L generalizing y with
  | zero => simp
  | succ L ih =>
    grw [pow_succ, ← mulVec_mulVec, ih, pow_succ, mul_assoc]
    gcongr _ * ?_
    obtain ⟨length, along⟩ := mulVec_bounds unit near y
    unfold excess
    linarith [mul_nonneg (abs_nonneg t) (l2Norm_nonneg y), mul_nonneg (abs_nonneg t) (abs_nonneg (v ⬝ᵥ y))]

/-- The vector `v` stays in the cone, and grows quickly. -/
theorem le_dotProduct_pow (L : ℕ) : (|t| / 2) ^ L ≤ |v ⬝ᵥ (B ^ L) *ᵥ v| := by
  induction L with
  | zero => simp [dotProduct_self_eq_l2Norm_sq, unit]
  | succ L ih =>
    have inside : excess v ((B ^ L) *ᵥ v) ≤ 0 := (excess_pow_le unit near v L).trans <|
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num [excess, dotProduct_self_eq_l2Norm_sq, unit])
    grw [pow_succ' B, ← mulVec_mulVec, ← (mulVec_bounds unit near _).2, pow_succ', div_mul_eq_mul_div, mul_div_assoc]
    gcongr _ * ?_
    unfold excess at inside
    linarith [abs_nonneg (v ⬝ᵥ (B ^ L) *ᵥ v)]

/-- So the longest column of a high power is long, and nearly in the cone. -/
theorem longest_column {j : Fin m} (longest : ∀ i, l2Norm ((B ^ (m + 3)).col i) ≤ l2Norm ((B ^ (m + 3)).col j)) :
    (|t| / 2) ^ (m + 3) ≤ m * l2Norm ((B ^ (m + 3)).col j) ∧
      0.95 * l2Norm ((B ^ (m + 3)).col j) ≤ |v ⬝ᵥ (B ^ (m + 3)).col j| := by
  have long := (le_dotProduct_pow unit near (m + 3)).trans (abs_form_le_longest unit longest)
  have start : excess v (Pi.single j 1) ≤ 1 := by
    rw [excess, l2Norm_single, norm_one]
    linarith [abs_nonneg (v ⬝ᵥ Pi.single j 1)]
  have slow : excess v ((B ^ (m + 3)).col j) ≤ (|t| / 25) ^ (m + 3) := by
    grw [← mulVec_single_one, excess_pow_le unit near, start, mul_one]
  -- So its excess is at most 1/400 of its length.
  have small := le_of_mul_le_mul_left ((slow_le_fast m t).trans long) (Nat.cast_pos.2 j.pos)
  rw [excess] at slow
  exact ⟨long, by linarith⟩

end

/-! ## The circuit -/

/-- The entries of a power of a matrix of integers have few digits. -/
theorem abs_pow_entry_le {B : Matrix (Fin m) (Fin m) ℤ} (side : m ≤ Z) (bounded : ∀ i j, |B i j| ≤ Z) (L : ℕ)
    (i j : Fin m) : |(B ^ L) i j| ≤ 2 ^ (2 * Z * L) := by
  induction L generalizing j with
  | zero => by_cases same : i = j <;> simp [same]
  | succ L ih =>
    have digits : (Z : ℤ) ≤ 2 ^ Z := mod_cast Nat.lt_two_pow_self.le
    have each (l : Fin m) : |(B ^ L) i l * B l j| ≤ 2 ^ (2 * Z * L) * 2 ^ Z := by grw [abs_mul, ih, bounded, digits]
    grw [pow_succ, Matrix.mul_apply, abs_sum_le_sum_abs, each, Fin.sum_const, nsmul_eq_mul, side, digits]
    exact le_of_eq (by ring)

/-- The powers of an easy matrix of integers are easy: write each one out in binary before computing the next. -/
theorem easyReal_pow_apply : ∃ K : ℕ, ∀ (X : Type) [Bits X] (m L Z : ℕ) (B : X → Matrix (Fin m) (Fin m) ℤ), 2 ≤ Z →
    m ≤ Z → L ≤ Z → (∀ x i j, |B x i j| ≤ Z) → (∀ i j, EasyReal Z fun x => (B x i j : ℝ)) →
      ∀ i j, EasyReal (Z ^ K) fun x => ((B x ^ L) i j : ℝ) := by
  apply Exists.intro
  intro X _ m L Z B large side steps bounded entries i j
  -- All the powers fit into `W` places.
  obtain ⟨W, width⟩ : ∃ W, W = 2 * Z * Z + 1 := ⟨_, rfl⟩
  have exact {t : ℕ} (early : t ≤ L) (x i j) : value (digits W ((B x ^ t) i j)) = (B x ^ t) i j :=
    value_digits_intCast <| (abs_pow_entry_le side (bounded x) t i j).trans_lt <|
      pow_lt_pow_right₀ one_lt_two (width ▸ Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (early.trans steps)))
  -- One circuit multiplies a stored matrix by `B`, and we iterate it.
  have stored (i l : Fin m) := easyReal_value (w := fun p : X × (Fin m → Fin m → Numeral W) => p.2 i l)
    (localCirc_wires (by fun_prop))
  have step := LocalCirc.hasCirc <| .pi fun i => .pi fun j =>
    localCirc_digits W (.sum univ fun l => (stored i l).mul ((entries l j).rewire IsProj.id.fst))
  have power := HasCirc.iterate (st := fun t x (i j : Fin m) => digits W ((B x ^ t) i j)) (n := L) (t := 0)
    (IsProj.const fun i j : Fin m => digits W ((1 : Matrix _ _ ℤ) i j)).hasCirc (fun _ _ => step)
    fun t early x => by simp only [exact early.le, pow_succ, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  refine ((easyReal_value (localCirc_apply (localCirc_apply power.localCirc i) j)).congr
    fun x => (exact le_rfl x i j).symm).mono ?_
  simp only [len_fun, len_prod, len_bool, Fintype.card_fin, width]
  poly_size

/-- The first of the longest columns of a matrix. -/
def longestColumn (P : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℝ :=
  firstValue (fun j => ∀ j', ∑ l, P l j' ^ 2 ≤ ∑ l, P l j ^ 2) (P i)

theorem exists_longestColumn_eq [NeZero m] (P : Matrix (Fin m) (Fin m) ℝ) :
    ∃ j, longestColumn P = P.col j ∧ ∀ j', l2Norm (P.col j') ≤ l2Norm (P.col j) := by
  obtain ⟨j, longest, first⟩ := exists_firstValue (Finite.exists_max fun j => ∑ l, P l j ^ 2)
  exact ⟨j, funext fun i => first (P i), fun j' => by simpa [l2Norm_real] using Real.sqrt_le_sqrt (longest j')⟩

theorem easyReal_longestColumn : ∃ K : ℕ, ∀ (X : Type) [Bits X] (m Z : ℕ) (P : X → Matrix (Fin m) (Fin m) ℝ), 2 ≤ Z →
    m ≤ Z → (∀ i j, EasyReal Z fun x => P x i j) → ∀ i, EasyReal (Z ^ K) fun x => longestColumn (P x) i := by
  classical
  apply Exists.intro
  intro X _ m Z P large side entries i
  unfold longestColumn firstValue
  easy [entries, easy_minimal]

/-- The result of power iteration on a matrix of integers. -/
def powerIteration (B : Matrix (Fin m) (Fin m) ℤ) : Fin m → ℝ := longestColumn ((B ^ (m + 3)).map Int.cast)

/-- **Power iteration is efficient.** -/
theorem easyReal_powerIteration : ∃ K : ℕ, ∀ (X : Type) [Bits X] (m Z : ℕ) (B : X → Matrix (Fin m) (Fin m) ℤ),
    m + 3 ≤ Z → (∀ x i j, |B x i j| ≤ Z) → (∀ i j, EasyReal Z fun x => (B x i j : ℝ)) →
      ∀ i, EasyReal (Z ^ K) fun x => powerIteration (B x) i := by
  obtain ⟨K, powers⟩ := easyReal_pow_apply
  obtain ⟨K', column⟩ := easyReal_longestColumn
  apply Exists.intro
  intro X _ m Z B steps bounded entries i
  obtain ⟨large, side⟩ : 2 ≤ Z ∧ m ≤ Z := by omega
  exact (column X m (Z + Z ^ K) (fun x => (B x ^ (m + 3)).map Int.cast) (by omega) (by omega)
    (fun i j => (powers X m (m + 3) Z B large side steps bounded entries i j).mono (by omega)) i).mono (by poly_size)

/-- **Power iteration is correct:** it finds `v` from a matrix of integers that is close to `t v vᵀ`. -/
theorem wellAligned_powerIteration [NeZero m] {B : Matrix (Fin m) (Fin m) ℤ} {v : Fin m → ℝ} {t : ℝ} (side : m ≤ Z)
    (bounded : ∀ i j, |B i j| ≤ Z) (unit : l2Norm v = 1) (strong : 4 ≤ |t|)
    (near : (B.map Int.cast - t • vecMulVec v v).opNorm ≤ |t| / 100) :
    WellAligned (Z + 2 * Z * (m + 3)) v (powerIteration B) := by
  have cast : (B ^ (m + 3)).map (Int.cast : ℤ → ℝ) = B.map Int.cast ^ (m + 3) := B.map_pow (Int.castRingHom ℝ) _
  have few (L) (le : m ≤ L) : (m : ℝ) ≤ 2 ^ L := mod_cast le.trans Nat.lt_two_pow_self.le
  obtain ⟨j, column, longest⟩ := exists_longestColumn_eq (B.map Int.cast ^ (m + 3))
  obtain ⟨long, aligned⟩ := longest_column unit near longest
  rw [powerIteration, cast, column]
  refine { aligned, long := le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 j.pos), short := ?_ }
  · calc (m : ℝ) * 1 ≤ 2 ^ (m + 3) := (mul_one _).trans_le (few _ (by omega))
      _ ≤ (|t| / 2) ^ (m + 3) := pow_le_pow_left₀ zero_le_two (by linarith) _
      _ ≤ _ := long
  · calc _ ≤ ∑ _i : Fin m, (2 : ℝ) ^ (2 * Z * (m + 3)) := (l2Norm_le_sum_norm _).trans <| sum_le_sum fun i _ => by
          rw [← cast, col_apply, Matrix.map_apply, Real.norm_eq_abs]
          exact_mod_cast abs_pow_entry_le side bounded _ i j
      _ ≤ 2 ^ Z * 2 ^ (2 * Z * (m + 3)) := by simpa using few Z side
      _ = _ := (pow_add _ _ _).symm

end PlantedClique.Pca.HardNetwork
