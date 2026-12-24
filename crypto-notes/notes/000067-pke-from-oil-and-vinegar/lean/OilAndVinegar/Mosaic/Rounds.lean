import OilAndVinegar.Mosaic.Composition
import OilAndVinegar.Mosaic.OneEncoding
import OilAndVinegar.Mosaic.Parameters

/-!
# The encoding of each round (Section 7.4)

Round `i` needs operators whose outputs have side `μ ^ i ℓ`. Their inputs are larger by a factor `w`, and the relative
rank of the noise grows by about that factor. The constant `c₀` is chosen so that `w` stays far below the gain `ℓ ^ c₁`
of the windows.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter

variable {F : Type} [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] {ops : Operators F} {γ : ℝ}

/-- Operators that shrink only a little give every output side `t`, from an input that is only `w` times as large. -/
theorem Operators.Suitable.with_output {c₀ : ℝ} (h : ops.Suitable γ c₀) (γ_pos : 0 < γ) {w t k : ℕ → ℕ}
    (hw : PTime enc w) (ht : PTime enc t) (hk : PTime enc k) (large : ∀ᶠ n in atTop, n ≤ w n * t n)
    (room : ∀ᶠ n in atTop, (w n * t n : ℝ) ^ c₀ ≤ w n) (few : ∀ᶠ n in atTop, k n ≤ (n : ℝ) ^ γ) :
    HasOperators F (fun n => Fin (w n * t n)) (fun n => Fin (t n)) k := by
  have := h.computable
  have grows : Tendsto (fun n => w n * t n) atTop atTop := tendsto_atTop_mono' _ large tendsto_id
  refine (h.hasOperators (hw.mulNat ht) large ?_).resize (.of_forall fun _ => le_rfl) ?_
  · filter_upwards [few, large] with n few large using few.trans (by gcongr)
  · filter_upwards [room, grows.eventually h.shrink_little, grows.eventually (eventually_gt_atTop 0)]
      with n room shrink pos
    have pos : (0 : ℝ) < w n * t n := by exact_mod_cast pos
    have : (t n : ℝ) ≤ (w n * t n : ℝ) ^ (1 - c₀) := by
      rw [Real.rpow_sub pos, Real.rpow_one, le_div_iff₀' (by positivity)]
      gcongr
    simp only [Fintype.card_fin, ← Nat.cast_le (α := ℝ)]
    rw [Nat.cast_mul] at shrink
    linarith [(t n).cast_nonneg (α := ℝ)]

namespace Mosaic.Parameters
variable (p : Parameters γ)

/-! ## The sizes -/

/-- The side of the grid of one round. -/
def μ (ℓ : ℕ) : ℕ := gridSide p.M p.Q (p.D ℓ) (p.z ℓ)

/-- The number of colors of one round. -/
def k (ℓ : ℕ) : ℕ := colorCount p.M p.Q (p.D ℓ) (p.z ℓ)

/-- The number of blocks along a tile. -/
def P (ℓ : ℕ) : ℕ := tileBlocks p.M (p.z ℓ)

/-- The number of points in the box. -/
def box (ℓ : ℕ) : ℕ := p.M ^ (p.M * p.z ℓ)

theorem computable : PTime enc p.μ ∧ PTime enc p.k ∧ PTime enc p.P ∧ PTime enc p.box := by
  have := p.D_computable
  have := p.z_computable
  have logarithmic (c : ℕ) : PBound enc fun ℓ => 2 ^ (c * p.z ℓ) := p.z_logarithmic.two_pow_of_le_mul c fun _ => le_rfl
  have sets : PTime enc fun ℓ => (p.M * p.z ℓ).choose (p.z ℓ) := .choose (by polytime) p.z_computable (logarithmic _)
  have cells := ptime_const_pow p.Q p.D_computable p.D_logarithmic
  have digits := ptime_const_pow 2 p.z_computable p.z_logarithmic
  exact ⟨cells.mulNat sets, by polytime, ptime_const_pow _ (by polytime) (logarithmic _),
    ptime_const_pow _ (by polytime) (logarithmic _)⟩

theorem μ_pos (ℓ : ℕ) : 0 < p.μ ℓ := gridSide_pos p.two_le_M p.Q_pos

theorem k_pos (ℓ : ℕ) : 0 < p.k ℓ := (choose_mul_pos p.two_le_M).trans_le choose_le_colorCount

theorem P_pos (ℓ : ℕ) : 0 < p.P ℓ := tileBlocks_pos p.two_le_M

theorem grid_pos (ℓ : ℕ) : 0 < p.P ℓ * p.μ ℓ ^ p.T := Nat.mul_pos (p.P_pos ℓ) (Nat.pow_pos (p.μ_pos ℓ))

/-- The grids of the early rounds are no larger than the final one. -/
theorem early_grid_le {i : ℕ} (early : i ≤ p.T) : ∀ᶠ ℓ in atTop, (p.μ ℓ ^ i : ℕ) ≤ (ℓ : ℝ) ^ (3 / γ) := by
  filter_upwards [p.large_grid] with ℓ ⟨_, final⟩
  have smaller : p.μ ℓ ^ i ≤ p.P ℓ * p.μ ℓ ^ p.T :=
    (Nat.pow_le_pow_right (p.μ_pos ℓ) early).trans (Nat.le_mul_of_pos_left _ (p.P_pos ℓ))
  exact (Nat.cast_le.2 smaller).trans final

/-- An operator can take one input for each block of `k ^ j` matrices. -/
theorem few_blocks {j : ℕ} (later : j ≤ p.T) : ∀ᶠ ℓ in atTop, (p.k ℓ ^ j * p.box ℓ ^ 2 : ℕ) ≤ (ℓ : ℝ) ^ γ := by
  filter_upwards [p.few_inputs] with ℓ few
  have fewer : p.k ℓ ^ j * p.box ℓ ^ 2 ≤ p.k ℓ ^ p.T * p.box ℓ ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (p.k_pos ℓ) later)
  exact (Nat.cast_le.2 fewer).trans few

/-- The final colors are few enough for Alice. -/
theorem few_colors : ∀ᶠ ℓ in atTop, (p.P ℓ ^ 2 * p.k ℓ ^ p.T : ℕ) ≤ (ℓ : ℝ) ^ γ := by
  filter_upwards [p.few_blocks le_rfl] with ℓ few
  have fewer : p.P ℓ ^ 2 * p.k ℓ ^ p.T ≤ p.k ℓ ^ p.T * p.box ℓ ^ 2 := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tileBlocks_le p.two_le_M) 2)
  exact (Nat.cast_le.2 fewer).trans few

/-! ## The constant `c₀` -/

/-- The constant of the mosaic lemma. -/
def c₀ : ℝ := p.c₁ / 4 / (p.c₁ + (3 / γ + 1))

theorem c₀_pos (γ_pos : 0 < γ) : 0 < p.c₀ := by
  have := p.c₁_pos
  unfold c₀
  positivity

/-- It is so small that every side in the construction, to the power `c₀`, is far below the gain `ℓ ^ c₁` in rank. -/
theorem rpow_c₀_le (γ_pos : 0 < γ) {ℓ : ℕ} (ℓ_pos : 0 < ℓ) {side : ℝ} (nonneg : 0 ≤ side)
    (le : side ≤ (ℓ : ℝ) ^ p.c₁ * ((ℓ : ℝ) ^ (3 / γ) * ℓ)) : side ^ p.c₀ ≤ (ℓ : ℝ) ^ (p.c₁ / 4) := by
  have := p.c₁_pos
  rw [← Real.rpow_add_one (by positivity), ← Real.rpow_add (by positivity)] at le
  refine (Real.rpow_le_rpow nonneg le (p.c₀_pos γ_pos).le).trans ?_
  rw [← Real.rpow_mul ℓ.cast_nonneg, c₀, mul_div_cancel₀ _ (by positivity)]

/-- The noise of all `T` rounds together can bear the shrinking by Alice's and Bob's operators. -/
theorem total_rank_low (γ_pos : 0 < γ) : ∀ᶠ ℓ : ℕ in atTop,
    8 * (p.T * (ℓ : ℝ) ^ (-p.c₁ / 2)) * (ℓ * (p.P ℓ * p.μ ℓ ^ p.T : ℕ) : ℝ) ^ p.c₀ < 1 := by
  have c₁_pos := p.c₁_pos
  have gain : ∀ᶠ ℓ : ℕ in atTop, 8 * (p.T * (ℓ : ℝ) ^ (-p.c₁ / 2)) * (ℓ : ℝ) ^ (p.c₁ / 4) < 1 := by growth
  filter_upwards [gain, p.large_grid, eventually_gt_atTop 0] with ℓ gain ⟨_, grid⟩ pos
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (p.rpow_c₀_le γ_pos pos (by positivity) ?_) (by positivity)) gain
  calc _ ≤ (ℓ : ℝ) ^ (3 / γ) * ℓ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right grid ℓ.cast_nonneg
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by exact_mod_cast pos) c₁_pos.le)

/-! ## One round -/

/-- **Round `i`,** from operators whose outputs have side `t = μ ^ i ℓ`. -/
theorem round (γ_pos : 0 < γ) (hops : ops.Suitable γ p.c₀) (i j : ℕ) (early : i + j < p.T) :
    HasEncoding F p.μ p.k (fun ℓ => (ℓ : ℝ) ^ (-p.c₁ / 2)) (fun ℓ => p.P ℓ * (p.μ ℓ ^ i * ℓ)) fun ℓ => p.k ℓ ^ j := by
  have := p.c₁_pos
  obtain ⟨_, _, -, _⟩ := p.computable
  have t_large (ℓ : ℕ) : ℓ ≤ p.μ ℓ ^ i * ℓ := Nat.le_mul_of_pos_left _ (Nat.pow_pos (p.μ_pos ℓ))
  have t_pos : ∀ᶠ ℓ in atTop, 0 < p.μ ℓ ^ i * ℓ := (eventually_gt_atTop 0).mono fun ℓ pos => pos.trans_le (t_large ℓ)
  -- The inputs of the operators will be `w` times as large as their outputs.
  obtain ⟨w, hw, w_large, w_small⟩ := exists_ptime_between (a := p.c₁ / 4) (b := p.c₁ / 3) (by positivity) (by linarith)
  have w_bounds : ∀ᶠ ℓ : ℕ in atTop, 0 < w ℓ ∧ w ℓ ≤ (ℓ : ℝ) ^ p.c₁ ∧
      (ℓ : ℝ) ^ (-p.c₁) * (6 * w ℓ + 1) ≤ (ℓ : ℝ) ^ (-p.c₁ / 2) := by growth
  -- The given operators shrink by less than that, so they can be cut to this size.
  have room : ∀ᶠ ℓ in atTop, (w ℓ * (p.μ ℓ ^ i * ℓ : ℕ) : ℝ) ^ p.c₀ ≤ w ℓ := by
    filter_upwards [w_large, w_bounds, p.early_grid_le (i := i) (by omega), eventually_gt_atTop 0]
      with ℓ large ⟨_, small, _⟩ grid pos
    exact (p.rpow_c₀_le γ_pos pos (by positivity) (by rw [Nat.cast_mul]; gcongr)).trans large
  have operators := hops.with_output γ_pos hw (by polytime) (by polytime)
    (w_bounds.mono fun ℓ h => (t_large ℓ).trans (Nat.le_mul_of_pos_left _ h.1)) room (p.few_blocks (j := j) (by omega))
  -- They give an encoding, and its relative rank is at most `ℓ ^ (-c₁) (6 w + 1)`.
  have encoding := one_encoding p.two_le_M p.D_computable p.z_computable p.D_logarithmic p.z_logarithmic
    (by polytime) (by polytime) (L := fun ℓ => p.k ℓ ^ j) (by polytime) t_pos p.enough_words operators
  refine encoding.congr (fun _ => ⟨rfl, rfl, rfl, rfl⟩) ?_
  filter_upwards [w_bounds, p.low_rank, t_pos] with ℓ ⟨_, _, gain⟩ low t_pos
  rw [Nat.cast_mul (w ℓ), ← mul_assoc, mul_div_cancel_right₀ _ (Nat.cast_pos.2 t_pos).ne']
  exact le_trans (by gcongr) gain

end Mosaic.Parameters
end OilAndVinegar
