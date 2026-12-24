import PlantedClique.TensorPca.Solvers

/-!
# Finding a vector by testing orthogonality

To learn the ratio `x i / x j`, ask for each number `t` of a fine grid whether `e i - t e j` is nearly orthogonal to
`x`. The grid covers `[-1, 1]`, so this works if `x j` is the largest coordinate. We do not know which one that is, but
any `j` for which every `i` gets an answer will do. The paper always takes `j = 1`, which works for most `x`; trying
every `j` works for all.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Complexity Finset Matrix

variable {k n N : ℕ} {x : Fin n → ℝ}

/-- The grid of mesh `1 / N` in `[-1, 1]`. -/
def meshPoint (g : Fin (2 * N + 1)) : ℝ := g.val / N - 1

theorem abs_meshPoint_le (g : Fin (2 * N + 1)) : |meshPoint g| ≤ 1 := by
  have low : (0 : ℝ) ≤ g.val / N := by positivity
  have high : (g.val / N : ℝ) ≤ 2 := div_le_of_le_mul₀ N.cast_nonneg zero_le_two (by exact_mod_cast g.is_le)
  exact abs_le.2 ⟨by rw [meshPoint]; linarith, by rw [meshPoint]; linarith⟩

/-- Every number in `[-1, 1]` is close to the grid. -/
theorem exists_meshPoint (pos : 0 < N) {t : ℝ} (ht : |t| ≤ 1) : ∃ g : Fin (2 * N + 1), |meshPoint g - t| ≤ 1 / N := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 pos
  obtain ⟨low, high⟩ := abs_le.1 ht
  refine ⟨⟨⌊(t + 1) * N⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by push_cast; gcongr; linarith))⟩, ?_⟩
  rw [meshPoint, sub_sub, div_sub' pos.ne', abs_div, Nat.abs_cast]
  gcongr
  exact abs_le.2 ⟨by linarith [Nat.lt_floor_add_one ((t + 1) * N)],
    by linarith [Nat.floor_le (mul_nonneg (by linarith : 0 ≤ t + 1) pos.le)]⟩

/-- The vector `e i - t e j`, for a point `t` of the grid. -/
def probe (i j : Fin n) (g : Fin (2 * N + 1)) : Fin n → ℝ := Pi.single i 1 - Pi.single j (meshPoint g)

theorem probe_dotProduct (i j : Fin n) (g : Fin (2 * N + 1)) : probe i j g ⬝ᵥ x = x i - meshPoint g * x j := by
  simp [probe, sub_dotProduct]

theorem l2Norm_probe_le (i j : Fin n) (g : Fin (2 * N + 1)) : l2Norm (probe i j g) ≤ 2 :=
  (l2Norm_sub_le _ _).trans (by simp only [l2Norm_single, Real.norm_eq_abs, abs_one]; linarith [abs_meshPoint_le g])

/-- If `x j` is the largest coordinate, then for every `i` some probe is very nearly orthogonal to `x`. -/
theorem exists_probe (pos : 0 < N) (hx : l2Norm x = 1) {i j : Fin n} (largest : |x i| ≤ |x j|) :
    ∃ g : Fin (2 * N + 1), |probe i j g ⬝ᵥ x| ≤ l2Norm (probe i j g) / N := by
  obtain rfl | ne := eq_or_ne i j
  · exact ⟨.last _, by norm_num [probe, meshPoint, pos.ne']⟩
  obtain ⟨g, near⟩ := exists_meshPoint pos ((abs_div (x i) (x j)).trans_le (div_le_one_of_le₀ largest (abs_nonneg _)))
  have long : 1 ≤ l2Norm (probe i j g) := by simpa [probe, ne] using abs_apply_le_l2Norm (probe i j g) i
  have ratio : x i / x j * x j = x i := div_mul_cancel_of_imp fun zero => by simpa [zero] using largest
  refine ⟨g, ?_⟩
  rw [probe_dotProduct, ← ratio, ← sub_mul, abs_mul, abs_sub_comm]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hx ▸ abs_apply_le_l2Norm x j)).trans (near.trans (by gcongr))

/-- The answer, given a test of orthogonality. Take the first `j` for which every `i` has a probe that passes, and
output the ratios `x i / x j` that these probes suggest. The factor 2 makes the answer at least as long as a unit
vector. -/
def ratios (N : ℕ) (orthogonal : (Fin n → ℝ) → Prop) (i : Fin n) : ℝ :=
  2 * firstValue (fun j => ∀ i, ∃ g : Fin (2 * N + 1), orthogonal (probe i j g)) fun j =>
    firstValue (fun g : Fin (2 * N + 1) => orthogonal (probe i j g)) meshPoint

/-- If `x` is close to a multiple of `y`, then `2 y` is well aligned with it. -/
theorem wellAligned_of_near_multiple {y : Fin n → ℝ} {t : ℝ} {W : ℕ} (hx : l2Norm x = 1) (ht : |t| ≤ 1)
    (hy : ∀ i, |y i| ≤ 1) (hW : 2 * n ≤ W) (near : l2Norm (x - t • y) ≤ 0.02) : WellAligned W x ((2 : ℝ) • y) := by
  obtain ⟨longer, shorter⟩ := abs_le.1 ((abs_l2Norm_sub_l2Norm_le _ _).trans near)
  have overlap := dotProduct_le_l2Norm_mul x (x - t • y)
  rw [dotProduct_sub, dotProduct_self_of_unit hx, dotProduct_smul, smul_eq_mul, hx] at overlap
  rw [hx, l2Norm_real_smul] at longer shorter
  have short : l2Norm y ≤ n := (l2Norm_le_sum_norm y).trans ((sum_le_sum fun i _ => hy i).trans (by simp))
  have range : (2 * n : ℝ) ≤ 2 ^ W := by exact_mod_cast hW.trans Nat.lt_two_pow_self.le
  have aligned : |t| * (0.95 * l2Norm y) < |t| * |x ⬝ᵥ y| := by
    rw [← abs_mul]; linarith [le_abs_self (t * x ⬝ᵥ y)]
  constructor <;> simp only [l2Norm_real_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_two]
  · linarith [mul_le_of_le_one_left (l2Norm_nonneg y) ht]
  · linarith
  · linarith [lt_of_mul_lt_mul_left aligned (abs_nonneg t)]

/-- The answer is well aligned if only nearly orthogonal probes pass the test, and enough of them do. -/
theorem wellAligned_ratios {orthogonal : (Fin n → ℝ) → Prop} {W : ℕ} (hx : l2Norm x = 1) (hW : 2 * n ≤ W)
    (sound : ∀ i j (g : Fin (2 * N + 1)), orthogonal (probe i j g) → |probe i j g ⬝ᵥ x| ≤ 0.02 / n)
    (complete : ∃ j, ∀ i, ∃ g : Fin (2 * N + 1), orthogonal (probe i j g)) : WellAligned W x (ratios N orthogonal) := by
  obtain ⟨j, found, pivot⟩ := exists_firstValue complete
  choose g passes first using fun i => exists_firstValue (found i)
  rw [show ratios N orthogonal = (2 : ℝ) • fun i => meshPoint (g i) from funext fun i => by simp [ratios, pivot, first]]
  refine wellAligned_of_near_multiple hx (hx ▸ abs_apply_le_l2Norm x j) (fun _ => abs_meshPoint_le _) hW ?_
  calc _ ≤ ∑ _i : Fin n, (0.02 / n : ℝ) := (l2Norm_le_sum_norm _).trans <| sum_le_sum fun i _ => by
        simpa [probe_dotProduct, mul_comm] using sound i j _ (passes i)
    _ = _ := by
        rw [sum_const, card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 j.pos.ne')

end PlantedClique.Pca
