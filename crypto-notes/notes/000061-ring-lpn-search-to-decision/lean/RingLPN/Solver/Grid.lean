import RingLPN.Detector.Symmetry
import RingLPN.Programs.Samplers

/-!
# A grid of error levels

The paper gives the real numbers `w` and `v` to the algorithm. Ours guesses them instead, on a grid with polynomially many
points, all of which can be sampled. Moving to the nearest point changes the advantage and the given samples very little.
-/

noncomputable section
namespace RingLPN.Solver
open Complexity Cryptography

variable {n ℓ : ℕ} [NeZero n] {ψ χ : Law (R n)} {ε : ℝ}

/-! ## Changing the law of the errors -/

theorem close_sample (h : Close ε ψ χ) (s : R n) : Close ε (sample ψ s) (sample χ s) := .bind _ fun _ => h.map _

theorem decisionAdvantage_le_add (h : Close ε ψ χ) (D : Distinguisher n ℓ) :
    decisionAdvantage D ψ ≤ ℓ * ε + decisionAdvantage D χ := by
  have close := ((Close.bind (unif (R n)) fun s => (close_sample h s).iid (Fin ℓ)).bind_left D) (· = 1)
  rw [Fintype.card_fin] at close
  exact (abs_sub_le _ _ _).trans (add_le_add close le_rfl)

theorem decisionAdvantage_le_one (D : Distinguisher n ℓ) (ψ : Law (R n)) : decisionAdvantage D ψ ≤ 1 := close_one _ _ _

/-- Adding independent errors to samples gives samples. -/
theorem iid_sample_conv (ι : Type) [Finite ι] (ψ χ : Law (R n)) (s : R n) :
    (sample (ψ ⋆ χ) s).iid ι = ((sample ψ s).iid ι).bind fun S => (χ.iid ι).map (addErrors S) := by
  have one : sample (ψ ⋆ χ) s = (sample ψ s).bind fun p => χ.map fun y => (p.1, p.2 + y) :=
    Law.ext' fun g => by simp only [sample, Law.ex_bind, Law.ex_map, ex_conv, add_assoc]
  rw [one]
  exact (Law.pi_bind _ _).trans (Law.bind_congr _ fun _ => Law.pi_map _ _)

/-! ## The grid -/

/-- The distance between neighbouring levels. It lies between `1 / (4 M)` and `1 / M`. -/
def mesh (n M : ℕ) : ℝ := grain n (Nat.log 2 (n * M))

theorem mesh_pos (M : ℕ) : 0 < mesh n M := grain_pos ..

theorem mesh_le {M : ℕ} (pos : 0 < M) : mesh n M ≤ 1 / M := by
  refine (grain_le ..).trans ((div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 pos)).2 ?_)
  rw [one_mul]
  exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (n * M)).le

theorem le_mesh {M : ℕ} (pos : 0 < M) : 1 / (4 * M) ≤ mesh n M := by
  have power := Nat.pow_log_le_self 2 (Nat.mul_ne_zero (NeZero.ne n) pos.ne')
  have real : (2 : ℝ) ^ Nat.log 2 (n * M) ≤ n * M := by exact_mod_cast power
  refine le_trans ((div_le_div_iff₀ (mul_pos four_pos (Nat.cast_pos.2 pos)) (by positivity)).2 ?_) (le_grain ..)
  rw [pow_add]
  linarith

/-- Round `y` up to `u g`. Then `x ≤ y` can be topped up to nearly the same number by a multiple of `g`. -/
theorem exists_multiples {g x y : ℝ} (pos : 0 < g) (nonneg : 0 ≤ x) (le : x ≤ y) :
    ∃ u u' : ℕ, u' ≤ u ∧ y ≤ u * g ∧ u * g ≤ y + g ∧ |x + u' * g - u * g| ≤ g := by
  have round {z : ℝ} (h : 0 ≤ z) : z ≤ ⌈z / g⌉₊ * g ∧ ⌈z / g⌉₊ * g ≤ z + g :=
    ⟨(div_le_iff₀ pos).1 (Nat.le_ceil _), (le_div_iff₀ pos).1
      ((Nat.ceil_lt_add_one (div_nonneg h pos.le)).le.trans_eq (by rw [add_div, div_self pos.ne']))⟩
  have mono : ⌈x / g⌉₊ ≤ ⌈y / g⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right le pos.le)
  refine ⟨⌈y / g⌉₊, ⌈y / g⌉₊ - ⌈x / g⌉₊, Nat.sub_le .., (round (nonneg.trans le)).1, (round (nonneg.trans le)).2, ?_⟩
  rw [Nat.cast_sub mono, abs_le]
  constructor <;> linarith [(round nonneg).1, (round nonneg).2]

/-- If `K v ≤ w`, then the grid has a level `μ` such that `K` parts from `P_μ` are close to the errors of the decision
problem, and a second level that tops up the errors of the search problem to nearly `P_μ`. -/
theorem exists_levels {K M : ℕ} {w v : ℝ} (hK : 1 ≤ K) (hM : K ≤ M) (one : 1 ≤ w) (quarter : w ≤ n / 4) (nonneg : 0 ≤ v)
    (le : K * v ≤ w) : ∃ u u' : Fin (4 * n * M + 1),
      w ≤ K * (u.val * mesh n M) ∧ K * (u.val * mesh n M) ≤ 3 * w ∧
      Close (K / M) (expectedWeight n w) (poisson n (K * (u.val * mesh n M))) ∧
      Close (1 / M) (expectedWeight n v ⋆ poisson n (u'.val * mesh n M)) (poisson n (u.val * mesh n M)) := by
  have hn : (0 : ℝ) < n := cast_pos
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have K0 : (0 : ℝ) < K := by linarith
  have KM : (K : ℝ) ≤ M := by exact_mod_cast hM
  have pos : 0 < mesh n M := mesh_pos M
  have fine : mesh n M ≤ 1 / M := mesh_le (by omega)
  have hv : v < n / 2 := by linarith [le_mul_of_one_le_left nonneg K1]
  have hw : w < n / 2 := by linarith
  have level0 := nonneg.trans (le_level hv)
  obtain ⟨u, u', less, above, below, near⟩ := exists_multiples pos level0 ((le_div_iff₀' K0).2 (mul_level_le nonneg le hw))
  replace above := (div_le_iff₀' K0).1 above
  replace below : K * (u * mesh n M) ≤ level n w + K / M :=
    (mul_le_mul_of_nonneg_left (below.trans (add_le_add le_rfl fine)) K0.le).trans_eq (by field_simp)
  have most : K * (u * mesh n M) ≤ 3 * w := by
    have square : 4 * w ^ 2 / n ≤ w := (div_le_iff₀ hn).2 (by nlinarith only [one, quarter])
    linarith [level_le (n := n) (zero_le_one.trans one) quarter, (div_le_one (K0.trans_le KM)).2 KM]
  have range : u ≤ 4 * n * M := by
    have le : u * (1 / (4 * M) : ℝ) ≤ n := by
      linarith [mul_le_mul_of_nonneg_left (le_mesh (n := n) (M := M) (by omega)) (Nat.cast_nonneg u),
        le_mul_of_one_le_left (by positivity : 0 ≤ u * mesh n M) K1]
    rw [mul_one_div, div_le_iff₀ (by linarith)] at le
    exact_mod_cast le.trans_eq (by ring : (n * (4 * M) : ℝ) = 4 * n * M)
  refine ⟨⟨u, by omega⟩, ⟨u', by omega⟩, (le_level hw).trans above, most, ?_, ?_⟩
  · rw [expectedWeight_eq_poisson hw]
    refine (close_poisson (by linarith [le_level hw]) (by positivity)).mono ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 above)]
    linarith
  · rw [expectedWeight_eq_poisson hv, ← poisson_add level0 (by positivity)]
    exact (close_poisson (by positivity) (by positivity)).mono (near.trans fine)

end RingLPN.Solver
