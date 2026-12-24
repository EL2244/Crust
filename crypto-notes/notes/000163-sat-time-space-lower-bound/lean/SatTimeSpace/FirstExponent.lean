import SatTimeSpace.HidingTheInput
import SatTimeSpace.Loop
/-!
# The exponent 1.9032 (Section 9)

Sections 7 and 8 show that the speedup and the complementation of any algorithm are closed under the
two steps of the loop, with segments verified in batches. For c < c₁ that loop reaches a speedup
ν < 1/c, which refutes the algorithm.
-/
namespace SatTimeSpace

variable {c ν γ η : ℚ} {W : Algorithm c}

/-- **Corollary 9.2(a): lowering ν.** -/
theorem lower_speedup (hc : 1 ≤ c) (hν : 0 < ν) (hγ : 1 ≤ γ) (speedup : Speedup W ν)
    (complement : Complement W γ) : Speedup W (c * ν / (ν + γ)) := by
  have γ_pos : 0 < γ := by linarith
  have batch : Batch W (ν / γ) :=
    batch_of_speedup hc γ_pos.le (mul_div_cancel₀ ν γ_pos.ne').ge speedup complement
  rw [show c * ν / (ν + γ) = c * (ν / γ) / (1 + ν / γ) by field_simp; ring]
  exact speedup_of_batch hc (div_pos hν γ_pos).le batch

/-- **Corollary 9.2(b): raising γ.** Alternation trading has 1 in place of (c - 1) ν / γ. -/
theorem raise_complement (hc : 3 / 2 ≤ c) (ν_pos : 0 < ν) (ν_le : ν ≤ 1) (hγ : 1 ≤ γ) (η_gt : 1 < η)
    (η_le : η ≤ 2) (fast : (c - 1) * η + (c - 1) * ν / γ * (η - 1) ≤ γ) (speedup : Speedup W ν)
    (complement : Complement W γ) : Complement W η := by
  have c_ge : 1 ≤ c := by linarith
  have γ_pos : 0 < γ := by linarith
  have batch : Batch W (ν / γ) :=
    batch_of_speedup c_ge γ_pos.le (mul_div_cancel₀ ν γ_pos.ne').ge speedup complement
  -- An interval has enough segments to fill a batch.
  have enough : ν / γ * (η - 1) ≤ (c - 1) * η := calc
    ν / γ * (η - 1) ≤ η - 1 := mul_le_of_le_one_left (by linarith) ((div_le_one γ_pos).2 (by linarith))
    _ ≤ (c - 1) * η := by clear fast; nlinarith
  rw [mul_div_assoc] at fast
  exact complement_of_batch c_ge (div_pos ν_pos γ_pos).le hγ η_gt.le (η_le.trans (by norm_num))
    enough fast batch complement

/-- The exponents that hold for an algorithm are closed under the steps of the loop. -/
theorem Algorithm.loop_steps (W : Algorithm c) (hc : 3 / 2 ≤ c) :
    Loop.Steps c (fun ν γ => (c - 1) * ν / γ) (Rat.cast '' {ν | Speedup W ν})
      (Rat.cast '' {γ | Complement W γ}) where
  speedup_one := ⟨1, speedup_one, Rat.cast_one⟩
  complementation_one := ⟨1, complement_one (by linarith), Rat.cast_one⟩
  lower := by
    rintro _ ⟨ν, speedup, rfl⟩ _ ⟨γ, complement, rfl⟩ hν hγ
    exact ⟨_, lower_speedup (by linarith) (mod_cast hν) (mod_cast hγ) speedup complement,
      by push_cast; rfl⟩
  raise := by
    rintro _ ⟨ν, speedup, rfl⟩ _ ⟨γ, complement, rfl⟩ ν_pos ν_le hγ η η_gt η_le fast
    exact ⟨η, raise_complement (ν := ν) (γ := γ) hc (mod_cast ν_pos) (mod_cast ν_le) (mod_cast hγ)
      (mod_cast η_gt) (mod_cast η_le) (mod_cast fast) speedup complement, rfl⟩

/-- **Theorem 9.1.** Every algorithm with an exponent from 3/2 up to c₁ = 1.90321… is refuted. -/
theorem noAlgorithm_of_lt_c₁ (large : (3 / 2 : ℝ) ≤ c) (below : c < c₁) : NoAlgorithm c := by
  intro W
  have c_gt : (1 : ℝ) < c := by linarith
  have c_ge : 3 / 2 ≤ c := (Rat.cast_le (K := ℝ)).1 (by push_cast; exact large)
  obtain ⟨_, ⟨ν, speedup, rfl⟩, positive, fast⟩ := (W.loop_steps c_ge).reach_goal c_gt
    (Loop.regular_with_batches c_gt) ((Loop.progress_with_batches c_gt).2 below)
  rw [lt_div_iff₀' (by linarith)] at fast
  exact refuted_of_speedup (ν := ν) (mod_cast positive.le) (mod_cast fast) speedup

/-- Every real number below c₁ is exceeded by such a rational exponent. -/
theorem noAlgorithm_below_c₁ : ∀ c < c₁, ∃ q : ℚ, 0 < q ∧ c < q ∧ NoAlgorithm q := by
  intro c below
  obtain ⟨q, above, below⟩ := exists_rat_btwn (max_lt below (by linarith [value_c₁.1] : 3 / 2 < c₁))
  obtain ⟨above, large⟩ := max_lt_iff.1 above
  exact ⟨q, Rat.cast_pos.1 (by linarith : (0 : ℝ) < q), above, noAlgorithm_of_lt_c₁ large.le below⟩

end SatTimeSpace
