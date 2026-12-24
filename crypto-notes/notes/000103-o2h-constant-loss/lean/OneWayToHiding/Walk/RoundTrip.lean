import OneWayToHiding.Walk.SteadyState

/-! # The minimum determines the probability of acceptance

This is Step 2 of the proof of Theorem 10.2. If every query is answered, a slice runs through her whole circuit and back, and
is damped 2n times on the way. -/

noncomputable section
namespace OneWayToHiding.Walk
open Matrix Shared.Quantum
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : BlockSetting ι) (n : ℕ) [NeZero n] {O : ℕ → Op ι}

theorem reBraket_verdict (ψ : Ket ι) : reBraket ψ (verdict s *ᵥ ψ) = normSq ψ - 2 * outcomeProb ψ s.accepting := by
  simp only [verdict, two_smul, sub_mulVec, add_mulVec, one_mulVec, map_sub, map_add, reBraket_self, two_mul]
  rw [reBraket_apply, outcomeProb_eq_normSq, normSq_projection_mulVec (isProjection_proj _)]

/-- In a steady state, the overlap of the waves that travel out and back is the same all along the line. At the far end, it
tells whether she accepts. -/
theorem round_trip (h : IsOracle s O) {a : History ι n} {r σ : ℝ} (eq : a = initial s n + r • advance s n (pass s n O a))
    (released : σ • pass s n O a (.startOf 0) (false, false) = s.start) :
    σ * reBraket s.start (a (.startOf 0) (false, false)) = r ^ (2 * n) * (1 - 2 * s.accepts n O) := by
  have out (i) : a (.endOf i) (false, false) = r • s.block i *ᵥ pass s n O a (.startOf i) (false, false) :=
    (congrFun (DFunLike.congr_fun eq _) _).trans (zero_add _)
  have back (i) : a (.startOf i) (false, false) = r • (s.block i)ᴴ *ᵥ pass s n O a (.endOf i) (false, false) :=
    (congrFun (DFunLike.congr_fun eq _) _).trans (by cases i <;> exact zero_add _)
  let overlap (c : Clock) := reBraket (a c (false, false)) (pass s n O a c (false, false))
  have across (i) : overlap (.startOf i) = overlap (.endOf i) := by
    simp only [overlap, out, back, LinearMap.BilinForm.smul_left, reBraket_mulVec (s.block i)]
    rw [reBraket_comm]
  have along (i) (hi : i < n) : overlap (.startOf 0) = overlap (.endOf i) ∧
      σ • a (.endOf i) (false, false) = r ^ (i + 1) • s.block i *ᵥ evolve (fun i => O i * s.block i) i *ᵥ s.start := by
    rw [out, smul_comm, ← mulVec_smul, pow_succ', mul_smul, ← mulVec_smul _ (r ^ i), ← across]
    induction i with
    | zero => rw [released]; simp
    | succ i ih =>
      obtain ⟨same, wave⟩ := ih (by omega)
      constructor
      · rw [same, across]
        simp only [overlap, pass_startOf, pass_endOf, hi, ite_true, Bool.false_eq_true, ite_false]
        rw [← reBraket_mulVec, reBraket_comm]
      · simp only [pass_startOf, hi, ite_true, Bool.false_eq_true, ite_false]
        rw [← mulVec_smul (O i), out, smul_comm σ, ← mulVec_smul _ σ, wave, evolve_succ_mulVec, ← mulVec_mulVec]
        simp only [mulVec_smul, pow_succ', mul_smul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  obtain ⟨same, wave⟩ := along m m.lt_succ_self
  have unit : normSq (s.block m *ᵥ evolve (fun i => O i * s.block i) m *ᵥ s.start) = 1 :=
    IsIsometry.isState_mulVec (s.block_isUnitary m)
      (IsIsometry.isState_mulVec (isUnitary_evolve (fun i => IsIsometry.mul (h.unitary i) (s.block_isUnitary i)) m) s.start_isState)
  calc σ * reBraket s.start (a (.startOf 0) (false, false)) = σ * (σ * overlap (.startOf 0)) := by
        rw [← released, LinearMap.BilinForm.smul_left, reBraket_comm]
    _ = reBraket (σ • a (.endOf m) (false, false)) (verdict s *ᵥ σ • a (.endOf m) (false, false)) := by
        rw [same]; simp [overlap, mulVec_smul]
    _ = _ := by
        rw [wave, mulVec_smul, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, reBraket_verdict, unit,
          BlockSetting.accepts, Nat.add_sub_cancel]
        ring

/-- **Acceptance is a least-squares problem.** -/
theorem minimum_pass (h : IsOracle s O) :
    minimum s n (pass s n O) = (1 - (n / (n + 1)) ^ (2 * n)) / 2 + (n / (n + 1)) ^ (2 * n) * s.accepts n O := by
  have eq := (isMirror_pass s n h).steady_eq
  rw [minimum, Problem.minimum_eq _ (isMirror_pass s n h).isReflection_reflect, ← steady]
  simp only [problem_r, problem_b, reflect_pass s n _ h, inner_initial] at eq ⊢
  generalize steady s n (pass s n O) = a at eq ⊢
  -- The slope √(2n + 1) at the start is chosen so that the cosine of the reflection is -λ.
  have v : √(2 * n + 1) ^ 2 = 2 * n + 1 := Real.sq_sqrt (by positivity)
  have cos : (1 - √(2 * n + 1) ^ 2) / (1 + √(2 * n + 1) ^ 2) = -(n / (n + 1)) := by rw [v]; field
  have sin : (2 * √(2 * n + 1) / (1 + √(2 * n + 1) ^ 2)) ^ 2 = 1 - (n / (n + 1)) ^ 2 := by
    rw [div_pow, mul_pow, v]; field
  have trip := round_trip s n h (σ := 2 * √(2 * n + 1) / (1 + √(2 * n + 1) ^ 2)) eq
  have waiting := congrFun (DFunLike.congr_fun eq (.startOf 0)) (true, false)
  simp only [History.add_apply, History.smul_apply, Pi.add_apply, Pi.smul_apply, advance_inactive, initial_apply, pass_first,
    mix_apply, cos, ite_true, Bool.false_eq_true, ite_false] at waiting trip ⊢
  generalize 2 * √(2 * n + 1) / (1 + √(2 * n + 1) ^ 2) = σ at sin waiting trip ⊢
  generalize (n / (n + 1) : ℝ) = r at sin waiting trip ⊢
  have released : σ • (-r • a (.startOf 0) (false, false) + σ • a (.startOf 0) (true, false)) = s.start := by
    rw [← sub_eq_of_eq_add waiting, smul_add, smul_smul σ σ, ← pow_two, sin]; module
  have unit := (congrArg (reBraket s.start) released).trans ((reBraket_self _).trans s.start_isState)
  simp only [map_add, map_smul, smul_eq_mul] at unit ⊢
  linear_combination (-1 / 2) * trip released - r / 2 * unit + r / 2 * reBraket s.start (a (.startOf 0) (true, false)) * sin

/-- The round trip damps by a factor of at most e² < 7.6. -/
theorem damping_le : 1 ≤ 7.6 * (n / (n + 1) : ℝ) ^ (2 * n) := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  calc (1 : ℝ) = ((1 + (n : ℝ)⁻¹) * (n / (n + 1))) ^ (2 * n) := by rw [show (1 + (n : ℝ)⁻¹) * (n / (n + 1)) = 1 by field, one_pow]
    _ = ((1 + (n : ℝ)⁻¹) ^ n) ^ 2 * (n / (n + 1)) ^ (2 * n) := by rw [mul_pow, pow_mul']
    _ ≤ Real.exp 1 ^ 2 * (n / (n + 1)) ^ (2 * n) := by grw [Real.one_add_inv_pow_le_exp]
    _ ≤ 7.6 * (n / (n + 1)) ^ (2 * n) := by gcongr; grw [Real.exp_one_lt_d9]; norm_num

/-- So her advantage is small if the minima of all oracles lie in a short interval. -/
theorem gap_le_of_between {low high : ℝ}
    (h : ∀ O, IsOracle s O → low ≤ minimum s n (pass s n O) ∧ minimum s n (pass s n O) ≤ high) :
    s.gap n ≤ 7.6 * (high - low) := by
  have zero := h _ (isOracle₀ s)
  have one := h _ (isOracle₁ s)
  rw [minimum_pass s n (isOracle₀ s)] at zero
  rw [minimum_pass s n (isOracle₁ s)] at one
  have := mul_le_mul_of_nonneg_right (damping_le n) (abs_nonneg (s.accepts n s.O₀ - s.accepts n s.O₁))
  rw [BlockSetting.gap]
  rcases abs_choice (s.accepts n s.O₀ - s.accepts n s.O₁) with e | e <;> rw [e] at this ⊢ <;>
    linarith [zero.1, zero.2, one.1, one.2]

end OneWayToHiding.Walk
