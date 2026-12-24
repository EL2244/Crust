import AaronsonAmbainis.Concentration.Tails
import AaronsonAmbainis.InfluentialVariable
import AaronsonAmbainis.Simulation.Approximation
import AaronsonAmbainis.Simulation.Moments

/-!
# Classical simulation on product spaces

Theorem 7.1 and Corollary 7.2. Each of the four bounds runs the greedy tree on the certificate of Lemma 4.2. They differ
in the threshold `ξ`, and in the reason why the function is nearly constant at a leaf.
-/

noncomputable section
namespace AaronsonAmbainis
open Shared.Quantum

variable {Ω : ProductSpace} {f : Ω → ℝ} {ε : ℝ}

theorem variance_le_of_rpow_le (hε : 0 < ε) (h : Ω.law.variance f ^ (3 / 2 : ℝ) ≤ ε ^ (3 / 2 : ℝ)) :
    Ω.law.variance f ≤ ε :=
  (Real.rpow_le_rpow_iff (Law.variance_nonneg _ _) hε.le (by norm_num)).1 h

theorem le_mul_cube_div_cube {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    (k : ℝ) ≤ a ^ n * k ^ 3 / ε ^ 3 := by
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.2 ha
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  calc (k : ℝ) = 1 ^ n * k ^ 1 / 1 ^ 3 := by simp
    _ ≤ _ := by gcongr; norm_num

/-- **Theorem 7.1(a) and (b).** -/
theorem polynomial_simulation : PolynomialSimulation := by
  intro Ω f d ε hd degree bounded hε hε1
  have d_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨W, certificate⟩ := degree.exists_certificate bounded
  set L : ℝ := 5 * d ^ 2 with L_def
  have hL : 0 < L := by positivity
  constructor
  · have power := Real.rpow_pos_of_pos hε (3 / 2)
    have hξ : 0 < ε ^ (3 / 2 : ℝ) / (108 * L ^ 2) := by positivity
    refine (certificate.approximable_in_mean_square hξ fun C ⟨W', h, light⟩ => ?_).mono ?_
    · exact variance_le_of_rpow_le hε ((small_variance Ω _ W' L _ hL h hξ light).trans_eq (by field_simp))
    · calc _ = 13500 * d ^ 6 / ε ^ (3 / 2 : ℝ) := by rw [L_def]; field_simp; ring
        _ ≤ _ := by gcongr; norm_num
  · intro k hk
    have k_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hξ : 0 < ε ^ 3 / (2 ^ 10 * k ^ 2 * L ^ 2) := by positivity
    refine (certificate.approximable_on_most_inputs hL hξ bounded k fun C m ⟨W', h, light⟩ => ?_).mono le_rfl ?_
    · exact thin_tails Ω _ W' L ε m k hL h hε hk light
    · calc _ = 256000 * (d ^ 6 * k ^ 3 / ε ^ 3) + k := by rw [L_def]; field_simp; ring
        _ ≤ 2 ^ 18 * (d ^ 6 * k ^ 3 / ε ^ 3) := by linarith [le_mul_cube_div_cube hd hk hε hε1 6]
        _ = _ := by ring

/-- Queries to a point of `C`, whose fixed coordinates are known. -/
abbrev QuantumAccess.restrict (O : QuantumAccess Ω) (C : Subcube Ω) : QuantumAccess Ω where
  Answer := O.Answer
  gate i v := O.gate i (if i ∈ C.free then v else C.base i)
  gate_isUnitary i _ := O.gate_isUnitary i _

/-- The restriction of an acceptance probability to a leaf is again one, so the polynomial method and the hybrid argument
apply to it. -/
theorem isSmooth_acceptance (O : QuantumAccess Ω) (A : QueryAlgorithm O.Query Bool) {T : ℕ} (hT : A.queries ≤ T)
    (C : Subcube Ω) : IsSmooth (fun x => A.acceptance (O.oracle (C.fill x))) (2 * T) where
  bounded _ := acceptance_mem O A _
  degree := ((degree_acceptance O A).restrict C).mono (by omega)
  sensitivity := by rw [Nat.cast_mul]; exact spectral_sensitivity_acceptance (O := O.restrict C) A hT

/-- **Theorem 7.1(c).** -/
theorem quantum_simulation : QuantumSimulation := by
  intro Ω O A T ε hT queries hε hε1
  have T_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have smooth := isSmooth_acceptance O A queries
  obtain ⟨W, certificate⟩ :=
    DegreeAtMost.exists_certificate ((degree_acceptance O A).mono (e := 2 * T) (by omega)) (acceptance_mem O A)
  rw [show 5 * ((2 * T : ℕ) : ℝ) ^ 2 = 20 * T ^ 2 by push_cast; ring] at certificate
  set L : ℝ := 20 * T ^ 2 with L_def
  have hL : 0 < L := by positivity
  constructor
  · have power := Real.rpow_pos_of_pos hε (3 / 2)
    have hξ : 0 < ε ^ (3 / 2 : ℝ) / (216 * L * T) := by positivity
    refine (certificate.approximable_in_mean_square hξ fun C ⟨W', h, light⟩ => ?_).mono ?_
    · exact variance_le_of_rpow_le hε
        ((h.variance_le hL hξ light (smooth C).sensitivity.sum_meanChange_le).trans_eq (by push_cast; field_simp; ring))
    · calc _ = 86400 * T ^ 5 / ε ^ (3 / 2 : ℝ) := by rw [L_def]; field_simp; ring
        _ ≤ _ := by gcongr; norm_num
  · intro k hk
    have k_pos : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    obtain ⟨q, q_large, q_small⟩ : ∃ q : ℕ, 5 * k / ε ≤ q ∧ q ≤ 6 * k / ε :=
      ⟨⌈5 * k / ε⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
        (by linear_combination (one_le_div hε).2 (hε1.trans k_pos))⟩
    have q_pos : (0 : ℝ) < q := q_large.trans_lt' (by positivity)
    have hξ : 0 < ε / (1024 * q ^ 2 * L * (2 * T : ℕ)) := by push_cast; positivity
    refine (certificate.approximable_on_most_inputs hL hξ (acceptance_mem O A) k fun C m ⟨W', h, light⟩ => ?_).mono le_rfl ?_
    · exact (smooth C).thin_tails h hL (by omega) hε hk ((div_le_iff₀ hε).1 q_large) light
    · calc _ = 1638400 * T ^ 5 * k / ε * q ^ 2 + k := by rw [L_def]; push_cast; field_simp; ring
        _ ≤ 1638400 * T ^ 5 * k / ε * (6 * k / ε) ^ 2 + k := by gcongr
        _ = 58982400 * (T ^ 5 * k ^ 3 / ε ^ 3) + k := by ring
        _ ≤ 2 ^ 26 * (T ^ 5 * k ^ 3 / ε ^ 3) := by linarith [le_mul_cube_div_cube hT hk hε hε1 5]
        _ = _ := by ring

/-- **Corollary 7.2.** -/
theorem simulation_on_product_spaces : SimulationOnProductSpaces := by
  intro Ω O A T ε δ hT queries hε hε1 hδ hδ1
  have hk : 1 ≤ ⌈Real.logb 2 (3 / δ)⌉₊ := Nat.ceil_pos.2 (Real.logb_pos one_lt_two ((one_lt_div hδ).2 (by linarith)))
  have enough : 3 / δ ≤ 2 ^ ⌈Real.logb 2 (3 / δ)⌉₊ := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    exact Nat.le_ceil _
  refine ((quantum_simulation Ω O A T ε hT queries hε hε1).2 _ hk).mono ?_ le_rfl
  rwa [div_le_iff₀ (by positivity), ← div_le_iff₀' hδ]

end AaronsonAmbainis
