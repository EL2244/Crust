import QuantumLubyRackoff.Method.Purified
import Shared.LinearAlgebra.MatrixFunctions
import Shared.Quantum.Mixed.Density

/-! # The final measurement

Suppose that the real state is close to the image of the ideal state under a map that acts only on the memory and does not
increase norms. Then neither outcome can be much more likely in the real world than in the ideal one, and so the two
acceptance probabilities are close. -/

noncomputable section
namespace QuantumLubyRackoff
open Matrix Finset Shared.Quantum

/-- The amplitudes of accepting and rejecting are `a, b` in the real world, `a', b'` in the ideal world, and `u, v` in the
image of the ideal world. -/
theorem abs_sq_sub_sq_le {a b a' b' u v ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (real : a ^ 2 + b ^ 2 = 1) (ideal : a' ^ 2 + b' ^ 2 = 1) (hu' : u ≤ a') (hv' : v ≤ b')
    (close : (a - u) ^ 2 + (b - v) ^ 2 ≤ ε ^ 2) :
    |a ^ 2 - a' ^ 2| ≤ 2 * ε ∧ |a ^ 2 - a' ^ 2| ≤ √(ε ^ 2 + (1 - (u ^ 2 + v ^ 2))) := by
  have oneSide {a u a' : ℝ} (ha : 0 ≤ a) (le : a ^ 2 ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ a') (close : (a - u) ^ 2 ≤ ε ^ 2) :
      a ^ 2 - a' ^ 2 ≤ 2 * ε := by
    have : a - u ≤ ε := (abs_le_of_sq_le_sq' close hε).2
    have : a ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (a - a')]
  refine ⟨abs_sub_le_iff.2 ⟨?_, ?_⟩, Real.abs_le_sqrt ?_⟩
  · exact oneSide ha (by linarith [sq_nonneg b]) hu hu' (by linarith [sq_nonneg (b - v)])
  · linarith [oneSide hb (by linarith [sq_nonneg a]) hv hv' (by linarith [sq_nonneg (a - u)])]
  · have first : (a * b' + b * a') ^ 2 + (a * a' - b * b') ^ 2 = 1 := by linear_combination (a' ^ 2 + b' ^ 2) * real + ideal
    have second : (a * b' - b * a') ^ 2 + (a * a' + b * b') ^ 2 = 1 := by linear_combination (a' ^ 2 + b' ^ 2) * real + ideal
    calc (a ^ 2 - a' ^ 2) ^ 2 = (a * b' - b * a') ^ 2 * (a * b' + b * a') ^ 2 := by
          rw [← mul_pow]
          congr 1
          linear_combination a' ^ 2 * real - a ^ 2 * ideal
      _ ≤ (a * b' - b * a') ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg (a * a' - b * b')])
      _ ≤ 2 - 2 * (a * u + b * v) := by
          linarith [sq_nonneg (a * a' + b * b' - 1), mul_le_mul_of_nonneg_left hu' ha, mul_le_mul_of_nonneg_left hv' hb]
      _ ≤ _ := by linarith

theorem normSq_mulVec_eq_expectation {H : Type} [Fintype H] (B : Op H) (ψ : Ket H) :
    normSq (B *ᵥ ψ) = expectation (Bᴴ * B) (ketbra ψ ψ) := by
  rw [expectation_ketbra, normSq_eq_re, braket_mulVec_left, mulVec_mulVec]

/-- A measurement with two outcomes has an operator for each. -/
theorem exists_outcomes {H : Type} [Fintype H] [DecidableEq H] {E : Op H} (h : IsEffect E) :
    ∃ yes no : Op H, E = yesᴴ * yes ∧ ∀ ψ, normSq (yes *ᵥ ψ) + normSq (no *ᵥ ψ) = normSq ψ := by
  obtain ⟨yes, hyes⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 h.posSemidef
  obtain ⟨no, hno⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 h.le_one
  refine ⟨yes, no, hyes, fun ψ => ?_⟩
  rw [normSq_mulVec_eq_expectation, normSq_mulVec_eq_expectation, ← hyes, ← hno, normSq_eq_re]
  simp [expectation, Matrix.sub_mul, trace_ketbra]

variable {X Y K M Ω Ω' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- The attacker's own measurement is one of those that it could make after seeing the key. -/
theorem exists_effect (A : Attacker X Y) : ∃ E, IsEffect E ∧ ∀ (keys : Law K) real ideal,
    advantage A (keys.bind real) ideal = advantageGivenKey A (fun _ => E) keys real ideal := by
  refine ⟨proj (A.output · = true), isEffect_proj _, fun keys real ideal => ?_⟩
  simp only [advantageGivenKey, acceptsWith, expectation_proj_ketbra, Law.ex_const]
  rfl

theorem acceptsWith_mem (A : Attacker X Y) {E} (h : IsEffect E) (world : Law (X → Y)) :
    0 ≤ acceptsWith A E world ∧ acceptsWith A E world ≤ 1 := by
  have density (O : X → Y) := (A.state_isState (isUnitary_standardOracle O) A.queries).isDensity
  exact ⟨world.ex_nonneg _ fun O => expectation_nonneg h.posSemidef (density O).posSemidef,
    world.ex_le_const fun O => h.expectation_le_one (density O)⟩

theorem advantageGivenKey_le_one (A : Attacker X Y) {E : K → Op _} (h : ∀ k, IsEffect (E k)) (keys real ideal) :
    advantageGivenKey A E keys real ideal ≤ 1 :=
  keys.abs_ex_sub_le_const fun k => by
    have := acceptsWith_mem A (h k) (real k)
    have := acceptsWith_mem A (h k) ideal
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem advantage_le_one (A : Attacker X Y) (real ideal : Law (X → Y)) : advantage A real ideal ≤ 1 := by
  obtain ⟨E, effect, same⟩ := exists_effect (K := Unit) A
  exact (same (.pure ()) (fun _ => real) ideal).trans_le (advantageGivenKey_le_one A (fun _ => effect) _ _ _)

theorem advantageGivenKey_of_no_queries {A : Attacker X Y} (h : A.queries = 0) (E) (keys : Law K) (real ideal) :
    advantageGivenKey A E keys real ideal = 0 := by
  simp [advantageGivenKey, acceptsWith, h]

theorem advantage_triangle (A : Attacker X Y) (real middle ideal : Law (X → Y)) :
    advantage A real ideal ≤ advantage A real middle + advantage A middle ideal := abs_sub_le _ _ _

variable [Fintype M] [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype Ω'] [DecidableEq Ω'] [Nonempty Ω']

/-- Purifying a world does not change what the attacker sees. -/
theorem acceptsWith_law (A : Attacker X Y) (B : Op ((X × Y) × A.Work)) (O : Ω → X → Y) :
    acceptsWith A (Bᴴ * B) (law O) = normSq (onAttacker B *ᵥ purified A O A.queries) := by
  rw [normSq_eq_sum_snd, acceptsWith, ex_law, ex_unif, sum_div]
  refine sum_congr rfl fun ω _ => ?_
  simp only [← normSq_mulVec_eq_expectation]
  rw [div_eq_inv_mul, ← norm_uniformKet_sq ω, ← normSq_smul, ← mulVec_smul]
  simp only [onAttacker, kronecker_one_mulVec, purified, mul_comm]
  rfl

theorem advantageGivenKey_le_of_close {A : Attacker X Y} {keys : Law K} {real : K → Ω' → X → Y} {ideal : Ω → X → Y}
    {V : K → Matrix M Ω' ℂ} {Γ : K → Matrix M Ω ℂ} {yes no : K → Op ((X × Y) × A.Work)} {ε : ℝ}
    (total : ∀ k ψ, normSq (yes k *ᵥ ψ) + normSq (no k *ᵥ ψ) = normSq ψ) (hV : ∀ k, IsIsometry (V k))
    (hΓ : ∀ B ∈ [yes, no], (rms keys fun k => onMemory (Γ k) *ᵥ onAttacker (B k) *ᵥ purified A ideal A.queries) ≤
      rms keys fun k => onAttacker (B k) *ᵥ purified A ideal A.queries)
    (close : (rms keys fun k =>
      onMemory (V k) *ᵥ purified A (real k) A.queries - onMemory (Γ k) *ᵥ purified A ideal A.queries) ≤ ε) :
    let advantage := advantageGivenKey A (fun k => (yes k)ᴴ * yes k) keys (fun k => law (real k)) (law ideal)
    advantage ≤ 2 * ε ∧ advantage ≤ √(ε ^ 2 + (1 - (rms keys fun k => onMemory (Γ k) *ᵥ purified A ideal A.queries) ^ 2)) := by
  have split {M : Type} [Fintype M] [DecidableEq M] (ζ : K → Ket (Joint X Y A.Work M)) :
      (rms keys fun k => onAttacker (yes k) *ᵥ ζ k) ^ 2 + (rms keys fun k => onAttacker (no k) *ᵥ ζ k) ^ 2 = rms keys ζ ^ 2 := by
    simp only [rms_sq, ← Law.ex_add]
    refine keys.ex_congr fun k => ?_
    rw [normSq_eq_sum_snd, normSq_eq_sum_snd, normSq_eq_sum_snd (ζ k), ← sum_add_distrib]
    simp only [onAttacker, kronecker_one_mulVec, total]
  have reverse (B : K → Op (Joint X Y A.Work M)) (φ χ : K → Ket (Joint X Y A.Work M)) :
      ((rms keys fun k => B k *ᵥ φ k) - rms keys fun k => B k *ᵥ χ k) ^ 2 ≤ (rms keys fun k => B k *ᵥ (φ k - χ k)) ^ 2 := by
    simp only [mulVec_sub]
    exact sq_le_sq' (abs_le.1 (abs_rms_sub_le _ _)).1 (abs_le.1 (abs_rms_sub_le _ _)).2
  have accepts (k : K) : normSq (onAttacker (yes k) *ᵥ purified A (real k) A.queries) =
      normSq (onAttacker (yes k) *ᵥ onMemory (V k) *ᵥ purified A (real k) A.queries) := by
    rw [onAttacker_onMemory, (isIsometry_atQuery fun _ => hV k).normSq_mulVec]
  simp only [advantageGivenKey, acceptsWith_law, accepts, ← rms_sq]
  rw [← split fun k => onMemory (Γ k) *ᵥ purified A ideal A.queries]
  refine abs_sq_sub_sq_le (rms_nonneg _ _) (rms_nonneg _ _) (rms_nonneg _ _) (rms_nonneg _ _) ((rms_nonneg _ _).trans close)
    ((split _).trans ?_) ((split _).trans ?_) ?_ ?_ ?_
  · simp only [rms_sq, (isIsometry_atQuery fun _ => hV _).normSq_mulVec, (reachable_purified A _ _).isState.normSq_eq, Law.ex_const]
  · simp only [rms_sq, (reachable_purified A _ _).isState.normSq_eq, Law.ex_const]
  · simpa only [onAttacker_onMemory] using hΓ yes (by simp)
  · simpa only [onAttacker_onMemory] using hΓ no (by simp)
  · exact (add_le_add (reverse _ _ _) (reverse _ _ _)).trans ((split _).trans_le (pow_le_pow_left₀ (rms_nonneg _ _) close 2))

end QuantumLubyRackoff
