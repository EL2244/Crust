import EitherKEM.Numbers.FromDecoding
import EitherKEM.Numbers.FromLWE
/-!
# Theorem 4.1 and its consequences, given the security of ShannonKEM

Each part of the theorem has two cases, according to which problem is hard.
-/
noncomputable section
namespace EitherKEM
open ShannonKEM.KEM Numbers

theorem classical_security_of (shannonKEM : Companions.ClassicalBound) : ClassicalSecurity := by
  intro L listed W assumed exposed either X J few E
  -- A classical attacker is a quantum attacker without gates.
  obtain ⟨M, cost, noGates, -, same⟩ := exists_quantum_of_classical E
  rw [← cost, ← accepts_eq same]
  rcases either with ⟨hard, secret⟩ | ⟨hard, secret⟩
  · exact classical_from_decoding listed assumed X few M shannonKEM noGates hard secret
  · exact classical_from_lwe listed assumed X few M noGates hard secret

theorem advantage_le_one {L : Level} {J : ℕ} (X : L.Implementation) (exposed : Set Part) (E : L.QuantumAttacker J) :
    X.advantage exposed E.accepts ≤ 1 := by
  have game (real : Bool) : X.eitherKEM.game (X.hint exposed) E.accepts real ∈ Set.Icc 0 1 := by
    refine ex_mem_Icc fun H => ex_mem_Icc fun σ => ?_
    cases X.eitherKEM.keyPair H σ
    exacts [⟨le_rfl, zero_le_one⟩, ex_mem_Icc fun _ => ex_mem_Icc fun _ => ⟨E.accepts_nonneg .., E.accepts_le_one ..⟩]
  exact Real.dist_le_of_mem_Icc_01 (game true) (game false)

theorem quantum_security_of (shannonKEM : Companions.QuantumBound) : QuantumSecurity := by
  intro L listed W assumed exposed D deep either X J few E depth
  rcases le_total (L.shannon.keySearch (L.T' E.classicalCost J) E.gates D) (1 / 4) with cheap | costly
  · rcases either with ⟨hard, secret⟩ | ⟨hard, secret⟩
    · exact quantum_from_decoding listed assumed X few E shannonKEM deep depth hard secret cheap
    · exact quantum_from_lwe listed assumed X few E deep depth hard secret cheap
  · -- The claimed bound is above 1.
    linarith [advantage_le_one X exposed E, Real.le_sqrt_of_sq_le (x := 1 / 2) (costly.trans' (by norm_num))]

theorem attack_solves_both_of (security : ClassicalSecurity) : AttackSolvesBoth := by
  intro X E better
  have neither (hard : level1.EitherIsHard _ ∅) : False :=
    better.not_ge (security level1 (.head _) _ (.head _) ∅ hard X 1 le_rfl E)
  exact ⟨fun hard => neither (.inl ⟨hard, id⟩), fun hard => neither (.inr ⟨hard, id⟩)⟩

/-- Each level divides the chance of key search by at least 2^64, and `2.1 √(γ / 2^64) ≤ γ + 2^-63`. -/
theorem sqrt_keySearch_le {upper lower : QuantumLevel}
    (apart : lower.lam + 64 ≤ upper.lam ∧ lower.η + 64 ≤ upper.η ∧ lower.twoβ + 64 ≤ upper.twoβ) (T g D : ℕ) :
    2.1 * √(upper.keySearch T g D) ≤ lower.keySearch T g D + 1 / 2 ^ 63 := by
  have each {a b : ℕ} (h : a + 64 ≤ b) (x : ℝ) (nonneg : 0 ≤ x) : x / 2 ^ b ≤ x / 2 ^ a / 2 ^ 64 := by
    rw [div_div, ← pow_add]
    exact div_le_div₀ nonneg le_rfl (by positivity) (pow_le_pow_right₀ one_le_two h)
  have less : upper.keySearch T g D ≤ lower.keySearch T g D / 2 ^ 64 := by
    rw [QuantumLevel.keySearch, QuantumLevel.keySearch, add_div, ← min_div_div_right (by positivity)]
    exact add_le_add (each apart.1 _ (by positivity))
      (min_le_min (each apart.2.1 _ (by positivity)) (each apart.2.2 _ (by positivity)))
  have nonneg : 0 ≤ upper.keySearch T g D := add_nonneg (by positivity) (le_min (by positivity) (by positivity))
  linarith [sq_nonneg (√(upper.keySearch T g D) - 1.05 / 2 ^ 64), Real.sq_sqrt nonneg]

theorem one_level_lower_of (security : QuantumSecurity) : OneLevelLower := by
  intro L lower pair W assumed exposed D deep either X J few E depth
  rcases List.mem_pair.1 pair with same | same <;> cases same <;>
    exact (security _ (by simp [levels]) W assumed exposed D deep either X J few E depth).trans
      (sqrt_keySearch_le (by decide +kernel) ..)

end EitherKEM
