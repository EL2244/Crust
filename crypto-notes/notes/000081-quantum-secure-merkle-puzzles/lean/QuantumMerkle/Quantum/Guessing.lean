import QuantumMerkle.Quantum.Adversary
import Shared.Quantum.Algorithms.Classical

/-! # A key that cannot be recognized cannot be found

An algorithm that finds a key gives a test for it: run the algorithm, and compare its output with the challenge. A uniform
challenge passes with probability `1 / 2 ^ b`. -/

namespace QuantumMerkle
open Complexity Cryptography Shared.Quantum
variable {X Ω M₁ Mem M₂ : Type} [Fintype X] [DecidableEq X] [Fintype Ω] [DecidableEq Ω] {b T : ℕ}

theorem exists_test (A : QueryAlgorithm (X × Str b) (Str b)) (challenge : Str b) : ∃ B : QueryAlgorithm (X × Str b) Bool,
    B.queries ≤ A.queries ∧ ∀ H : X → Str b, B.acceptance (standardOracle H) = A.prob (standardOracle H) (· = challenge) := by
  have unitary (H : X → Str b) := isUnitary_standardOracle H
  obtain ⟨B, queries, outputs⟩ := (A.hasQueryAlgorithm unitary).map fun y => decide (y = challenge)
  refine ⟨B, queries, fun H => ?_⟩
  rw [QueryAlgorithm.acceptance, outputs, Law.pr_map, ← A.pr_law (unitary H)]
  simp only [decide_eq_true_eq]

theorem ex_prob_eq_challenge (A : QueryAlgorithm (X × Str b) (Str b)) (H : X → Str b) :
    ((unif (Str b)).ex fun challenge => A.prob (standardOracle H) (· = challenge)) = 1 / 2 ^ b := by
  simp only [← A.pr_law (isUnitary_standardOracle H), Law.pr_eq]
  rw [Law.ex_comm]
  refine (Law.ex_congr _ fun y => ?_).trans (Law.ex_const _ _)
  simp only [eq_comm (a := y), ← Law.pr_eq, pr_unif_eq]
  simp

/-- In a secure protocol, Eve does not find Bob's key. -/
theorem Protocol.Secure.ex_prob_key_le {P : Protocol X b M₁ Mem M₂} {ε : ℝ} (secure : P.Secure T ε)
    (A : M₁ × M₂ → QueryAlgorithm (X × Str b) (Str b)) (budget : ∀ messages, (A messages).queries ≤ T) :
    ((randomOracle X (Str b)).ex fun H => (P H).session.ex fun r => (A r.1).prob (standardOracle H) (· = r.2)) ≤
      ε + 1 / 2 ^ b := by
  choose Eve queries accepts using fun messages => exists_test (A messages)
  have bound := (le_abs_self _).trans (secure Eve fun m c => (queries m c).trans (budget m))
  simp only [accepts, ex_prob_eq_challenge, Law.ex_sub, Law.ex_const] at bound
  linarith

/-- If an adversary matrix makes any two values of a key hard to tell apart, then a uniform key is hard to find. -/
theorem ex_prob_key_le {μ : Law Ω} {H : Ω → Str b → X → Str b} {α β ρ : ℝ} {Γ : Op Ω}
    (adversary : ∀ K : F2 → Str b, IsAdversaryMatrix μ (fun ω c => H ω (K c)) α β Γ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hρ : ρ ∈ Set.Ioc 0 1) (A : QueryAlgorithm (X × Str b) (Str b)) (budget : β * A.queries ≤ ρ) :
    ((unif (Str b)).ex fun K => μ.ex fun ω => A.prob (standardOracle (H ω K)) (· = K)) ≤ (α + ρ) * Real.exp 1 + 1 / 2 ^ b := by
  have ρ0 := hρ.1
  have each (K : Str b) : (μ.ex fun ω => A.prob (standardOracle (H ω K)) (· = K) - A.prob (standardOracle (H ω 0)) (· = K)) ≤
      (α + ρ) * Real.exp 1 := by
    obtain ⟨B, queries, accepts⟩ := exists_test A K
    calc _ = μ.ex fun ω => (unif F2).ex fun c => bitSign c * (1 - 2 * B.acceptance (standardOracle (H ω (c • K)))) :=
          Law.ex_congr _ fun ω => by
            rw [ex_unif_F2, bitSign_zero, bitSign_one, zero_smul, one_smul, accepts, accepts]
            ring
      _ ≤ (α + ρ) * Real.exp (β * B.queries / ρ) := (le_abs_self _).trans ((adversary (· • K)).correlation_le hρ B)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 <| (div_le_one ρ0).2 <|
          (mul_le_mul_of_nonneg_left (Nat.cast_le.2 queries) hβ).trans budget) (by linarith)
  have mean := (unif (Str b)).ex_le_const each
  rw [Law.ex_comm] at mean ⊢
  simp only [Law.ex_sub, ex_prob_eq_challenge, Law.ex_const] at mean
  linarith

end QuantumMerkle
