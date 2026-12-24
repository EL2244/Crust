import ApproximateObfuscation.Statements
import ApproximateObfuscation.Obfuscators.OneBit
import ApproximateObfuscation.Obfuscators.RandomOracle

/-!
# Consequences for obfuscators (Section 7)

Theorem 1.1 gives a family whose secret is hidden from queries, but can be guessed from any obfuscation with an error below one
half. Such a family has no obfuscator (`Prefixes`). For the other two corollaries, we first remove the random oracle
(`RandomOracle`), or pass to the parities of the output (`OneBit`).
-/

namespace ApproximateObfuscation.RobustlyUnobfuscatableFunctions

open Complexity Cryptography

/-- Take the family of Theorem 1.1 for a constant `p` with `ε < 1 / 2 - 1 / p`. -/
theorem exists_guessable (robust : RobustlyUnobfuscatableFunctions) {𝒜 : Attackers} (oneWay : OneWayFunctionsExist 𝒜) {ε : ℝ}
    (small : ε < 1 / 2) : ∃ F : Family, F.IsEfficient ∧ F.Hides 𝒜 ∧ F.Guessable ε := by
  obtain ⟨M, margin⟩ := exists_nat_one_div_lt (sub_pos.2 small)
  obtain ⟨F, efficient, hides, extractable⟩ :=
    robust 𝒜 oneWay (fun _ => M + 3) (fun _ => by omega) ⟨M + 3, fun _ => Nat.le_add_left ..⟩
  have below (p : ℕ) (pos : 0 < p) (lt : p < M + 3) : 1 / ((M + 3 : ℕ) : ℝ) < 1 / p :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast lt)
  have first := below 2 two_pos (by omega)
  have second := below (M + 1) M.succ_pos (by omega)
  refine ⟨F, efficient, hides, extractable.guessable ?_ ?_⟩ <;> push_cast at * <;> linarith

/-- **Corollary 7.2.** -/
theorem noApproximateObfuscator (robust : RobustlyUnobfuscatableFunctions) : NoApproximateObfuscator := by
  intro 𝒜 oneWay ε small
  obtain ⟨F, efficient, hides, guessable⟩ := robust.exists_guessable oneWay small
  obtain ⟨Γ⟩ := efficient.circuits
  exact guessable.no_obfuscator efficient hides Γ fun _ _ => trivial

/-- **Corollary 7.3.** -/
theorem noRandomOracleObfuscator (robust : RobustlyUnobfuscatableFunctions) : NoRandomOracleObfuscator := by
  intro oneWay ε small
  obtain ⟨ε', larger, small'⟩ := exists_between small
  obtain ⟨F, efficient, hides, guessable⟩ := robust.exists_guessable oneWay small'
  obtain ⟨Γ⟩ := efficient.circuits
  obtain ⟨k, wide⟩ := Γ.exists_size_le efficient
  refine ⟨F, fun n κ => ⟨Γ.count n, Γ.gates n κ⟩, efficient,
    efficient_iff.2 (PTree.node Γ.ptime_count.weaken (efficient_iff.1 Γ.efficient_gates)), Γ.run_gates, fun ⟨O, hO⟩ => ?_⟩
  have plain := hO.remove_oracle ⟨k, fun _ ⟨n, κ, eq⟩ => eq ▸ wide n κ⟩ larger
  exact guessable.no_obfuscator efficient hides Γ (by exact fun n κ => ⟨n, κ, rfl⟩) plain

/-- **Corollary 7.4.** -/
theorem noOneBitObfuscator (robust : RobustlyUnobfuscatableFunctions) : NoOneBitObfuscator := by
  intro 𝒜 oneWay ε small
  obtain ⟨θ, above, below⟩ : ∃ θ : ℝ, max 0 (2 * ε) < θ ∧ θ < 1 / 4 := exists_between (max_lt (by norm_num) (by linarith))
  obtain ⟨pos, twice⟩ := max_lt_iff.1 above
  obtain ⟨ε', larger, small'⟩ : ∃ ε', ε / θ < ε' ∧ ε' < 1 / 2 := exists_between ((div_lt_iff₀ pos).2 (by linarith))
  obtain ⟨F, efficient, hides, guessable⟩ := robust.exists_guessable oneWay small'
  -- The string `u` is padded to a length that grows with `n`, so that the number of inputs still determines `n`.
  obtain ⟨c, short⟩ := polyBounded_of_pbound efficient.outputs.ptime.pbound
  have width : PTime enc (poly c) := .poly c .self
  have efficient' := efficient.parities width fun _ _ le => Nat.add_le_add_right (Nat.pow_le_pow_left le c) c
  obtain ⟨Γ⟩ := efficient'.circuits
  exact (guessable.parities efficient width short pos below larger).no_obfuscator efficient' (hides.parities efficient width) Γ
    fun _ _ => rfl

end ApproximateObfuscation.RobustlyUnobfuscatableFunctions
