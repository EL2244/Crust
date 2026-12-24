import ShallowCiphers.Formulas.FromSecurity
import ShallowCiphers.LowRank

/-! # The two descriptions of the table of a secure shallow cipher

It has low rank because it is shallow, and it looks random because the cipher is secure. The main theorem assumes less of
the cipher and does not use this picture. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

theorem CipherFamily.Shallow.forFixedKeys {E : CipherFamily} (h : E.Shallow) : E.ShallowForFixedKeys :=
  h.imp fun _ shallow => shallow.mono fun n shallow allowed k j =>
    (shallow allowed j).comp_proj (f := fun x : Str n => (k, x)) (by fun_prop)

theorem cipher_tables_have_hidden_low_rank : Statements.CipherTablesHaveHiddenLowRank := by
  rintro E s δ ⟨c, shallow⟩ secure δ_pos δ_lt
  obtain ⟨k, large⟩ := exists_nat_gt (1 / δ)
  rw [div_lt_iff₀ δ_pos] at large
  obtain ⟨α, α_lt, lowRank⟩ := shallow_functions_have_low_rank (c * (2 * k))
  have grows : Tendsto (fun n : ℕ => ⌊(n : ℝ) ^ δ⌋₊) atTop atTop := by growth
  have fits : ∀ᶠ n : ℕ in atTop, n ≤ ⌊(n : ℝ) ^ δ⌋₊ ^ k ∧ 2 * ⌊(n : ℝ) ^ δ⌋₊ + 4 ≤ n := by growth
  refine ⟨α, α_lt, ?_⟩
  filter_upwards [shallow, secure, grows.eventually (lowRank.and (tendsto_log2.eventually_ge_atTop 1)), fits]
    with n shallow secure ⟨lowRank, log_pos⟩ ⟨polynomial, room⟩ allowed j μ table
  refine ⟨fun key => lowRank _ ?_, (secure allowed).imp fun keys secure => ?_⟩
  · -- As n ≤ μ^k, a depth of O(log n) is O(log μ).
    have log : n.log2 ≤ 2 * k * μ.log2 := (log2_le_of_le_pow polynomial).trans (by simp only [μ]; nlinarith)
    exact ((shallow allowed key j).comp_proj (isProj_resize (m := μ))).mono (by linarith [Nat.mul_le_mul_left c log])
  · exact (cipher_table_looks_random room j secure).mono le_rfl (by norm_num)

end ShallowCiphers
