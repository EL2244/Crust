import LinearLength.Cited.LinearExpanders
import LinearLength.Encryption
import LinearLength.Scheme.Advice

/-!
# Expansion on sets of linear size (Remark 4.4)

The note on dual distance has hypergraphs with multipliers that are sparse up to a constant fraction of their blocks. It
shows only that they exist, so we give them to the algorithms as advice. Otherwise the proof is that of Corollary 1.4.
-/

namespace LinearLength
open Complexity Cryptography Filter

/-- **Remark 4.4.** -/
theorem encryption_from_linear_expanders : EncryptionFromLinearExpanders := by
  intro η zero_le lt_one hard
  obtain ⟨nonneg, below⟩ : (0 : ℝ) ≤ η ∧ (η : ℝ) < 1 := by exact_mod_cast And.intro zero_le lt_one
  obtain ⟨F, _, _, _, H, T, D, δ, δ_pos, γ, γ_pos, short, long, few_unknowns, partite, degree, sparse, multipliers⟩ :=
    exists_linearly_sparse_blocks (half_pos (ψ_pos below))
  -- Both lists are `(3 D, δ N / 27)`-expanders, so they are hard over some field that is large enough for decryption.
  obtain ⟨key, ciphertext⟩ := areExpanders_of_isSparse (R := (δ / 27 * ·)) (radius := (δ * ·))
    (tendsto_atTop_mono long tendsto_id) degree (.of_forall sparse) <| .of_forall fun M N few =>
      calc δ / 27 * N ≤ δ / 27 * (27 * M) := mul_le_mul_of_nonneg_left (by exact_mod_cast few) (by positivity)
        _ = δ * M := by ring
  obtain ⟨n, large, hard⟩ := ((eventually_ge_atTop ⌈8 * Real.logb 2 (Fintype.card F) / (γ * ψ η)⌉₊).and
    (hard (3 * D) (δ / 27) (by positivity))).exists
  have weak := isWeaklySecure_scheme nonneg below γ_pos long partite degree multipliers (Nat.ceil_le.1 large)
    (hard _ key) (hard _ ciphertext)
  -- The hypergraphs and their multipliers are the advice.
  let _ : Coded F := .comap _ (Fintype.equivFin F).injective
  have few_edges := pbound_of_polyBounded short
  obtain ⟨_, _, e, parameter, advice, computed⟩ :=
    exists_computed_from_advice H T few_edges (few_edges.of_le few_unknowns)
  exact weak.nonUniformEncryptionExists (computed.feasible n zero_le lt_one.le) parameter advice

end LinearLength
