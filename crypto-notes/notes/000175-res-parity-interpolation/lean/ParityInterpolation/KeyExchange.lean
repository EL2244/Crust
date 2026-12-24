import ParityInterpolation.Interpolants
import Shared.LinearAlgebra.GrowthTactic

/-!
# Key exchanges that agree for a simple reason (Section 4)

If the key is 0 then `A` has a solution, and if it is 1 then `B` has one. So whoever names the side that has none has learned
the key.
-/

namespace ParityInterpolation

open Complexity ProofSystems

/-- **Corollary 4.1.** -/
theorem eavesdropper : Eavesdropper := by
  obtain ⟨M, c, names⟩ := interpolation
  refine ⟨M, c, fun _ _ _ P n x A B lines agree proof a b => ?_⟩
  obtain ⟨side, outputs, unsatisfiable⟩ := names n A B lines proof.refutes (x (P.transcript a b))
  suffices side = P.keyA a (P.transcript a b) from this ▸ outputs
  by_contra ne
  cases side
  · exact unsatisfiable (proof.one a b (by simpa [← agree a b] using ne))
  · exact unsatisfiable (proof.zero a b (by simpa using ne))

theorem Refutes.symm {n : ℕ} {A B : CNF ℕ} {lines : List (LinearClause ℕ)} (h : Refutes n A B lines) : Refutes n B A lines := by
  refine ⟨Finset.inter_comm A.vars B.vars ▸ h.shared, h.refutation.1.mono ?_, h.refutation.2⟩
  rintro _ _ (clause | follows)
  exacts [.clause ((List.perm_append_comm.map _).subset clause), .implied follows]

/-- An interpolant for `B` and `A` computes the key. -/
theorem eavesdropper_circuit : EavesdropperCircuit := by
  obtain ⟨c, circuit⟩ := interpolants
  refine ⟨c, fun _ _ _ P n x A B lines agree proof => ?_⟩
  obtain ⟨f, size, separates⟩ := circuit n B A lines proof.refutes.symm
  refine ⟨f, Finset.union_comm B.vars A.vars ▸ size, fun a b => ?_⟩
  cases key : P.keyA a (P.transcript a b)
  exacts [(separates _).2 (proof.zero a b key), (separates _).1 (proof.one a b (agree a b ▸ key))]

/-- The eavesdropper's circuit must be larger than `2 ^ κ`, so `κ = O(log⁸ S)`. -/
theorem long_proofs_of_agreement : LongProofsOfAgreement := by
  obtain ⟨c, circuit⟩ := eavesdropper_circuit
  refine ⟨1 / (2 * c + 1), by positivity, fun k => ?_⟩
  filter_upwards [show ∀ᶠ κ : ℕ in Filter.atTop, (κ ^ k + 2) ^ (c * 2) ≤ 2 ^ κ by growth]
  intro κ poly _ _ _ P n x A B lines agree proof few secure
  obtain ⟨f, size, computes⟩ := circuit _ _ _ P n x A B lines agree proof
  have big : 2 ^ κ ≤ 2 ^ (c * lines.length.log2 ^ 8) * (κ ^ k + 2) ^ c :=
    le_of_not_ge fun le => secure ⟨f, size.mono (le_trans (by unfold quasipoly; gcongr) le), computes⟩
  have S_ge := Nat.log2_self_le (List.length_pos_of_mem proof.refutes.refutation.2).ne'
  generalize lines.length.log2 = L at big S_ge
  have exponents : κ * 2 ≤ c * L ^ 8 * 2 + κ := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    calc 2 ^ (κ * 2) ≤ (2 ^ (c * L ^ 8) * (κ ^ k + 2) ^ c) ^ 2 := (pow_mul ..).trans_le (Nat.pow_le_pow_left big 2)
      _ = 2 ^ (c * L ^ 8 * 2) * (κ ^ k + 2) ^ (c * 2) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ _ := (Nat.mul_le_mul_left _ poly).trans_eq (pow_add ..).symm
  have κ_le : κ ≤ ((2 * c + 1) * L) ^ 8 :=
    calc κ ≤ (2 * c + 1) * L ^ 8 := by linarith [Nat.zero_le (L ^ 8)]
      _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)).trans_eq (mul_pow ..).symm
  have root : (κ : ℝ) ^ (1 / 8 : ℝ) ≤ (2 * c + 1) * L := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)]
    exact_mod_cast κ_le
  calc _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by rwa [one_div, inv_mul_le_iff₀ (by positivity)])
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast S_ge

end ParityInterpolation
