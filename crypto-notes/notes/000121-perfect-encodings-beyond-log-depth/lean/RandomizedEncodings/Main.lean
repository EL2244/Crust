import RandomizedEncodings.FewSteps
import RandomizedEncodings.Garbling.Theorem
import RandomizedEncodings.Protocols.Transfers
import RandomizedEncodings.Protocols.ThreeRounds

/-! # The theorem, its corollary and the two protocols

Theorem 7.7 (`few_steps`) gives one encoding that has all the properties of Theorem 1.1 and of Corollary 1.2. Being
decomposable, it is a round of oblivious transfers. Being of degree 3, it can be computed by many parties in three
rounds. -/

noncomputable section

namespace RandomizedEncodings

open Complexity in
/-- The theorem of Applebaum, Ishai and Kushilevitz, in the terms of the statements: a circuit of depth `d` has a local
encoding with `2 ^ O(d)` bits for each output. -/
theorem local_encoding_of_depth {ℓ k s d : ℕ} {f : Str ℓ → Str k} (h : HasSizeDepth f s d) :
    ∃ E : RandomizedEncoding ℓ k, E.IsPerfect f ∧ E.IsDecomposable ∧ E.HasDegree 3 ∧ E.HasLocality 4 ∧
      E.coins ≤ k * 8 ^ (11 * d) ∧ E.length ≤ k * 8 ^ (11 * d) ∧ MapInSize .binary E.decoder (k * 8 ^ (11 * d)) := by
  have formulas : HasLocalEncoding
      (fun z (x : Option (Fin k) → F2) => labels (outputBit f) (fun i => (x none, x (some i))) z)
      (k * 8 ^ (11 * d)) (2 * (11 * d)) := by
    simpa using HasLocalEncoding.each
      (f := fun z (x : Option (Fin k) → F2) => labels (outputBit f) (fun i => (x none, x (some i))) z) fun i =>
        Labelable.of_hasDepth (h.hasDepth i) (fun z (_ : Option (Fin k) → F2) => z)
          (Set.forall_mem_range.2 Labelable.input) _ _ _ isWiring_id (.coord none) _ _ _ isWiring_id (.coord (some i))
  obtain ⟨E, perfect, decomposable, degree, locality, coins, length, -, -, decoder⟩ :=
    formulas.exists_randomizedEncoding
  exact ⟨E, perfect, decomposable, degree, locality, coins, length, decoder.size⟩

/-- One constant `c` and one encoding serve for both Theorem 1.1 and Corollary 1.2. -/
theorem one_encoding {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ a : ℕ, ∃ C : ℕ, ∀ n ≥ 2, ∀ (ℓ k : ℕ) (f : Str ℓ → Str k), Shallow (1 + c) a n f →
      ∃ E : RandomizedEncoding ℓ k, E.IsPerfect f ∧ E.IsDecomposable ∧ E.HasDegree 3 ∧ E.HasLocality 4 ∧
        Shallow (1 + δ) C n E.encoder ∧ Shallow (1 + δ) C n E.decoder ∧ Shallow (1 + δ) C n E.simulator := by
  obtain ⟨c, hc, encodings⟩ := few_steps.exists_garbling hδ
  refine ⟨c, hc, fun a => (encodings a).imp fun C encodings n hn ℓ k f hf => ?_⟩
  obtain ⟨E, h⟩ := encodings n hn ℓ k f hf
  exact ⟨E, h.perfect, h.decomposable, h.degree, h.locality, h.encoder, h.decoder, h.simulator⟩

theorem garbling : Garbling := by
  intro δ hδ
  obtain ⟨c, hc, encodings⟩ := one_encoding hδ
  refine ⟨c, hc, fun a => (encodings a).imp fun C encodings n hn ℓ k f hf => ?_⟩
  obtain ⟨E, perfect, decomposable, -, -, circuits⟩ := encodings n hn ℓ k f hf
  exact ⟨E, perfect, decomposable, circuits⟩

theorem local_garbling : LocalGarbling := by
  obtain ⟨c, hc, encodings⟩ := one_encoding one_pos
  refine ⟨c, hc, fun a => (encodings a).imp fun C encodings n hn ℓ k f hf => ?_⟩
  obtain ⟨E, perfect, decomposable, degree, locality, encoder, decoder, simulator⟩ := encodings n hn ℓ k f hf
  exact ⟨E, perfect, decomposable, degree, locality, HasSizeDepth.hasSize encoder, HasSizeDepth.hasSize decoder,
    HasSizeDepth.hasSize simulator⟩

theorem one_round_of_transfers : OneRoundOfTransfers := by
  obtain ⟨c, hc, encodings⟩ := local_garbling
  refine ⟨c, hc, fun a => ?_⟩
  obtain ⟨C, encodings⟩ := encodings a
  refine ⟨(C + 1) * 3, fun n hn ℓ k f hf owner => ?_⟩
  obtain ⟨E, perfect, decomposable, -, -, encoder, decoder, simulator⟩ := encodings n hn ℓ k f hf
  have le : n ^ C ≤ n ^ (C + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_mul]
  exact E.exists_transferProtocol perfect decomposable (le_trans hn (Nat.le_self_pow (by omega) n))
    (encoder.relax le) (decoder.relax le) (simulator.relax le) owner

theorem three_rounds : ThreeRounds := by
  obtain ⟨c, hc, encodings⟩ := local_garbling
  refine ⟨c, hc, fun a => ?_⟩
  obtain ⟨C, encodings⟩ := encodings a
  refine ⟨(C + 1) * 8 * 21, fun n hn ℓ k f hf parties pos owner => ?_⟩
  obtain ⟨E, perfect, -, degree, -, encoder, decoder, simulator⟩ := encodings n hn ℓ k f hf
  have large : 2 * parties ≤ (n * parties) ^ (C + 1) :=
    (Nat.mul_le_mul_right _ hn).trans (Nat.le_self_pow (by omega) _)
  have le : n ^ C ≤ (n * parties) ^ (C + 1) :=
    (Nat.pow_le_pow_right (by omega) C.le_succ).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right n pos) _)
  rw [pow_mul, pow_mul]
  exact E.exists_protocol perfect degree pos (by omega) (by omega) (encoder.relax le) (decoder.relax le)
    (simulator.relax le) owner

end RandomizedEncodings
