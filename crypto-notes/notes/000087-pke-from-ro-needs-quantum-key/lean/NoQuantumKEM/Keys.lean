import NoQuantumKEM.Keys.Span
import NoQuantumKEM.Reading.Information
import Shared.LinearAlgebra.Logb

/-!
# The two hypotheses on the keys

Lemma 9.1 of the paper. Under either hypothesis of Theorem 1.1, the public key reveals at most `S` bits about the
oracle, and the secret key can be stored in `S` qubits.

If `gen` makes few queries, both facts come from the small subspace that contains its final state. The paper proves the
first by Fourier analysis. Here we compare the public key with the one that the maximally mixed state of the subspace
would give.
-/

noncomputable section
namespace NoQuantumKEM.KEM
open Matrix Finset Shared.Quantum

variable {X Y : Register} [AddCommGroup Y] {S n : ℕ}

/-- The distribution of the public key, given the oracle. -/
def publicKey (M : KEM X Y) (H : X → Y) : Law M.PublicKey := lawOf M.gen (isUnitary_standardOracle H)

/-- A way to store in `S` qubits the secret key that comes with `pk`. Unpacking it takes no queries. -/
structure ShortKey (M : KEM X Y) (pk : M.PublicKey) (S : ℕ) : Type 1 where
  Witness : Register
  card_le : Fintype.card Witness ≤ 2 ^ S
  packed : (X → Y) → Op Witness
  isDensity : ∀ H, IsDensity (packed H)
  unpack : Op Witness → Op M.SecretKey
  isChannel : IsChannel unpack
  unpack_packed : ∀ H, stateWith M.gen (standardOracle H) pk = probOf M.gen (standardOracle H) pk • unpack (packed H)

variable {M : KEM X Y}

/-! ## Short keys -/

theorem shortKey_of_short (short : Fintype.card M.SecretKey ≤ 2 ^ S) (pk : M.PublicKey) :
    Nonempty (M.ShortKey pk S) := by
  choose τ density e using fun H : X → Y => exists_stateWith_eq M.gen (isUnitary_standardOracle H) pk
  exact ⟨M.SecretKey, short, τ, density, _, isChannel_id, e⟩

/-! ## Few queries -/

theorem spanDim_le_of_few_queries (few : M.gen.queries * Real.logb 2 (Fintype.card Y * Fintype.card X) ≤ S) :
    spanDim (finalState M.gen) ≤ 2 ^ S := by
  have pos : (0 : ℝ) < Fintype.card Y * Fintype.card X :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  rw [← Real.logb_pow, Real.logb_le_iff_le_rpow one_lt_two (pow_pos pos _), Real.rpow_natCast] at few
  exact (spanDim_finalState_le M.gen).trans (by exact_mod_cast few)

theorem revealsAtMost_of_spanDim_le (h : spanDim (finalState M.gen) ≤ 2 ^ S) : RevealsAtMost M.publicKey S := by
  have := M.gen.nonempty.2.2
  have := Classical.decEq M.gen.Discarded
  obtain ⟨W, V, c, few, isometry, e⟩ := exists_isometry_of_spanDim_le h
  have measure := (isPOVM_proj fun z : (M.PublicKey × M.SecretKey) × M.gen.Discarded => z.1.1).conj isometry
  refine ⟨measure.law isDensity_maximallyMixed, fun H pk => ?_⟩
  have state : IsState (c H) := by rw [IsState, ← isometry.normSq_mulVec, ← e]; exact isState_finalState M.gen H
  calc (M.publicKey H).mass pk ≤ Fintype.card W * (measure.law isDensity_maximallyMixed).mass pk := by
        rw [publicKey, mass_lawOf, probOf, QueryChannel.prob, run_eq_finalState, expectation_proj_traceRight, e,
          ← conj_ketbra, expectation_conj, IsPOVM.mass_law]
        exact state.isDensity.expectation_le_card_mul (measure.posSemidef pk)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few) (Law.mass_nonneg _ _)

theorem shortKey_of_spanDim_le (h : spanDim (finalState M.gen) ≤ 2 ^ S) (pk : M.PublicKey) :
    Nonempty (M.ShortKey pk S) := by
  have := M.gen.nonempty.2.2
  have := Classical.decEq M.gen.Discarded
  obtain ⟨W, V, c, few, isometry, e⟩ := exists_isometry_of_spanDim_le <|
    (spanDim_comp_le (.funLeft ℂ ℂ fun z : M.SecretKey × M.gen.Discarded => ((pk, z.1), z.2)) _).trans h
  have channel := isometry.isChannel_traceRight
  have unpacked (H : X → Y) : stateWith M.gen (standardOracle H) pk = traceRight (V * ketbra (c H) (c H) * Vᴴ) := by
    rw [stateWith, run_eq_finalState, conj_ketbra, ← e]
    rfl
  choose τ density scaled using fun H => exists_normalized (posSemidef_ketbra (c H))
  refine ⟨W, few, τ, density, _, channel, fun H => ?_⟩
  rw [← trace_stateWith, unpacked, channel.trace_eq, ← channel.hasKraus.map_real_smul, ← scaled]

/-! ## Either hypothesis -/

/-- **Lemma 9.1**, inequality (9.1). -/
theorem HasSize.revealsAtMost (h : M.HasSize S n) : RevealsAtMost M.publicKey S :=
  h.keys.elim (fun short => .of_card_le short.1) fun few =>
    revealsAtMost_of_spanDim_le (spanDim_le_of_few_queries few)

/-- **Lemma 9.1**, the second sentence. -/
theorem HasSize.shortKey (h : M.HasSize S n) (pk : M.PublicKey) : Nonempty (M.ShortKey pk S) :=
  h.keys.elim (fun short => shortKey_of_short short.2 pk) fun few =>
    shortKey_of_spanDim_le (spanDim_le_of_few_queries few) pk

end NoQuantumKEM.KEM
