import NoQuantumKEM.Attack.RealOracle
import NoQuantumKEM.Background.Margin
import NoQuantumKEM.Keys

/-!
# Proof of Theorem 1.1

Section 10 of the paper. The attack itself is in the folder `Attack`:

* `Exchange`: the scheme with its public key fixed, and the test of a candidate key;
* `UniformOracle`: the walk decrypts if the unread values are uniform (this uses `Walk` and `Blocks`);
* `RealOracle`: what Eve reads first makes them look uniform (this uses `Reading`);
* `Parameters`: the count of the queries.

Here we apply it to a KEM, whose keys `Keys` has made short.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped Kronecker

variable {X Y In Out : Register} [AddCommGroup Y] {M : KEM X Y} {S n : ℕ}

/-- The KEM with the public key `pk`. Decryption begins by unpacking the secret key. -/
def KEM.exchange (size : M.HasSize S n) {pk : M.PublicKey} (key : M.ShortKey pk S) :
    Exchange X Y key.Witness M.Key M.Ciphertext n :=
  have weights := ((stateCosts_run (M.enc pk)).mono (Nat.le_of_add_right_le (size.queries pk))).exists_weights
  { bob H := (M.enc pk).run (standardOracle H) 1
    alice H ρ := (M.dec pk).run (standardOracle H) (onLeft key.unpack ρ)
    costs := ⟨_, _, size.queries pk, stateCosts_run _, (costs_run _).comap key.isChannel.onLeft⟩
    weight := weights.choose
    areQueryWeights := weights.choose_spec.1
    hybrid := weights.choose_spec.2 }

/-- Packing the secret key does not change the completeness. -/
theorem KEM.completeness_eq (size : M.HasSize S n) (key : ∀ pk, M.ShortKey pk S) :
    M.completeness =
      (joint M.publicKey).ex fun ω => (KEM.exchange size (key ω.1)).decrypts ω.2 ω.2 ((key ω.1).packed ω.2) := by
  simp only [completeness, joint, Law.ex_bind, Law.ex_map, publicKey, ex_lawOf, ← Exchange.decrypts_smul]
  refine Law.ex_congr _ fun H => sum_congr rfl fun pk _ => ?_
  have linear := (key pk).isChannel.hasKraus
  simp only [(key pk).unpack_packed, ← linear.map_real_smul, ← linear.onLeft_kronecker]
  rfl

/-- **Equation (10.1).** -/
theorem query_count : QueryCount := by
  obtain ⟨C, counts⟩ := Parameters.counts
  refine ⟨C, fun X Y _ M S n δ hS hn size hδ hδ1 => ?_⟩
  obtain ⟨k, hk, margin, k_le⟩ := exists_margin hS hδ hδ1
  let p : Parameters := ⟨n, k, δ / 16, hn, hS.trans hk, by positivity, by linarith⟩
  have key (pk) := (size.shortKey pk).some
  obtain ⟨T, eve, depth, costs, success⟩ := exists_attack p (fun pk => KEM.exchange size (key pk))
    (fun pk => (key pk).isDensity) size.revealsAtMost (fun pk => (key pk).card_le) hS hk margin
  obtain ⟨few_classical, few_quantum⟩ := counts p _ δ k_le rfl
  choose finish queries applies using costs
  refine ⟨fun pk => ⟨_, withLeaf (T pk), finish pk⟩, fun pk =>
    ⟨(atMost_withLeaf (depth pk)).mono (Nat.floor_mono few_classical),
      fun D => (Nat.cast_le.2 (queries pk D)).trans few_quantum⟩, ?_⟩
  rw [← KEM.completeness_eq size key] at success
  calc M.completeness - δ ≤ M.completeness - 8 * (δ / 16) := by linarith
    _ ≤ _ := success
    _ = _ := by simp only [← run_withLeaf, agreement, ← applies]; rfl

/-- A quantum algorithm can make the classical queries itself. -/
theorem TwoPhase.exists_queryChannel (A : TwoPhase X Y In Out) {a b c : ℝ} (h : A.QueriesAtMost a b) (ha : a ≤ c)
    (hb : b ≤ c) :
    ∃ B : QueryChannel (X × Y) In Out,
      B.queries ≤ 2 * c ∧ ∀ H, B.run (standardOracle H) = (A.afterReading H).run (standardOracle H) := by
  have nonneg : 0 ≤ c := (Nat.cast_nonneg _).trans ((h.2 (A.read.run 0)).trans hb)
  obtain ⟨B, queries, run⟩ := Costs.afterReading (h.1.mono (Nat.floor_mono ha)) fun notes =>
    (costs_run (A.finish notes)).mono (Nat.le_floor ((h.2 notes).trans hb))
  refine ⟨B, (Nat.cast_le.2 queries).trans ?_, fun H => funext (run H)⟩
  push_cast
  linarith [Nat.floor_le nonneg]

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := by
  obtain ⟨C, attack⟩ := query_count
  refine ⟨2 * |C|, fun X Y _ M S n δ hS hn size hδ hδ1 => ?_⟩
  obtain ⟨eve, queries, success⟩ := attack X Y M S n δ hS hn size hδ hδ1
  have one_le_K : 1 ≤ S + Real.logb 2 (1 / δ) :=
    le_add_of_le_of_nonneg (Nat.one_le_cast.2 hS) (Real.logb_nonneg one_lt_two ((one_le_div hδ).2 hδ1))
  generalize S + Real.logb 2 (1 / δ) = K at queries one_le_K ⊢
  have larger {a b c : ℕ} (ha : a ≤ 480) (hb : b ≤ 84) (hc : c ≤ 406) :
      C * n ^ a * K ^ b / δ ^ c ≤ |C| * n ^ 480 * K ^ 84 / δ ^ 406 :=
    div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (Nat.one_le_cast.2 hn) ha) (by positivity)
        (abs_nonneg C)) (pow_le_pow_right₀ one_le_K hb) (by positivity) (by positivity))
      (by positivity) (pow_le_pow_of_le_one hδ.le hδ1 hc)
  choose B few same using fun pk => (eve pk).exists_queryChannel (queries pk) (larger le_rfl le_rfl le_rfl)
    (larger (by norm_num) (by norm_num) (by norm_num))
  refine ⟨B, fun pk => (few pk).trans_eq (by ring), success.trans_eq ?_⟩
  simp only [KEM.twoPhaseSuccess, KEM.success, recovery_eq, same]

end NoQuantumKEM
