import NoQuantumKEM.Background.Agreement
import NoQuantumKEM.Background.Tables
import NoQuantumKEM.Background.Weights

/-!
# The scheme with its public key fixed

Once Eve knows the public key, she can run both `enc` and `dec`, with any oracles and any candidate for the secret key.
In particular she can test a candidate. Fixing the values that she has read gives an object of the same kind.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped Kronecker

/-- What remains of a KEM with `n` queries when the public key is fixed. -/
structure Exchange (X Y Witness Key Ciphertext : Register) [AddCommGroup Y] (n : ℕ) where
  /-- The joint state of Bob's key and ciphertext. -/
  bob : (X → Y) → Op (Key × Ciphertext)
  /-- Alice's decryption, from a secret key and a ciphertext. -/
  alice : (X → Y) → Op (Witness × Ciphertext) → Op Key
  costs : ∃ q r, q + r ≤ n ∧ StateCosts bob q ∧ Costs alice r
  /-- Bob's query weights. -/
  weight : (X → Y) → X → ℝ
  areQueryWeights : AreQueryWeights n weight
  hybrid : ∀ G G', traceDist (bob G) (bob G') ≤ hybridBound n weight G G'

namespace Exchange
variable {X Y Witness Key Ciphertext : Register} [AddCommGroup Y] {n : ℕ} (E : Exchange X Y Witness Key Ciphertext n)
  {τ : Op Witness}

theorem stateCosts_bob : StateCosts E.bob n := by
  obtain ⟨q, r, total, bob, -⟩ := E.costs
  exact bob.mono (by omega)

theorem costs_alice : Costs E.alice n := by
  obtain ⟨q, r, total, -, alice⟩ := E.costs
  exact alice.mono (by omega)

/-! ## Decrypting with a candidate key -/

/-- The probability that the secret key `τ` finds Bob's key, if he uses the oracle `G` and decryption uses `G'`. -/
def decrypts (G G' : X → Y) (τ : Op Witness) : ℝ := agreement (E.bob G) fun c => E.alice G' (τ ⊗ₖ c)

theorem isChannel_withKey (hτ : IsDensity τ) (G : X → Y) : IsChannel fun c : Op Ciphertext => E.alice G (τ ⊗ₖ c) :=
  ((StateCosts.const hτ).prepend.andThen E.costs_alice).isChannel G

theorem decrypts_smul (G G' : X → Y) (p : ℝ) (τ : Op Witness) : E.decrypts G G' (p • τ) = p * E.decrypts G G' τ := by
  simp only [decrypts, smul_kronecker, (E.costs_alice.isChannel G').hasKraus.map_real_smul, agreement_smul]

theorem decrypts_mem_Icc (hτ : IsDensity τ) (G G' : X → Y) : E.decrypts G G' τ ∈ Set.Icc 0 1 :=
  agreement_mem_Icc (E.stateCosts_bob.isDensity G) (E.isChannel_withKey hτ G')

/-- A key that works for `G'` also decrypts what Bob sends with `G`, if he has little weight where they differ. -/
theorem abs_decrypts_sub_le (hτ : IsDensity τ) (G G' : X → Y) :
    |E.decrypts G G' τ - E.decrypts G' G' τ| ≤ hybridBound n E.weight G G' :=
  (abs_agreement_sub_le (E.stateCosts_bob.isDensity G) (E.stateCosts_bob.isDensity G')
    (E.isChannel_withKey hτ G')).trans (E.hybrid G G')

/-- **The test** of Section 3: play Bob, decrypt with the candidate key, and accept if the two keys agree. -/
theorem exists_test : ∃ test : QueryChannel (X × Y) Witness Bool,
    test.queries ≤ n ∧ ∀ G τ, test.prob (standardOracle G) τ (· = true) = E.decrypts G G τ := by
  obtain ⟨q, r, total, bob, alice⟩ := E.costs
  let regroup : Key × Witness × Ciphertext ≃ Witness × Key × Ciphertext :=
    ⟨fun z => (z.2.1, z.1, z.2.2), fun z => (z.2.1, z.1, z.2.2), fun _ => rfl, fun _ => rfl⟩
  have compare := (isPOVM_proj fun K : Key × Key => decide (K.2 = K.1)).isChannel
  obtain ⟨test, queries, run⟩ :=
    ((bob.append.map (isChannel_submatrix regroup)).andThen (alice.onRight Key)).map compare
  refine ⟨test, queries.trans total, fun G τ => ?_⟩
  rw [QueryChannel.prob, run, decrypts, agreement_eq, expectation_proj]
  simp only [sum_ite_eq', mem_univ, ite_true, diagonal_apply_eq, decide_eq_true_eq]
  rfl

/-! ## Fixing the values that have been read -/

/-- Bob's weights on the free points, when the oracle is reprogrammed by `D`. -/
def freeWeight (D : Table X Y) (G : X → Y) (x : X) : ℝ := if D x = none then E.weight (reprogram D G) x else 0

theorem hybridBound_freeWeight (D : Table X Y) (G G' : X → Y) :
    hybridBound n (E.freeWeight D) G G' = hybridBound n E.weight (reprogram D G) (reprogram D G') := by
  refine congrArg (fun w : ℝ => 2 * √(n * w)) (sum_congr rfl fun x _ => ?_)
  cases value : D x <;> simp [freeWeight, reprogram, value]

/-- The same scheme, with every oracle reprogrammed by `D`. -/
def given (D : Table X Y) : Exchange X Y Witness Key Ciphertext n where
  bob G := E.bob (reprogram D G)
  alice G := E.alice (reprogram D G)
  costs := by
    obtain ⟨q, r, total, bob, alice⟩ := E.costs
    exact ⟨q, r, total, bob.reprogram D, alice.reprogram D⟩
  weight := E.freeWeight D
  areQueryWeights :=
    { nonneg G x := by unfold freeWeight; split_ifs; exacts [E.areQueryWeights.nonneg _ x, le_rfl]
      sum_le G := (E.areQueryWeights.sum_le (reprogram D G)).trans' <| sum_le_sum fun x _ => by
        unfold freeWeight; split_ifs; exacts [le_rfl, E.areQueryWeights.nonneg _ x]
      abs_sum_sub_le B G G' := by
        rw [hybridBound_freeWeight]
        simpa only [freeWeight, sum_filter] using
          E.areQueryWeights.abs_sum_sub_le (B.filter (D · = none)) (reprogram D G) (reprogram D G') }
  hybrid G G' := (E.hybrid _ _).trans_eq (E.hybridBound_freeWeight D G G').symm

end Exchange

end NoQuantumKEM
