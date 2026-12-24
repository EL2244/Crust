import EitherKEM.Statements
import EitherKEM.LWE.Sampler
import OneInstance.Scheme.Decryption
import Shared.LinearAlgebra.Numerical
/-!
# The LWE component almost never fails (Lemma 7.3)

The terms with the matrix cancel, and a bit is decoded correctly unless the noise reaches a quarter of the modulus.
The tail of the noise is bounded in `lwe-kem-from-one-instance`, by the two steps of the lemma's proof.
-/
noncomputable section
namespace EitherKEM
open Sum Matrix ShannonKEM.KEM
open ShannonKEM (Bits)
open OneInstance (ℓB SmallNoise turned)

namespace LWE
variable {L : Level}

/-- Equation (7.2): only the noise remains. -/
theorem decode_body (A : L.SquareMatrix) (e f) (μ : L.Message) {j i} (small : SmallNoise (turned (e i) ⬝ᵥ f j)) :
    L.decode e (L.body A (L.syndromes A e) f μ) (j, i) = μ (j, i) := by
  have right := small.decodes (μ (j, i) = 1)
  simp only [decide_eq_true_eq, decide_eq_decide] at right
  rw [← OneInstance.only_noise_remains A] at right
  exact (if_congr right rfl rfl).trans (Complexity.F2.eq_ite _).symm

open OneInstance Parameters in
/-- The last display in the proof of the lemma, for `exp ξ` = 1.154, 1.283 and 1.220. -/
theorem tail_le (L : Level) [L.Listed] : ∃ x : ℝ, 1 ≤ x ∧ L.lwe.m * (L.lwe.ρ * L.lwe.noiseBound x) ≤ L.δ₂ := by
  have evaluate (P : Parameters) (x : ℝ) {ρ δ : ℝ} (ties : P.ρ ≤ ρ) (large : 1 ≤ x)
      (value : P.m * (ρ * P.noiseBound x) ≤ δ) : ∃ x : ℝ, 1 ≤ x ∧ P.m * (P.ρ * P.noiseBound x) ≤ δ :=
    have : 0 ≤ P.noiseBound x := by unfold noiseBound signedPower; positivity
    ⟨x, large, value.trans' (by gcongr)⟩
  rcases L.cases with rfl | rfl | rfl <;>
    [refine evaluate set₁ 1.154 ρ₁_le (by norm_num) ?_; refine evaluate set₂ 1.283 ρ₂_le (by norm_num) ?_;
      refine evaluate set₃ 1.22 ρ₃_le (by norm_num) ?_]
  all_goals
    dsimp +instances only [noiseBound, set₁, set₂, set₃, level1, level3, level5]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_succ, Fin.sum_univ_zero]
    numerical

/-- The lemma, for vectors that are drawn by Sample. -/
theorem decode_rarely_fails [L.Listed] (A : L.SquareMatrix) {e : Fin L.ℓA → L.SecretVector}
    (secret : ∀ i, e i ∈ L.lwe.Ω) (μ : L.Message) :
    (L.lwe.sample.iid (Fin ℓB)).pr (fun f => L.decode e (L.body A (L.syndromes A e) f μ) ≠ μ) ≤ L.δ₂ := by
  obtain ⟨x, large, tail⟩ := tail_le L
  have oneBit (bit : Fin L.ℓA × Fin ℓB) : (L.lwe.sample.iid (Fin ℓB)).pr
      (fun f => ¬ SmallNoise (turned (e bit.1) ⬝ᵥ f bit.2)) ≤ L.lwe.ρ * L.lwe.noiseBound x :=
    (Law.pr_pi_apply (fun _ : Fin ℓB => L.lwe.sample) bit.2 fun f => ¬ SmallNoise (turned (e bit.1) ⬝ᵥ f)).trans_le <|
      (OneInstance.Parameters.sample_pr_le L.lwe_listed _).trans <| mul_le_mul_of_nonneg_left
        (OneInstance.Parameters.pr_noise_large_le L.lwe_listed (secret bit.1) large) L.lwe.ρ_nonneg
  have union := Law.pr_exists_le_card_mul_const _ oneBit
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at union
  refine (Law.pr_mono _ fun f => not_imp_comm.1 fun none => ?_).trans (union.trans tail)
  exact funext fun (j, i) => decode_body A e f μ (not_not.1 fun large => none ⟨(i, j), large⟩)

/-- The public key for a given matrix. -/
def keyFor (A : L.SquareMatrix) (sk : L.ExpandedKey) : Bits L.KeyPosition₂ := sk.seed ⧺ pack (L.syndromes A sk.vectors)

/-- Few strings of the sender's randomness give a ciphertext that is not decrypted. -/
theorem decrypt_rarely_fails [L.Listed] (A : L.SquareMatrix) {sk : L.ExpandedKey} (secret : ∀ i, sk.vectors i ∈ L.lwe.Ω)
    (x : L.Point) :
    (unif (Bits L.CoinPosition)).pr (fun r => L.decrypt sk (L.coreOf A (keyFor A sk) x r) ≠ x) ≤ L.δ₂ := by
  refine le_trans ?_ (decode_rarely_fails A secret (x ∘ inr))
  rw [← law_vectorsOf, ← law_comp (law_restrict (e := (inr ∘ inr : _ → L.CoinPosition))
    (inr_injective.comp inr_injective)), pr_law]
  refine Law.pr_mono _ fun r => mt fun right => Eq.trans (congrArg (x ∘ inl ⧺ ·) ?_) (elim_comp_inl_inr x)
  show L.decode sk.vectors (unpack (pack (L.body A (unpack (pack _)) _ _))) = _
  rwa [unpack_pack, unpack_pack]

theorem vectorsOf_secret [L.Listed] {ℓ : ℕ} (r : Bits (L.SamplePosition ℓ)) (i) : L.vectorsOf r i ∈ L.lwe.Ω :=
  (OneInstance.sampler.1 _ L.lwe_listed _ (law_sample L ▸ mem_support_law.2 ⟨_, rfl⟩)).1

end LWE

/-- **Lemma 7.3.** -/
theorem no_key_is_unlucky : NoKeyIsUnlucky := fun L listed A _ secret μ =>
  have : L.Listed := ⟨listed⟩
  le_of_eq_of_le (by rw [← LWE.law_samples]; rfl) (LWE.decode_rarely_fails A secret μ)

end EitherKEM
