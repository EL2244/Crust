import NoQuantumKEM.Statements
import NoQuantumKEM.Background.Outputs
import NoQuantumKEM.Background.Uncompute

/-!
# Passing the ciphertext on

This is Remark 10.1 of the paper. Eve runs her attack, copies its output and runs the attack backwards. If she nearly
always finds the key, then the ciphertext is hardly disturbed.

For a failure probability `η` we bound the loss by `γ + η / γ`, for every `γ > 0`. This is linear in `η`, so it can be
averaged over the oracle and the keys. The best `γ`, which gives `2 √η`, is chosen at the end.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder Kronecker MatrixOrder

variable {X Y Key Ciphertext : Register} {γ : ℝ}

/-- The gentle measurement lemma. If the outcome `E` is nearly certain for `σ`, then any outcome `D` is nearly as likely
for `E σ E` as it was for `σ`. -/
theorem gentle_effect {D E σ : Op Ciphertext} (hD : IsEffect D) (hE : IsEffect E) (hσ : σ.PosSemidef) (hγ : 0 < γ) :
    expectation D σ ≤ expectation D (E * σ * E) + (γ * σ.trace.re + γ⁻¹ * (σ.trace.re - expectation E σ)) := by
  have square {N : Op Ciphertext} (hN : IsEffect N) : expectation (Nᴴ * N) σ ≤ expectation N σ := by
    rw [hN.posSemidef.isHermitian.eq]
    exact expectation_mono_left (le_iff.1 (hN.posSemidef.mul_self_le (le_iff.2 hN.le_one))) hσ
  have split : Eᴴ * D * E = D - (Dᴴ * (1 - E) + (1 - E)ᴴ * D) + (1 - E)ᴴ * D * (1 - E) := by
    rw [hD.posSemidef.isHermitian.eq, conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  have cross := expectation_mono_left (le_iff.1 (conjTranspose_mul_add_le D (1 - E) hγ)) hσ
  rw [expectation_add_left (γ • _), expectation_smul_left, expectation_smul_left] at cross
  have failure := mul_le_mul_of_nonneg_left (square hE.one_sub) (inv_nonneg.2 hγ.le)
  rw [expectation_sub_left, expectation_one_left] at failure
  rw [show E * σ * E = E * σ * Eᴴ by rw [hE.posSemidef.isHermitian.eq], expectation_conj, split, expectation_add_left,
    expectation_sub_left]
  linarith [expectation_nonneg (hD.posSemidef.conjTranspose_mul_mul_same (1 - E)) hσ,
    mul_le_mul_of_nonneg_left ((square hD).trans (hD.expectation_le_trace hσ)) hγ.le]

/-- On a ciphertext `σ` from which `eve` is nearly certain to output `K`, so does `tap`, and any outcome `D` is nearly
as likely for the ciphertext that it passes on. -/
def PassesOn (tap : QueryChannel (X × Y) Ciphertext (Key × Ciphertext)) (eve : QueryChannel (X × Y) Ciphertext Key)
    (O : Op (X × Y)) : Prop :=
  ∀ (K : Key) (D σ : Op Ciphertext) (γ : ℝ), IsEffect D → σ.PosSemidef → 0 < γ →
    expectation D σ ≤
      expectation D (branch (tap.run O σ) K) + (γ * σ.trace.re + γ⁻¹ * (σ.trace.re - eve.prob O σ (· = K)))

theorem exists_tap [AddCommGroup Y] (eve : QueryChannel (X × Y) Ciphertext Key) :
    ∃ tap, (∀ H, PassesOn tap eve (standardOracle H)) ∧ tap.queries ≤ 2 * eve.queries := by
  classical
  obtain ⟨-, -, _⟩ := eve.nonempty
  obtain ⟨M, ⟨tap, queries, run⟩, leaves⟩ := run_copy_uncompute (eve.queryImplements standardOracle) Prod.fst
  refine ⟨tap, fun H K D σ γ hD hσ hγ => ?_, queries⟩
  have effect := (isEffect_proj fun z : Key × eve.Discarded => z.1 = K).conj
    (eve.isIsometry_isometry (isUnitary_standardOracle H))
  rw [run, QueryChannel.prob, QueryChannel.run, expectation_proj_traceRight, expectation_conj]
  exact (gentle_effect hD effect hσ hγ).trans
    (add_le_add (expectation_mono_right hD.posSemidef (leaves H K σ hσ)) le_rfl)

/-- What the holder of the secret key loses, for one oracle and one public key. -/
theorem PassesOn.loss_le {M : KEM X Y} {tap : QueryChannel (X × Y) M.Ciphertext (M.Key × M.Ciphertext)}
    {eve : QueryChannel (X × Y) M.Ciphertext M.Key} {O : Op (X × Y)} (h : PassesOn tap eve O) (hO : IsUnitary O)
    (hγ : 0 < γ) (pk : M.PublicKey) :
    ∑ K, (M.dec pk).prob O (stateWith M.gen O pk ⊗ₖ stateWith (M.enc pk) O K) (· = K) ≤
      ∑ K, (M.dec pk).prob O (stateWith M.gen O pk ⊗ₖ branch (tap.run O (stateWith (M.enc pk) O K)) K) (· = K) +
        probOf M.gen O pk * (γ + γ⁻¹ * (1 - recovery (M.enc pk) eve O)) := by
  obtain ⟨τ, hτ, secret⟩ := exists_stateWith_eq M.gen hO pk
  have dec := (M.dec pk).isChannel_run hO
  have withKey : IsChannel fun σ : Op M.Ciphertext => τ ⊗ₖ σ :=
    ((isChannel_submatrix (Equiv.prodComm M.SecretKey M.Ciphertext)).comp hτ.isChannel_kronecker).congr fun _ =>
      Matrix.ext fun _ _ => mul_comm _ _
  -- Decryption with the secret key `τ` is a measurement `D` of the ciphertext.
  choose D effect decrypts using fun K : M.Key => (dec.comp withKey).exists_effect (isEffect_proj (· = K))
  have prob (K : M.Key) (σ : Op M.Ciphertext) :
      (M.dec pk).prob O (stateWith M.gen O pk ⊗ₖ σ) (· = K) = probOf M.gen O pk * expectation (D K) σ := by
    rw [QueryChannel.prob, secret, smul_kronecker, dec.hasKraus.map_real_smul, expectation_smul_right, decrypts]
  simp only [prob, ← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (probOf_nonneg _ hO _)
  refine (sum_le_sum fun K _ => h K _ _ γ (effect K) (posSemidef_stateWith (M.enc pk) hO K) hγ).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, trace_stateWith, sum_probOf _ hO, recovery, mul_one]

theorem le_two_mul_sqrt_of_forall {loss η : ℝ} (h : ∀ γ, 0 < γ → loss ≤ γ + γ⁻¹ * η) : loss ≤ 2 * √η := by
  obtain none | positive := le_or_gt loss 0
  · exact none.trans (mul_nonneg zero_le_two (Real.sqrt_nonneg η))
  · have half : loss / 2 ≤ (loss / 2)⁻¹ * η := by linarith [h _ (half_pos positive)]
    rw [le_inv_mul_iff₀ (half_pos positive), ← sq] at half
    linarith [Real.le_sqrt_of_sq_le half]

/-- **Remark 10.1.** -/
theorem gentle_eavesdropper : GentleEavesdropper := by
  intro X Y _ M eve
  choose tap passes queries using fun pk => exists_tap (eve pk)
  refine ⟨tap, sub_le_comm.1 (le_two_mul_sqrt_of_forall fun γ hγ => ?_), queries⟩
  have average (H : X → Y) (f : M.PublicKey → ℝ) :
      ∑ pk, probOf M.gen (standardOracle H) pk * (γ + γ⁻¹ * (1 - f pk)) =
        γ + γ⁻¹ * (1 - ∑ pk, probOf M.gen (standardOracle H) pk * f pk) := by
    simp only [← ex_lawOf M.gen (isUnitary_standardOracle H), Law.ex_add, Law.ex_const_mul, Law.ex_sub, Law.ex_const]
  have loss := (unif (X → Y)).ex_mono fun H =>
    sum_le_sum fun pk (_ : pk ∈ univ) => (passes pk H).loss_le (isUnitary_standardOracle H) hγ pk
  simp only [sum_add_distrib, average, Law.ex_add, Law.ex_const_mul, Law.ex_sub, Law.ex_const] at loss
  exact sub_le_iff_le_add'.2 loss

end NoQuantumKEM
