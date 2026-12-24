import EarlyWarning.Correctness.Messages
import EarlyWarning.Failure.Evaluation
import EarlyWarning.Failure.Independent
import Shared.LinearAlgebra.Numerical

/-!
# The failure probability (Section 8.2)

The noise in the entry `(i, j)` is the inner product `⟨eᵢ, fⱼ⟩` of two error vectors, and it makes the entry correct,
erased or incorrect. If these types were independent, decoding would fail with probability at most 0.1121. They are not,
since each error vector serves a whole row or column. But their divergence from independent types is at most 0.0042
bits, which is too little to raise that probability to 0.137.

The four steps and their numbers are those of the paper. Step 3 uses Hölder's inequality where the paper compares
arithmetic and geometric means, and Step 4 uses the inequality of Donsker and Varadhan where the paper passes to the
indicator of failure.
-/

noncomputable section
namespace EarlyWarning
namespace Failure
open Finset

/-- The distribution of the array of types, column by column, when the secret is `P`. -/
def typeArray (P : Secret) : Law (Fin J → Fin J → EntryType) :=
  ((χ t).iid (Fin J)).bind fun e => ((χ t).iid (Fin J)).map fun f j i => typeOf (encode P i j) (e i ⬝ᵥ f j)

/-- Whether the recipient recovers `P` depends only on the array of types. Here the sender's `(w, w')` is replaced by
`(-w', w)`, which has the same distribution. -/
theorem pr_fits_eq (P : Secret) :
    (((χ t).iid (Fin J)).ex fun e => ((χ t).iid (Fin J)).pr fun f => Fits P (noisyEntries e P f)) =
      (typeArray P).pr Decodable := by
  let turn (f : ErrorVector) : ErrorVector := fun i => Sum.elim (fun _ => -1) (fun _ => 1) i * f i.swap
  have same : (χ t).map turn = χ t := χ_map_monomial (.sumComm _ _) (by rintro (i | i) <;> simp) t
  have all_same : (((χ t).iid (Fin J)).map fun f j => turn (f j)) = (χ t).iid (Fin J) := by rw [← Law.pi_map, same]
  have noise (e f : ErrorVector) : e ⬝ᵥ turn f = (f ∘ .inl) ⬝ᵥ (e ∘ .inr) - (e ∘ .inl) ⬝ᵥ (f ∘ .inr) := by
    rw [dotProduct_comm (f ∘ .inl), sub_eq_neg_add]
    simp [turn, dotProduct, Fintype.sum_sum_type]
  rw [typeArray, Law.pr_bind]
  refine Law.ex_congr _ fun e => ?_
  conv_rhs => rw [← all_same]
  simp only [Law.pr_map, noise]
  exact Law.pr_congr _ fun f => fits_iff_decodable P _

/-- **Step 1.** The divergence of the array from independent samples of `ν`, in nats, is bounded by the second moments
of its columns. Each of these is the mean of a product, with one factor `γ` for each row. -/
theorem divergence_le_of_second_moment (P : Secret) {ε : ℝ}
    (moment : ∀ j, ((χ t).ex fun f => (χ t).ex fun f' => ∏ i, γ (encode P i j) f f') ≤ 1 + ε) :
    KLAtMost (typeArray P) ((ν.iid (Fin J)).iid (Fin J)) (J * ε) :=
  (klAtMost_array mem_support_ν (χ t) (χ t) (fun i j e f => typeOf (encode P i j) (e ⬝ᵥ f)) moment).mono
    (by rw [Fintype.card_fin])

/-- **Steps 2 and 3.** When `f'` is replaced by a uniform multiple of itself, the mean of the product of a column's
factors has a bound that depends only on the two weights and the overlap. -/
theorem ex_prod_γ_le {c : Fin J → 𝔽} (hc : ∀ i, (c i).val < M) (f f' : ErrorVector) :
    ((unif 𝔽ˣ).ex fun a => ∏ i, γ (c i) f ((a : 𝔽) • f')) ≤ productBound #(supp f) #(supp f') #(supp f ∩ supp f') := by
  have : NeZero J := ⟨by norm_num [J_eq]⟩
  refine (ex_prod_le (unif 𝔽ˣ) (D := fun i a => δ (c i) f ((a : 𝔽) • f')) (fun i a => γ_nonneg ..) (fun i a => ?_)
    (fun i => ex_δ_smul (hc i) f f') fun i a => ?_).trans_eq (by rw [Fintype.card_fin, productBound])
  · simpa only [supp_smul a.ne_zero] using γ_le (c i) f ((a : 𝔽) • f')
  · simpa only [supp_smul a.ne_zero] using abs_δ_le (hc i) f ((a : 𝔽) • f')

/-- The mean of that bound over the weights and the overlap is barely more than one. -/
theorem second_moment_le {c : Fin J → 𝔽} (hc : ∀ i, (c i).val < M) :
    ((χ t).ex fun f => (χ t).ex fun f' => ∏ i, γ (c i) f f') ≤ 1.00019 := by
  refine le_trans ?_ pairMean_productBound_le
  rw [pairMean]
  refine Law.ex_mono _ fun f => ?_
  calc ((χ t).ex fun f' => ∏ i, γ (c i) f f')
    _ = (unif 𝔽ˣ).ex fun a => (χ t).ex fun f' => ∏ i, γ (c i) f ((a : 𝔽) • f') := by
      rw [Law.ex_congr _ fun a : 𝔽ˣ => ex_χ_smul a.ne_zero t fun f' => ∏ i, γ (c i) f f', Law.ex_const]
    _ = (χ t).ex fun f' => (unif 𝔽ˣ).ex fun a => ∏ i, γ (c i) f ((a : 𝔽) • f') := Law.ex_comm ..
    _ ≤ _ := Law.ex_mono _ (ex_prod_γ_le hc f)

/-- So the divergence `Δ` is at most 0.0042 bits. -/
theorem divergence_le (P : Secret) : KLAtMost (typeArray P) ((ν.iid (Fin J)).iid (Fin J)) (0.0042 * Real.log 2) := by
  refine (divergence_le_of_second_moment P (ε := 0.00019) fun j =>
    (second_moment_le fun i => encode_val_lt P i j).trans (by norm_num)).mono ?_
  rw [J_eq]
  numerical

/-- **Step 4.** A divergence of 0.0042 bits cannot raise a probability from 0.1121 to 0.137. -/
theorem pr_not_decodable_le (P : Secret) : ((typeArray P).pr fun types => ¬Decodable types) ≤ 0.137 := by
  refine le_of_mul_le_mul_right ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 1.25))
  calc ((typeArray P).pr fun types => ¬Decodable types) * Real.log 1.25
    _ ≤ 0.0042 * Real.log 2 + Real.log (1 + (1.25 - 1) * ((ν.iid (Fin J)).iid (Fin J)).pr fun types => ¬Decodable types) :=
      pr_mul_log_le (divergence_le P) _ (by norm_num)
    _ ≤ 0.0042 * Real.log 2 + Real.log (1 + (1.25 - 1) * 0.1121) := by grw [pr_not_decodable_independent]
    _ ≤ 0.137 * Real.log 1.25 := by numerical

end Failure

/-- The first statement of **Proposition 8.1**, for a fixed secret: it fits the noisy entries with probability at least
0.863. -/
theorem pr_fits (P : Secret) :
    0.863 ≤ ((χ t).iid (Fin J)).ex fun e => ((χ t).iid (Fin J)).pr fun f => Fits P (noisyEntries e P f) := by
  have := Failure.pr_not_decodable_le P
  rw [Law.pr_not] at this
  rw [Failure.pr_fits_eq]
  linarith

end EarlyWarning
