import PlantedClique.TensorPca.Security.HighTerms

/-!
# Step 1 of Proposition 14.14. From Alice's sign to the contraction

The weight times the mean of Eve's test is nearly a polynomial in Alice's strength, and parity and the filter leave one
term of it. This term is linear in each of Alice's spikes. So its mean over her redrawn directions and her signal is the
correlation of the test with a contraction, in a null run.

The paper contracts the tensors `Yᵀ e`, and in Step 2 adds and subtracts fresh noise along `ψ`. Here that noise is in
the contraction from the start, so the tensors are exactly `⟨e, ξ⟩ ψ` plus standard Gaussian noise.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {k n t C : ℕ} {f : Outcomes k n → ℝ}

/-- The term of the polynomial that is linear in each of Alice's spikes. It meets the fresh noise, which comes from the
test, and the matrices `ξ ψᵀ`, which come from the weight. -/
def aliceTerm (ψ : Tensors k n) (f : Outcomes k n → ℝ) : Cores k n × Tensors k n → ℝ := fun (ω, φ) =>
  threshold (side k n) ^ k
    * linearTerm (fun G => f (outcomes ω ψ G)) (fun u => vecMulVec (ω u).ξ (ψ u)) (fun u => (ω u).c) φ

@[fun_prop] theorem measurable_aliceTerm (hf : Measurable f) (ψ : Tensors k n) : Measurable (aliceTerm ψ f) := by
  unfold aliceTerm linearTerm; fun_prop

/-- Parity and the filter leave only this term. -/
theorem filteredMean_alicePolynomial (test : RunTest C f) (ψ : Tensors k n) (p : Cores k n × Tensors k n) :
    filteredMean n (alicePolynomial ψ f · · p) = aliceGain k n * aliceTerm ψ f p := by
  obtain ⟨ω, φ⟩ := p
  have given := test.given_cores ω ψ
  -- Fix the fresh noise `G`. Each node adds `± √M cᵀ (G + ξ ψᵀ) φ` to the exponent of the whole likelihood ratio.
  have exponent (σ G) : evidence ψ σ (ω, φ) + aliceSpikes σ (ω, φ) ⬝ᵥ G
      = ∑ u, sgn (σ u) * (sqrtM k n * φ u ⬝ᵥ (ω u).c ᵥ* (slice G u + vecMulVec (ω u).ξ (ψ u))) := by
    rw [evidence_eq, spikes_dotProduct, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    simp only [vecMul_add, vecMul_vecMulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, readings]
    ring
  -- So what is left of this ratio is the product of these numbers.
  calc _ = (gaussian _).ex fun G => aliceGain k n
        * (∏ u, sqrtM k n * φ u ⬝ᵥ (ω u).c ᵥ* (slice G u + vecMulVec (ω u).ξ (ψ u))) * f (outcomes ω ψ G) := by
        simp only [alicePolynomial, lowTerms]
        rw [filteredMean_ex fun _ _ => integrable_lowTerms given.measurable given.bounded ..]
        simp only [exponent, energy_eq, spikes_self, filteredMean_mul_const, filteredMean_low_terms]
    _ = _ := by
        simp only [aliceTerm, linearTerm, ← Random.ex_const_mul]
        refine Random.ex_congr _ fun G => ?_
        simp only [spikeProduct, prod_mul_distrib, Fin.prod_const, sqrtM]
        ring

/-- The inner product `⟨e, ξ⟩` of the last line with what Bob has read. -/
abbrev Core.γ (ω : Core n t) : ℝ := ω.subspaces.line ⬝ᵥ ω.ξ

/-- The tensors `z = γ ψ + Gᵀ e` whose contraction Eve would have to find. Each is the combination `Yᵀ e` of the rows of
Alice's first message, plus noise along `ψ` that Eve does not see. -/
def biasedTensors (ω : Cores k n) (ψ : Tensors k n) (G : Fin k × Fin (n ^ (turnCount k + 1)) × Triple (side k n) → ℝ)
    (q : Fin k × Triple (side k n)) : ℝ :=
  (ω q.1).γ * ψ q.1 q.2 + along (fun u => (ω u).subspaces.line) G q

/-- The mean of `f ∏ (M ^ (1/4) α) h(z)` in a null run, given the cores, where `h` is the contraction. -/
def mainTerm (H : Network k) (ψ : Tensors k n) (f : Outcomes k n → ℝ) (ω : Cores k n) : ℝ :=
  (∏ u, threshold (side k n) * (ω u).α)
    * (gaussian _).ex fun G => f (outcomes ω ψ G) * H.contraction (biasedTensors ω ψ G)

@[fun_prop] theorem measurable_mainTerm (hf : Measurable f) (H : Network k) (ψ : Tensors k n) :
    Measurable (mainTerm H ψ f) := by
  unfold mainTerm biasedTensors along; fun_prop

/-- Averaging the linear term over Alice's redrawn directions and her signal gives the main term. -/
theorem ex_aliceTerm [NeZero n] (test : RunTest C f) (H : Network k) (ψ : Tensors k n) {ω : Cores k n}
    (regular : ∀ u, (ω u).Regular) : (redrawnRun H ω).ex (aliceTerm ψ f) = mainTerm H ψ f ω := by
  have hf := test.measurable
  have tensors (G) : (fun q => ((ω q.1).subspaces.line ᵥ* (slice G q.1 + vecMulVec (ω q.1).ξ (ψ q.1))) q.2)
      = biasedTensors ω ψ G := by
    funext q
    rw [vecMul_add, vecMul_vecMulVec]
    exact add_comm _ _
  calc _ = threshold (side k n) ^ k * (aliceUnknowns H ω).ex fun (c, φ) =>
          linearTerm (fun G => f (outcomes ω ψ G)) (fun u => vecMulVec (ω u).ξ (ψ u)) c φ := by
        rw [Random.ex_map _, ← Random.ex_const_mul]
        refine Random.ex_congr_ae ((ae_outcomes_redirect H regular ψ).mono fun (c, φ) same => ?_)
        simp only [aliceTerm, same]
        rfl
    _ = _ := by
        rw [ex_linearTerm (fun u => (regular u).orthonormal) (fun u => (regular u).alice) (test.given_cores ω ψ)]
        simp only [tensors, mainTerm, prod_mul_distrib, Fin.prod_const, mul_assoc, Core.α_eq]

/-- **Step 1.** Given Bob's signal, Eve's correlation with Alice's sign is nearly the gain of the filter times the mean
of the main term. -/
theorem from_alice_to_contraction (odd : HardAtOddOrders) (k C : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop,
    ∀ {H : Network k} {f b ψ}, RunTest C f → IsSignal H b ψ →
      |aliceCorrelation H ψ f - aliceGain k n * (cores k n).ex (mainTerm H ψ f)| ≤ 2 / (side k n : ℝ) ^ 5 := by
  filter_upwards [weighted_is_polynomial odd k C, eventually_neZero] with n polynomial _ H f b ψ test bob
  have hf := test.measurable
  obtain ⟨integrable, near⟩ :=
    aliceCorrelation_near hf test.bounded bob (polynomial test bob) (filteredMean_alicePolynomial test ψ)
  have average : (nullRun H n).ex (aliceTerm ψ f) = (cores k n).ex (mainTerm H ψ f) := by
    rw [nullRun_redraw] at integrable ⊢
    rw [Random.ex_bind _ integrable]
    exact Random.ex_congr_ae (ae_cores.mono fun ω regular => ex_aliceTerm test H ψ regular)
  rwa [average] at near

end PlantedClique.Pca
