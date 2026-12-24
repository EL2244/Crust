import Mathlib
import DualMinimumDeterminant
import ResponseTailBound
set_option linter.unusedSectionVars false
open Finset Polynomial

namespace RingViewTails
open NumberField InfinitePlace Finset MeasureTheory RingHeights Polynomial
variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
local notation "r" => Fintype.card (InfinitePlace K)
local notation "Pl" => InfinitePlace K

theorem theta (κ N0 β : ℝ) (κ0 : 0 < κ) (n1 : 1 ≤ N0) (β1 : β < 1) (hw : LatticeThetaSums.Wide K κ N0 β) :
    HeightThetaBounds.Theta K κ (1 / (1 - β) / LatticeThetaSums.vol K κ) N0 ∧ ThetaWide K κ (1 / (1 - β) / LatticeThetaSums.vol K κ) := by
  refine ⟨fun J h z hJ h1 => ?_, fun h z h1 => ?_⟩
  · obtain ⟨S, e, u, -⟩ := LatticeThetaSums.coset_mass_bound κ N0 β κ0 (by linarith) β1 hw J hJ h (fun w => one_pos.trans_le (h1 w)) z
    exact e.trans_le (ENNReal.ofReal_le_ofReal u)
  · obtain ⟨S, e, u, -⟩ := LatticeThetaSums.coset_mass_bound κ N0 β κ0 (by linarith) β1 hw ⊤ top_ne_bot h (fun w => (h1 w).1) z
    simp only [Submodule.mem_top, ite_true, one_mul, Ideal.absNorm_top, Nat.cast_one] at e u
    rw [min_eq_left ((prod_le_one₀ (fun w _ => (h1 w).1.le) fun w _ => (h1 w).2).trans n1)] at u
    exact e.trans_le (ENNReal.ofReal_le_ofReal u)

open Classical in
/-- Unconditional form of gaussian_tail_full: Theta, ThetaWide and the normaliser are proved; D is the exact coset Gaussian; Θ/Zl = 1/(1-2β). -/
theorem gaussian_tail_uncond {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    [Countable (𝓞 K)] [MeasurableSpace (𝓞 K)] [DiscreteMeasurableSpace (𝓞 K)]
    (q : ℕ) (q0 : (q : 𝓞 K) ≠ 0) (red : 𝓞 K →+* F) (ker : ∀ x, red x = 0 ↔ 2 ∣ x)
    (Z : F[X]) (k' : ℕ) (hk : k' < Z.natDegree) (T B τ g N0 b M κ Θ Zl θ β : ℝ) (T0 : 0 ≤ T) (τ0 : 0 < τ) (b0 : 0 < b) (M0 : 0 ≤ M)
    (Q1 : 8 * T * B < q) (Q2 : 4 * τ * (1 + g) * B < q) (N1 : 1 ≤ N0) (N2 : N0 < 4^r)
    (hτ : 2^r * √|(NumberField.discr K : ℝ)| * N0^2 < (Real.pi * τ^2)^r) (hM : b * M ≤ 2 * g * B)
    (κ0 : 0 < κ) (β1 : β < 1) (hw : LatticeThetaSums.Wide K κ N0 β) (hΘ : Θ = 1 / (1 - β) / LatticeThetaSums.vol K κ) (hZ : Zl = (1 - β / (1 - β)) / LatticeThetaSums.vol K κ)
    (NZ : N0 ≤ Zl) (θ0 : 0 ≤ θ) (θ1 : θ < 1)
    (ν : F → ENNReal) (hν : ∑ x, ν x = 1) (ρ : ENNReal) (hρ : ∀ x, ν x ≤ ρ)
    (l c'' : F → Fin (k'+1) → 𝓞 K) (hl : ∀ x i, Z.eval x ≠ 0 → red (l x i) = x ^ i.val / Z.eval x)
    (D : F → Fin (k'+1) → Measure (𝓞 K)) [∀ x i, IsProbabilityMeasure (D x i)]
    (hD : ∀ x i d, D x i {d} = LatticeThetaSums.gw κ (fun w => w.embedding (l x i : K) / 2) d / ∑' c, LatticeThetaSums.gw κ (fun w => w.embedding (l x i : K) / 2) c)
    (φ0 φ0'' : 𝓞 K) (φ : Fin (k'+1) → 𝓞 K) (P : F × (Fin (k'+1) → 𝓞 K) → Prop) (v v'' : F × (Fin (k'+1) → 𝓞 K) → 𝓞 K)
    (hP : ∀ ω, P ω → Z.eval ω.1 ≠ 0 ∧ rms (v ω) ≤ B ∧ rms (v'' ω) ≤ B ∧
      (q : 𝓞 K) ∣ v ω - (φ0 + ∑ i, (l ω.1 i + 2 * ω.2 i) * φ i) ∧ (q : 𝓞 K) ∣ v'' ω - (φ0'' + ∑ i, c'' ω.1 i * φ i))
    (filt : ∀ ω, P ω → (∀ i (w : Pl), w ((l ω.1 i + 2 * ω.2 i : 𝓞 K) : K) ≤ 2 * T) ∧ ∑ i, rms (c'' ω.1 i)^2 ≤ M^2)
    (μ : Measure (F × (Fin (k'+1) → 𝓞 K))) (hμ : μ = ∑ x, ν x • (Measure.pi (D x)).map (Prod.mk x)) (ε0 εg : ENNReal)
    (h0 : ε0 = ENNReal.ofReal (Real.exp (κ * (r * B^2) / b^2) * (Θ / Zl)^(k'+1) / N0))
    (hg : εg = ENNReal.ofReal (Real.exp (-(θ * g^2 * (κ * (r * B^2) / b^2))) * (Θ / Zl)^(k'+1) / (1 - θ)^r)) :
    μ {ω | P ω} ≤ max ε0 (Z.natDegree * ρ) + εg ∨ ∃ (u : Fin (k'+1) → F) (y y'' : F),
      μ {ω | P ω ∧ ¬ (red (v ω) = y + ∑ i, u i * (ω.1 ^ i.val / Z.eval ω.1) ∧
        red (v'' ω) = y'' + ∑ i, u i * red (c'' ω.1 i))} ≤ εg := by
  obtain ⟨t1, t2⟩ := theta κ N0 β κ0 N1 β1 hw
  have β0 : 0 ≤ β := by
    obtain ⟨_, _, _, _, _, _, h⟩ := hw
    exact le_trans (by positivity) h
  have ZΘ : Zl ≤ Θ := by
    rw [hΘ, hZ]; refine div_le_div_of_nonneg_right ?_ (LatticeThetaSums.vol_pos κ κ0).le
    have p : 0 < 1 - β := by linarith
    have : 1 ≤ 1 / (1 - β) := by rw [le_div_iff₀ p]; linarith
    linarith [div_nonneg β0 p.le]
  refine gaussian_tail_full q q0 red ker Z k' hk T B τ g N0 b M κ Θ Zl θ T0 τ0 b0 M0 Q1 Q2 N1 N2 hτ hM κ0.le NZ ZΘ θ0 θ1 (hΘ ▸ t1) (hΘ ▸ t2)
    ν hν ρ hρ l c'' hl D (fun x i d => ?_) φ0 φ0'' φ P v v'' hP filt μ hμ ε0 εg h0 hg
  rw [hD, ENNReal.ofReal_div_of_pos (by linarith), hZ]
  exact ENNReal.div_le_div_left (LatticeThetaSums.normaliser κ N0 β κ0 N1 β1 hw _) _
end RingViewTails
#print axioms RingViewTails.theta
#print axioms RingViewTails.gaussian_tail_uncond
