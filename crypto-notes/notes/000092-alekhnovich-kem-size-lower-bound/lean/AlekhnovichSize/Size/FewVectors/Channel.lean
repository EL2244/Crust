import AlekhnovichSize.Count
import AlekhnovichSize.Size.Noise
import AlekhnovichSize.Size.FewVectors.IndependentBits

/-!
# The channel of the count is the true channel (Lemma A.10)

Let the recipient have `o(t)` vectors, and let two error vectors meet in `θ` positions on average. For almost every choice of the
recipient's vectors, each column of noise has the probability that the binary symmetric channel gives it, up to a factor
`e^(±o(ℓA))`. The three steps are those of the paper, and each has a file for its estimates:

1. the recipient's vectors are nearly disjoint (`NearlyDisjoint`);
2. so a vector of independent bits meets them nearly independently (`IndependentBits`);
3. and on the few positions that they cover, the sender's vector is like one of independent bits (`FixedWeight`).
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Complexity Cryptography Filter Finset Real Topology Count

/-- Given the recipient's vectors `e`, a column of the noise is distributed as independent bits of mean `p`, up to a factor
`e^(±ε)` for each bit. -/
def LikeChannel (P : Exchange) (p ε : ℝ) (e : Fin P.ℓA → Str P.n) : Prop :=
  ∀ ξ, Near (P.ℓA * ε) ((P.column e).mass ξ) ((bernoulliBits (Fin P.ℓA) p).mass ξ)

/-- On such a channel no column is very unlikely. -/
theorem Near.pow_le {ℓ : ℕ} {p ε x : ℝ} {ξ : Str ℓ} (h : Near (ℓ * ε) x ((bernoulliBits (Fin ℓ) p).mass ξ)) (p0 : 0 ≤ p)
    (p1 : p ≤ 1 / 2) : (exp (-ε) * p) ^ ℓ ≤ x := by
  refine le_trans ?_ (h.ge (Law.mass_nonneg ..))
  rw [mul_pow, ← exp_nat_mul, mul_neg, mass_bernoulli p0 (by linarith)]
  refine mul_le_mul_of_nonneg_left (le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => p) (fun _ _ => p0) fun i _ => ?_))
    (exp_pos _).le
  split_ifs <;> linarith

/-- The hypotheses of Lemma A.10, along a filter of exchanges. -/
structure Regime (l : Filter Exchange) (θ : ℝ) : Prop where
  pos : 0 < θ
  admissible : ∀ᶠ P in l, P.Admissible
  overlap : Tendsto Exchange.overlap l (𝓝 θ)
  fewA : Tendsto (fun P : Exchange => (P.ℓA / P.tA : ℝ)) l (𝓝 0)
  fewB : Tendsto (fun P : Exchange => (P.ℓA / P.tB : ℝ)) l (𝓝 0)

namespace Regime
variable {l : Filter Exchange} {θ γ δ ε D q : ℝ} (h : Regime l θ)
include h

/-- The recipient's vectors cover a vanishing fraction of the positions. -/
theorem tendsto_covered : Tendsto (fun P : Exchange => (P.ℓA * (P.tA / P.n) : ℝ)) l (𝓝 0) := by
  refine (mul_zero θ ▸ h.overlap.mul h.fewB).congr' (h.admissible.mono fun P ⟨⟨_, _, _, _⟩, _, _⟩ => ?_)
  simp only [Exchange.overlap]
  field_simp

/-- The sender's error rate tends to zero. -/
theorem tendsto_rate : Tendsto (fun P : Exchange => (P.tB / P.n : ℝ)) l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => by positivity) (h.admissible.mono fun P ⟨⟨ℓ0, _, _, _⟩, _, _⟩ => ?_)
    (mul_zero θ ▸ h.overlap.mul h.fewA)
  refine (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 ℓ0)).trans_eq ?_
  simp only [Exchange.overlap]
  field_simp

/-- **Step 1: the matrix.** -/
theorem nearlyDisjoint (D0 : 0 ≤ D) (γ0 : 0 < γ) (δ0 : 0 < δ) :
    ∀ᶠ P in l, (P.recipientErrors.pr fun e => ¬NearlyDisjoint P.tA D γ e) < δ := by
  filter_upwards [h.admissible, (h.tendsto_covered.const_mul 6).eventually_lt_const (show 6 * 0 < γ by simpa),
    (h.tendsto_covered.mul_const D).eventually_lt_const (show 0 * D < 1 by simp),
    ((h.fewA.div_const γ).add (h.tendsto_covered.mul_const (D ^ 2 / γ))).eventually_lt_const (u := δ) (by simpa)]
    with P ⟨⟨ℓ0, _, t0, _⟩, _, _⟩ few few' small
  exact (pr_not_nearlyDisjoint_le ℓ0 t0 (by omega) D0 γ0 few.le few'.le).trans_lt small

/-- **Step 2: independent bits.** -/
theorem independentBits (ε0 : 0 < ε) (ε1 : ε ≤ 1) : ∃ γ > 0, ∀ᶠ P in l, ∀ e : Fin P.ℓA → Str P.n,
    NearlyDisjoint P.tA (flipRate θ)⁻¹ γ e →
      ∀ ξ, Near (P.ℓA * ε) ((noiseFrom (P.tB / P.n) e univ).mass ξ) ((bernoulliBits (Fin P.ℓA) (flipRate θ)).mass ξ) := by
  have θ0 := h.pos
  have p0 := flipRate_pos θ0
  have p1 := (flipRate_lt_half θ).le
  obtain ⟨γ, γ0, hγ⟩ := exists_pos_mul_lt (show 0 < ε / 4 * flipRate θ by positivity) θ
  have error := ((h.overlap.mul h.tendsto_rate).add (h.overlap.sub_const θ).abs).add (h.overlap.mul_const γ)
  refine ⟨γ, γ0, ?_⟩
  filter_upwards [h.tendsto_rate.eventually_lt_const one_half_pos, error.eventually_lt_const (u := ε / 4 * flipRate θ) (by simpa)]
    with P η1 error e he ξ
  have η0 : (0 : ℝ) ≤ P.tB / P.n := by positivity
  rw [Exchange.overlap, mul_div_assoc] at error
  generalize (P.tB / P.n : ℝ) = η at *
  refine (near_noiseFrom (γ := ε / 4) p0 p1 η0 η1.le (by linarith) (by linarith) (fun i => ?_) ξ).mono ?_
  · -- Each row has nearly all of its ones to itself.
    have own : (hits (contested e)ᶜ (e i) : ℝ) = P.tA - hits (contested e) (e i) :=
      eq_sub_of_add_eq' (by exact_mod_cast (hits_add_hits_compl ..).trans (he.weight i))
    have lost : 0 ≤ hits (contested e) (e i) * η := mul_nonneg (Nat.cast_nonneg _) η0
    refine (abs_oddChance_sub_le η0 (by linarith) θ0.le _).trans ?_
    rw [own, sub_mul, sub_right_comm]
    linarith [abs_sub (P.tA * η - θ) (hits (contested e) (e i) * η), abs_of_nonneg lost, mul_nonneg lost η0,
      mul_le_mul_of_nonneg_right (he.rows i) η0]
  · -- The contested positions matter little.
    have : P.tA * η * γ ≤ ε / 4 := by
      linarith [abs_nonneg (P.tA * η - θ), show 0 ≤ P.tA * η * η by positivity, mul_le_mul_of_nonneg_left p1 ε0.le]
    linarith [mul_le_mul_of_nonneg_left he.columns η0, mul_le_mul_of_nonneg_left this P.ℓA.cast_nonneg]

/-- **Step 3: fixed weight.** -/
theorem fixedWeight (q0 : 0 < q) (ε0 : 0 < ε) (ε1 : ε ≤ 1) : ∀ᶠ P in l, ∀ e : Fin P.ℓA → Str P.n, (∀ i, hammingNorm (e i) = P.tA) →
    ∀ ξ, q ^ P.ℓA ≤ (noiseFrom (P.tB / P.n) e univ).mass ξ →
      Near (P.ℓA * ε) ((P.column e).mass ξ) ((noiseFrom (P.tB / P.n) e univ).mass ξ) := by
  -- The sender's vector almost never has more than `K ℓA` ones in the covered positions.
  obtain ⟨K, mean, rare⟩ := ((eventually_gt_atTop (6 * θ)).and (eventually_ge_atTop (-logb 2 (ε / 4 * q)))).exists
  rw [neg_le, le_logb_iff_rpow_le one_lt_two (by positivity)] at rare
  filter_upwards [h.admissible, (h.overlap.const_mul 6).eventually_lt_const mean,
    (h.fewB.mul_const K).eventually_lt_const (u := 1 / 2) (by simp),
    ((h.fewB.mul_const K).mul_const K).eventually_lt_const (u := ε / 6) (by simpa)]
    with P ⟨⟨ℓ0, _, _, t0⟩, _, _⟩ mean light loss e weight ξ likely
  have ℓ1 : (1 : ℝ) ≤ P.ℓA := Nat.one_le_cast.2 ℓ0
  refine (near_pr_fixedWeight (U := covered e) (G := fun f => (fun i => e i ⬝ᵥ f) = ξ) (J := K * P.ℓA) (γ := P.ℓA / P.tB * K)
    (ε := ε / 4) t0 (by omega) ?depends ?mean (le_of_eq (by field_simp)) light.le (by linarith) (by linarith) ?likely).mono ?loss
  case depends =>
    refine fun x f agree => congrArg (· = ξ) (funext fun i => sum_congr rfl fun ν _ => ?_)
    rcases F2.eq_zero_or_one (e i ν) with zero | one
    · simp [zero]
    · rw [agree ν (mem_covered.2 ⟨i, one⟩)]
  case mean =>
    rw [Exchange.overlap, mul_div_assoc] at mean
    linarith [mul_le_mul_of_nonneg_right (card_covered_le weight) (show (0 : ℝ) ≤ P.tB / P.n by positivity),
      mul_le_mul_of_nonneg_right mean.le P.ℓA.cast_nonneg]
  case likely =>
    rw [← neg_mul, rpow_mul zero_le_two, rpow_natCast]
    refine (pow_le_pow_left₀ (by positivity) rare _).trans ?_
    rw [mul_pow]
    exact mul_le_mul (pow_le_of_le_one (by linarith) (by linarith) ℓ0.ne') likely (by positivity) (by linarith)
  case loss => linarith [mul_le_mul_of_nonneg_right loss.le P.ℓA.cast_nonneg, mul_le_mul_of_nonneg_right ℓ1 ε0.le]

/-- **Lemma A.10.** -/
theorem likeChannel (ε0 : 0 < ε) (δ0 : 0 < δ) :
    ∀ᶠ P in l, (P.recipientErrors.pr fun e => ¬LikeChannel P (flipRate θ) ε e) < δ := by
  obtain ⟨β, β0, β1, hβ⟩ : ∃ β, 0 < β ∧ β ≤ 1 ∧ β ≤ ε / 2 := ⟨_, lt_min one_pos (half_pos ε0), min_le_left .., min_le_right ..⟩
  have p0 := flipRate_pos h.pos
  obtain ⟨γ, γ0, step₂⟩ := h.independentBits β0 β1
  filter_upwards [h.nearlyDisjoint (inv_pos.2 p0).le γ0 δ0, step₂, h.fixedWeight (mul_pos (exp_pos (-β)) p0) β0 β1]
    with P step₁ step₂ step₃
  refine lt_of_le_of_lt (Law.pr_mono _ fun e => mt fun he ξ => ?_) step₁
  have independent := step₂ e he ξ
  exact ((step₃ e he.weight ξ (independent.pow_le p0.le (flipRate_lt_half θ).le)).trans independent).mono
    (by linarith [mul_le_mul_of_nonneg_left hβ P.ℓA.cast_nonneg])

end Regime
end AlekhnovichSize.FewVectors
