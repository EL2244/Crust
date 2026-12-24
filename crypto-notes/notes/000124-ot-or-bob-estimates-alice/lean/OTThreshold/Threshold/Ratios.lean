import Shared.Cryptography.Noise.Sampling
import OTThreshold.Threshold.Protocol

/-! # Making both ratios tiny (Lemma 10.3, Steps 1 and 2)

Past the threshold, the ratios `a / α` and `b / α` have a product below `1`. Local noise lowers one and raises the other by
the same factor, which can bring both below `1`. The XOR of `j` samples then raises both to the power `j`.

In the paper only one party adds noise. Here both do, which spares a case distinction and keeps the correlation below
`1 / 2`. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity Source
open Cryptography (Str)

variable (N : LocalNoise) (S : Source F2 F2)

/-! ## Local noise trades one ratio for the other -/

/-- The mean of the sign by which a party multiplies its own. -/
def meanSign {k : ℕ} (flip : Str k → F2) : ℝ := (unif (Str k)).ex fun r => bitSign (flip r)

theorem correlation_addNoise : (addNoise N S).correlation = meanSign N.alice * meanSign N.bob * S.correlation := by
  change (S.views.ex fun v => (unif _).ex fun r => (unif _).ex fun r' =>
    bitSign (S.outA v.1 + N.alice r) * bitSign (S.outB v.2 + N.bob r')) = _
  simp only [bitSign_add, mul_mul_mul_comm _ (bitSign (N.alice _)), Law.ex_const_mul, Law.ex_mul_const]
  exact mul_comm _ _

/-- The other party's noise scales one's estimate, and one's own coins tell nothing. -/
theorem adv₂_noisy {V : Type} {k : ℕ} (μ : Law (V × F2)) (flip : Str k → F2) :
    adv₂ (μ.bind fun p => (unif (Str k)).bind fun own => (unif (Str k)).map fun r => ((p.1, own), p.2 + flip r)) =
      meanSign flip ^ 2 * adv₂ μ := by
  rw [IsCondMean.adv₂_eq (s := fun v => meanSign flip * condMean μ v.1)]
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_const, mul_pow, Law.ex_const_mul, adv₂]
  · intro f
    simp only [Law.ex_bind, Law.ex_map, add_comm _ (flip _), bitSign_add, mul_assoc, Law.ex_mul_const, Law.ex_const,
      Law.ex_const_mul]
    exact congrArg _ (isCondMean_condMean μ fun v => (unif (Str k)).ex fun own => f (v, own))

theorem adv₂_addNoise_forAlice : adv₂ (addNoise N S).forAlice = meanSign N.bob ^ 2 * adv₂ S.forAlice :=
  adv₂_noisy S.forAlice N.bob

theorem adv₂_addNoise_forBob : adv₂ (addNoise N S).forBob = meanSign N.alice ^ 2 * adv₂ S.forBob := by
  refine .trans (congrArg adv₂ ?_) (adv₂_noisy S.forBob N.alice)
  exact S.views.bind_congr fun v => Law.bind_comm (unif _) (unif _) fun r own => .pure ((v.2, own), S.outA v.1 + N.alice r)

theorem exists_meanSign_eq {k u : ℕ} (le : u ≤ 2 ^ k) : ∃ flip : Str (k + 1) → F2, meanSign flip = u / 2 ^ k := by
  have le' : (u : ℝ) ≤ 2 ^ k := mod_cast le
  refine ⟨_, (congrArg (Law.ex · bitSign) (Cryptography.Noise.bernoulliBit_dyadic (2 ^ k - u) (k + 1))).symm.trans ?_⟩
  push_cast [le]
  have le_one : (2 ^ k - u : ℝ) / 2 ^ (k + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [pow_succ (2 : ℝ) k, Nat.cast_nonneg (α := ℝ) u])
  rw [ex_bernoulliBit (div_nonneg (sub_nonneg.2 le') (by positivity)) le_one, bitSign_one, bitSign_zero]
  field_simp
  ring

/-- Fair coins can put the quotient of the two means in any interval. -/
theorem exists_localNoise {x y : ℝ} (pos : 0 < x) (lt : x < y) : ∃ N : LocalNoise,
    meanSign N.alice ∈ Set.Ioc 0 (1 / 2) ∧ meanSign N.bob ∈ Set.Ioc 0 (1 / 2) ∧
      meanSign N.bob / meanSign N.alice ∈ Set.Ioo x y := by
  obtain ⟨q, between⟩ := exists_rat_btwn lt
  obtain ⟨u, v, hu, hv, eq⟩ : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (q : ℝ) = u / v := by
    have num : 0 < q.num := Rat.num_pos.2 (mod_cast pos.trans between.1)
    refine ⟨q.num.toNat, q.den, by omega, q.den_pos, ?_⟩
    rw [Rat.cast_def, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg num.le]
  have small {w : ℕ} (pos : 0 < w) (le : w ≤ u + v) :
      ∃ flip : Str (u + v + 2) → F2, meanSign flip = w / 2 ^ (u + v + 1) ∧ meanSign flip ∈ Set.Ioc 0 (1 / 2) := by
    have half : w * 2 ≤ 1 * 2 ^ (u + v + 1) := by have := (u + v).lt_two_pow_self; omega
    obtain ⟨flip, mean⟩ := exists_meanSign_eq (k := u + v + 1) (u := w) (by omega)
    exact ⟨flip, mean, mean ▸ ⟨by positivity, (div_le_div_iff₀ (by positivity) two_pos).2 (mod_cast half)⟩⟩
  obtain ⟨alice, meanA, smallA⟩ := small hv (by omega)
  obtain ⟨bob, meanB, smallB⟩ := small hu (by omega)
  refine ⟨⟨_, alice, bob⟩, smallA, smallB, ?_⟩
  rwa [meanA, meanB, div_div_div_cancel_right₀ (by positivity), ← eq]

/-- **Step 1.** Past the threshold, some local noise brings both ratios below `1`. -/
theorem exists_balancing_noise {α a b : ℝ} (ha : 0 < a) (hb : 0 < b) (past : √(a * b) < α) :
    ∃ (N : LocalNoise) (β θ : ℝ), 0 < β ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ S : Source F2 F2, α ≤ S.correlation →
      (addNoise N S).correlation ∈ Set.Icc β (1 / 2) ∧
      (adv₂ S.forAlice ≤ a → adv₂ (addNoise N S).forAlice ≤ θ * (addNoise N S).correlation) ∧
      (adv₂ S.forBob ≤ b → adv₂ (addNoise N S).forBob ≤ θ * (addNoise N S).correlation) := by
  have hα : 0 < α := (Real.sqrt_nonneg _).trans_lt past
  obtain ⟨N, ⟨hs, s_le⟩, ⟨ht, t_le⟩, above, below⟩ := exists_localNoise (div_pos hb hα)
    ((div_lt_div_iff₀ hα ha).2 (by linarith [(Real.sqrt_lt' hα).1 past]) : b / α < α / a)
  refine ⟨N, ?_⟩
  simp only [correlation_addNoise, adv₂_addNoise_forAlice, adv₂_addNoise_forBob]
  generalize meanSign N.alice = s at *
  generalize meanSign N.bob = t at *
  rw [div_lt_div_iff₀ (by assumption) (by assumption)] at above below
  -- The new ratios are at most `t a / (s α)` and `s b / (t α)`.
  refine ⟨s * t * α, max (t * a / (s * α)) (s * b / (t * α)), by positivity, le_max_of_le_left (by positivity),
    max_lt ((div_lt_one (by positivity)).2 (by linarith)) ((div_lt_one (by positivity)).2 (by linarith)),
    fun S correlated => ⟨⟨by gcongr, ?_⟩, fun alice => ?_, fun bob => ?_⟩⟩
  · have le_one : S.correlation ≤ 1 := by linarith [S.correlation_eq_agreement, show S.agreement ≤ 1 from Law.pr_le_one ..]
    calc s * t * S.correlation ≤ 1 / 2 * (1 / 2) * 1 := by gcongr; linarith
      _ ≤ 1 / 2 := by norm_num
  · calc t ^ 2 * adv₂ S.forAlice ≤ t ^ 2 * a := by gcongr
      _ = t * a / (s * α) * (s * t * α) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_left ..
  · calc s ^ 2 * adv₂ S.forBob ≤ s ^ 2 * b := by gcongr
      _ = s * b / (t * α) * (s * t * α) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right ..

/-! ## Step 2: under XOR, `α`, `a` and `b` all multiply exactly -/

theorem correlation_xorSamples (j : ℕ) : (xorSamples j S).correlation = S.correlation ^ j := by
  change ((S.views.iid (Fin j)).ex fun s => bitSign (∑ i, S.outA (s i).1) * bitSign (∑ i, S.outB (s i).2)) = _
  simp only [bitSign_sum, ← Finset.prod_mul_distrib]
  exact (Law.ex_pi_prod (fun _ => S.views) fun _ v => bitSign (S.outA v.1) * bitSign (S.outB v.2)).trans (Fin.prod_const ..)

theorem adv₂_xorSamples_forAlice (j : ℕ) : adv₂ (xorSamples j S).forAlice = adv₂ S.forAlice ^ j := by
  rw [← Fin.prod_const, ← adv₂_xorOf, xorOf, forAlice, forAlice, Law.pi_map]
  rfl

theorem adv₂_xorSamples_forBob (j : ℕ) : adv₂ (xorSamples j S).forBob = adv₂ S.forBob ^ j := by
  rw [← Fin.prod_const, ← adv₂_xorOf, xorOf, forBob, forBob, Law.pi_map]
  rfl

end OTThreshold.Amp
