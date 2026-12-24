import PlantedClique.Hardness.Estimator
import PlantedClique.TensorPca.HardNetwork.FaintSpikes
import PlantedClique.TensorPca.HardNetwork.Gaussians
import PlantedClique.TensorPca.HardNetwork.Secrets

/-!
# From a correlation to an estimate (Step 1 of Lemma 14.10)

If a network is not hard, then a small test estimates its contraction, even on tensors that are spiked at the threshold.
We take the estimator from Theorem 10.9 (`exists_estimator`). It scrambles each edge by a signed permutation, where the
paper has an orthogonal map, and it weakens the signs. It is accurate if the result is faint. Weakening by
`m ^ (-1 / k)` is enough for that, and costs only a factor `m` in a sum of degree `k`.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Complexity Filter Finset

variable {k m Z : ℕ}

/-- A spike with the secret `v` on each node `u`, of strength `t u`. -/
def nodeSpikes (t : Fin k → ℝ) (v : Fin m → ℝ) (q : Fin k × Triple m) : ℝ := spike (t q.1) v q.2

theorem measurable_nodeSpikes (t : Fin k → ℝ) : Measurable (nodeSpikes (m := m) t) := by unfold nodeSpikes; fun_prop

/-- Draw a uniform secret, and then signs whose means are these spikes. -/
def spikedSigns (m : ℕ) (t : Fin k → ℝ) : Law (Fin k × Triple m → Bool) :=
  (sphere (Fin m)).mixture fun v => signs (nodeSpikes t v)

theorem ex_spikedSigns (t : Fin k → ℝ) (φ : (Fin k × Triple m → Bool) → ℝ) :
    (spikedSigns m t).ex φ = (sphere (Fin m)).ex fun v => (signs (nodeSpikes t v)).ex φ :=
  Random.ex_mixture _ φ (measurable_ex_signs (measurable_nodeSpikes t))

theorem flatMeanLE_spikedSigns (t : Fin k → ℝ) {φ : (Fin k × Triple m → Bool) → ℝ} (nonneg : ∀ y, 0 ≤ φ y) :
    FlatMeanLE ((spikedSigns m t).ex φ) fun v => (signs (nodeSpikes t v)).ex φ :=
  ex_spikedSigns t φ ▸ .of_signs (measurable_nodeSpikes t) nonneg

/-- To scramble the means of independent signs, it is enough to move and flip the signs. This keeps a law faint. -/
theorem exists_shuffle (H : Network k) (ω : Scrambler H.Edge (Fin k) (Fin 3) m) :
    ∃ shuffle : (Fin k × Triple m → Bool) → Fin k × Triple m → Bool,
      (∀ (θ : ℝ) (μ : Fin k × Triple m → ℝ), (signs fun q => θ * scramble H.edge ω (fun u c => μ (u, c)) q.1 q.2)
        = (signs fun q => θ * μ q).map shuffle) ∧
      ∀ Z P, 0 < Z → Faint (4 * Z + 2) P → Faint Z (P.map shuffle) := by
  have sign (q : Fin k × Triple m) : ∃ b, ∏ d, legSign H.edge ω.2 (q.1, d) (q.2 d) = sgn b :=
    ((abs_eq zero_le_one).1 (by simp [abs_prod])).elim (fun e => ⟨true, e⟩) fun e => ⟨false, e⟩
  choose flips flipped using sign
  let source (q : Fin k × Triple m) : Fin k × Triple m := (q.1, fun d => ω.1 (H.edge q.1 d) (q.2 d))
  have distinct : Function.Injective source := fun ⟨u, c⟩ ⟨u', c'⟩ same => by
    obtain ⟨rfl : u = u', same⟩ := Prod.mk.inj same
    exact congrArg _ (funext fun d => (ω.1 _).injective (congrFun same d))
  refine ⟨fun y q => y (source q) == flips q, fun θ μ => ?_,
    fun Z P pos faint => (faint.reindex distinct).flip pos flips⟩
  have moved := signs_mul_sgn (fun q => θ * μ (source q)) flips
  rw [← signs_map_comp (fun q => θ * μ q) distinct] at moved
  exact Eq.trans (congrArg signs (funext fun q => by simp only [scramble, flipped, source]; ring)) moved

/-- So scrambled and weakened spikes are faint if weaker spikes are. -/
theorem faint_scrambled_spikes [NeZero m] (H : Network k) {θ : ℝ} {t : Fin k → ℝ} (hθ : |θ| ≤ 1)
    (weak : ∀ u, |t u| ≤ threshold m) (pos : 0 < Z) (rare : (sphere (Fin m)).pr (¬Flat ·) ≤ 1 / (2 * Z : ℕ))
    (faint : Faint (4 * (2 * Z) + 2) (spikedSigns m fun u => θ * t u)) :
    Faint Z ((spikedSigns m t).bind fun z => scrambled H.edge θ fun q => sgn (z q)) := fun f test => by
  choose shuffle moves keeps using exists_shuffle (m := m) H
  let given (v : Fin m → ℝ) := (signs (nodeSpikes t v)).ex fun z => (scrambled H.edge θ fun q => sgn (z q)).ex (|f ·|)
  let shuffled (y : Fin k × Triple m → Bool) := (unif _).ex fun ω => |f (shuffle ω y)|
  have bounded (v : Fin m → ℝ) : |given v| ≤ 1 :=
    Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun y => (abs_abs _).trans_le (test.bounded y)
  -- Given a flat secret, it comes to the same to draw signs with weaker spikes and shuffle them.
  have same (v : Fin m → ℝ) (flat : Flat v) : given v = (signs (nodeSpikes (fun u => θ * t u) v)).ex shuffled := by
    dsimp only [given, shuffled]
    rw [← Law.ex_bind, signs_bind_scrambled (μ := nodeSpikes t v) _ hθ fun q => flat.abs_spike_le_one (weak q.1) q.2,
      scrambled, Law.ex_bind, Law.ex_comm (signs _)]
    refine Law.ex_congr _ fun ω => ?_
    rw [moves ω θ (nodeSpikes t v), Law.ex_map]
    exact congrArg (fun μ => (signs μ).ex _) (funext fun q => (mul_assoc _ _ _).symm)
  -- Those are faint, however they are shuffled.
  have small : (spikedSigns m fun u => θ * t u).ex shuffled ≤ 3 * √(normSq f) + 1 / (2 * Z : ℕ) :=
    (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun ω => keeps ω _ _ (by omega) faint f (test.mono (by omega)))
  have onFlat : FlatMeanLE (3 * √(normSq f) + 1 / (2 * Z : ℕ)) given :=
    (flatMeanLE_spikedSigns _ fun _ => Law.ex_nonneg _ _ fun _ => abs_nonneg _).mono
      (fun v flat => (same v flat).le) small
  calc _ = (sphere (Fin m)).ex given := by rw [Law.ex_bind, ex_spikedSigns]
    _ ≤ 3 * √(normSq f) + 1 / (2 * Z : ℕ) + (sphere (Fin m)).pr (¬Flat ·) :=
        onFlat.ex_le (measurable_ex_signs (measurable_nodeSpikes t) _) bounded
    _ ≤ 3 * √(normSq f) + 1 / (2 * Z : ℕ) + 1 / (2 * Z : ℕ) := by gcongr
    _ = 3 * √(normSq f) + 1 / Z := by push_cast; ring

/-- By `faint_spikes`, it is enough to weaken them by any power of `m`. -/
theorem eventually_faint_scrambled_spikes (odd : HardAtOddOrders) (H : Network k) (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ t : Fin k → ℝ, (∀ u, |t u| ≤ threshold m) →
      Faint (m ^ C) ((spikedSigns m t).bind fun z => scrambled H.edge ((m : ℝ) ^ (-δ)) fun q => sgn (z q)) := by
  filter_upwards [faint_spikes odd (Fin k) 3 (C + 1) hδ, pr_not_flat_le (C + 1), eventually_ge_atTop 10]
    with m faint rare large t weak
  have : NeZero m := ⟨by omega⟩
  have size : 0 < m ^ C := Nat.pow_pos (by omega)
  have room : m ^ C * 10 ≤ m ^ (C + 1) := Nat.mul_le_mul_left _ large
  have nonneg := Real.rpow_nonneg m.cast_nonneg (-δ)
  refine faint_scrambled_spikes H ((abs_of_nonneg nonneg).trans_le ?_) weak size (rare.trans ?_)
    ((faint (fun u => (m : ℝ) ^ (-δ) * t u) fun u => ?_).mono (by omega) (by omega))
  · exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 (NeZero.pos m)) (neg_nonpos.2 hδ.le)
  · rw [← Nat.cast_pow]
    gcongr
    omega
  · grw [abs_mul, abs_of_nonneg nonneg, weak, threshold, sub_eq_neg_add, Real.rpow_add (by positivity), Nat.cast_ofNat]

/-- The sum that the estimator of Theorem 10.9 estimates is the contraction. -/
theorem signedSum_edge (H : Network k) (z : Fin k × Triple m → Bool) :
    signedSum H.edge z = H.contraction fun q => sgn (z q) := by
  rw [H.contraction_eq, signedSum, Real.sqrt_pow m.cast_nonneg]

/-- **Step 1.** A network that is not hard has a small test that estimates its contraction on spiked tensors. -/
theorem exists_contraction_estimator (odd : HardAtOddOrders) [NeZero k] (H : Network k) (C A : ℕ) :
    ∀ᶠ m : ℕ in atTop, ¬H.HardOnSigns m (m ^ C) → ∃ g : (Fin k × Triple m → Bool) → ℝ, Tossable (m ^ (C + 1)) g ∧
      ∀ t : Fin k → ℝ, (∀ u, |t u| ≤ threshold m) →
        ((spikedSigns m t).ex fun z => |(m : ℝ) ^ (C + 2) * g z - H.contraction fun q => sgn (z q)|)
          ≤ 1 / (m : ℝ) ^ A := by
  obtain ⟨C', estimator⟩ := exists_estimator H.edge H.exists_leg C A
  have nodes : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  filter_upwards [estimator, eventually_faint_scrambled_spikes odd H C' (one_div_pos.2 nodes), eventually_ge_atTop 1]
    with m estimator faint large easy
  simp only [Network.HardOnSigns, not_forall, not_le, Nat.cast_pow, ← signedSum_edge] at easy ⊢
  obtain ⟨f, test, correlated⟩ := easy
  have loss : 1 / (m : ℝ) ≤ ((m : ℝ) ^ (-(1 / k) : ℝ)) ^ Fintype.card (Fin k) := by
    simp [← Real.rpow_mul_natCast, nodes.ne', Real.rpow_neg_one]
  obtain ⟨g, small, accurate⟩ := estimator f test correlated.le _ (Real.rpow_nonneg m.cast_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 large) (neg_nonpos.2 (one_div_pos.2 nodes).le)) loss
  exact ⟨g, small, fun t weak => accurate _ (faint t weak)⟩

end PlantedClique.Pca.HardNetwork
