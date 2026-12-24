import SearchToDecision.RareSets.Doubling
import SearchToDecision.RareSets.Reaches

/-!
# Large values escape (Lemma 11.3)

Let a density lie on points where `p` is far above its mean and its value stays. As long as the density avoids the points
where uniformity fails, it can be passed on to one for steps of twice the width. Repeated doubling carries the width past the
time that the walk takes to mix, and then no large value can stay. So the density must reach the points of failure.
-/

noncomputable section
namespace SearchToDecision
open Fintype (card)
namespace RareSets

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] {m : ℕ} {α τ Λ H : ℝ} {p ν a : Matrix ρ ι F → ℝ}
  {Bad : Matrix ρ ι F → Prop}

/-- The density `ν` lies below `p`, on points where `p` is at least `H` and its value stays. -/
structure StageDensity (m : ℕ) (Λ H : ℝ) (p ν : Matrix ρ ι F → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ν x
  le : ∀ x, ν x ≤ p x
  support : ∀ x, 0 < ν x → H ≤ p x ∧ Stays m Λ (1 / 2 ^ 11) p x

theorem StageDensity.restrict {P : Matrix ρ ι F → Prop} (nonneg : ∀ x, 0 ≤ ν x) (le : ∀ x, ν x ≤ p x)
    (good : ∀ x, P x → H ≤ p x ∧ Stays m Λ (1 / 2 ^ 11) p x) : StageDensity m Λ H p fun x => ν x * ind (P x) where
  nonneg x := mul_nonneg (nonneg x) (ind_nonneg _)
  le x := mul_ind_le ((nonneg x).trans (le x)) fun _ => le x
  support x pos := good x <| by
    by_contra outside
    simp [ind_false outside] at pos

/-- **One stage.** A density that avoids the failures of uniformity gives one for twice the width, with a constant share of
the mass. -/
theorem StageDensity.next (hq : 4 ≤ card F) (hν : StageDensity m Λ H p ν) (hp : Floored α p) (hτ : 1 ≤ τ) (hΛ : 1 ≤ Λ)
    (uniform₁ : ∀ y, ¬Bad y → UniformAt ((α / 2) ^ 3) m (T m p) y)
    (uniform₂ : ∀ y, ¬Bad y → UniformAt ((α / 2) ^ 3) m (T m (T m p)) y)
    (avoids : ∀ j, massOn (T j ν) Bad ≤ (𝔼 x, ν x) / 2 ^ 40) (rare : (card F : ℝ) ^ 3 * (2 * α / τ) ≤ (𝔼 x, ν x) / 2 ^ 40) :
    ∃ Λ' ν', 1 ≤ Λ' ∧ Λ' ^ 4 = τ ^ 5 * Λ ^ 3 ∧ StageDensity (m + m) Λ' (H / Λ) (T m p) ν' ∧ (∀ x, ν' x ≤ T m ν x) ∧
      𝔼 x, ν x ≤ 2 ^ 14 * (𝔼 x, ν' x) := by
  have τ_pos : 0 < τ := one_pos.trans_le hτ
  have root {y : ℝ} (hy : 1 ≤ y) : ∃ r : ℝ, 1 ≤ r ∧ r ^ 2 = y := ⟨√y, Real.one_le_sqrt.2 hy, Real.sq_sqrt (by linarith)⟩
  obtain ⟨Λ₁, hΛ₁, root₁⟩ := root (one_le_mul_of_one_le_of_one_le hτ hΛ)
  obtain ⟨Λ₂, hΛ₂, root₂⟩ := root (one_le_mul_of_one_le_of_one_le hτ (one_le_pow₀ (n := 3) hΛ₁))
  let Halfway (z : Matrix ρ ι F) : Prop := H / Λ ≤ T m p z ∧ Stays m Λ₁ (1 / 2 ^ 8) (T m p) z
  let Next (z : Matrix ρ ι F) : Prop := H / Λ ≤ T m p z ∧ Stays (m + m) Λ₂ (1 / 2 ^ 11) (T m p) z
  have nonneg := T_nonneg m hν.nonneg
  have le := T_mono m hν.le
  have first : 1 / 2 ^ 13 * massOn ν (Regular τ m p) ≤ massOn (T m ν) Halfway := by
    rw [massOn_T]
    refine mul_massOn_le hν.nonneg (T_ind_nonneg m _) fun x pos regular => ?_
    obtain ⟨large, stays⟩ := hν.support x pos
    exact (stays.square_root hq hp τ_pos.le (by linarith) root₁.ge regular).trans <|
      T_mono m (fun z => ind_mono fun h => ⟨(div_le_iff₀' (by linarith)).2 (large.trans h.1), h.2⟩) x
  have second : massOn (T m ν) Halfway ≤ massOn (T m ν) Next + massOn (T m ν) fun z => ¬Regular τ m (T m p) z :=
    massOn_le_add nonneg fun z h => (Classical.em _).imp_left fun regular =>
      ⟨h.1, h.2.double hq (hp.smooth m) (by linarith) (by linarith) root₂.ge regular⟩
  have irregular₁ := massOn_not_regular_le hp τ_pos hν.nonneg hν.le uniform₁
  have irregular₂ := massOn_not_regular_le (hp.smooth m) τ_pos nonneg le uniform₂
  rw [← T_add (m + m) m] at irregular₂
  have share : 𝔼 x, ν x ≤ 2 ^ 14 * massOn (T m ν) Next := by
    generalize (card F : ℝ) ^ 3 * (2 * α / τ) = small at rare irregular₁ irregular₂
    linarith only [first, second, irregular₁, irregular₂, rare, avoids (m + m), avoids (m + m + m),
      massOn_add_massOn_not ν (Regular τ m p), Law.ex_nonneg (unif _) (fun x => ν x) hν.nonneg]
  refine ⟨Λ₂, _, hΛ₂, ?_, .restrict (P := Next) nonneg le fun _ h => h, fun x => mul_ind_le (nonneg x) fun _ => le_rfl, share⟩
  calc Λ₂ ^ 4 = (Λ₂ ^ 2) ^ 2 := by ring
    _ = τ ^ 2 * (Λ₁ ^ 2) ^ 3 := by rw [root₂]; ring
    _ = _ := by rw [root₁]; ring

/-- Values far above the mean can stay only while `T p` has variance. -/
theorem StageDensity.mean_le_variance (hν : StageDensity m Λ H p ν) (hp : Floored α p) (hΛ : 0 < Λ) (high : Λ * (2 * α) ≤ H) :
    α ^ 2 / 2 * (𝔼 x, ν x) ≤ Var (T m p) := by
  rw [Law.variance, (hp.smooth m).mean, ← mean_T m fun z => (T m p z - α) ^ 2, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun x => ?_
  rcases (hν.nonneg x).eq_or_lt with zero | pos
  · rw [← zero, mul_zero]
    exact T_nonneg m (fun _ => sq_nonneg _) x
  obtain ⟨large, stays⟩ := hν.support x pos
  have deviates (z) : α ^ 2 ≤ α ^ 2 * ind (Λ * T m p z < p x) + (T m p z - α) ^ 2 := by
    by_cases low : Λ * T m p z < p x
    · rw [ind_true low]
      linarith [sq_nonneg (T m p z - α)]
    · have := le_of_mul_le_mul_left (high.trans (large.trans (not_lt.1 low))) hΛ
      rw [ind_false low, mul_zero, zero_add]
      exact pow_le_pow_left₀ hp.mean_pos.le (by linarith) 2
  have on_average := const_le_T m deviates x
  rw [Stays] at stays
  grw [T_add_fun, T_const_mul, stays] at on_average
  grw [hν.le x, hp.le_one x]
  linarith only [on_average, sq_nonneg α]

/-- **Lemma 11.3 (large values escape).** After `R` stages the width would be `M` and the mass at least `w`, which the mixing
of the walk forbids. The hypothesis `high` says that the values of `p` are large enough to survive the losses of all the
stages. -/
theorem large_values_escape (hq : 4 ≤ card F) {m₀ M R : ℕ} {w : ℝ} (hτ : 1 ≤ τ) (hw : 0 ≤ w)
    (rare : (card F : ℝ) ^ 3 * (2 * α / τ) ≤ w / 2 ^ 40) (mixes : 1 / 2 ^ M < α ^ 2 / 2 * w) (hp : Floored α p)
    (hν : StageDensity m Λ H p ν) (hm : m₀ ≤ m) (width : 2 ^ R * m = M) (mass : (2 ^ 14) ^ R * w ≤ 𝔼 x, ν x) (hΛ : 1 ≤ Λ)
    (high : Λ ^ 4 * (τ ^ 5) ^ R * (2 * α) ≤ H)
    (uniform : ∀ j n, j + m ≤ 2 * M → n ≤ M → ∀ y, ¬Bad y → UniformAt ((α / 2) ^ 3) n (T j p) y)
    (below : ∀ x, ν x ≤ a x) (share : 𝔼 x, a x ≤ 2 ^ 14 * (𝔼 x, ν x)) : Reaches Bad m₀ R a := by
  induction R generalizing m Λ H p ν a with
  | zero =>
    simp only [pow_zero, one_mul, mul_one] at width mass high
    subst width
    have α_pos := hp.mean_pos
    grw [← le_self_pow₀ hΛ four_ne_zero] at high
    apply mixes.not_ge
    calc α ^ 2 / 2 * w ≤ α ^ 2 / 2 * 𝔼 x, ν x := by gcongr
      _ ≤ Var (T m p) := hν.mean_le_variance hp (by positivity) high
      _ ≤ 1 / 2 ^ m := by grw [variance_T_le_halves, variance_le_one _ hp.abs_le_one]
  | succ R ih =>
    refine ⟨ν, hν.nonneg, below, share, (Classical.em _).imp_right fun avoids => ⟨m, hm, ?_⟩⟩
    have width' : 2 ^ R * (m + m) = M := by rw [← width]; ring
    have room : m + m ≤ M := width' ▸ Nat.le_mul_of_pos_left _ (by positivity)
    have w_le : w ≤ 𝔼 x, ν x := (le_mul_of_one_le_left hw (one_le_pow₀ (by norm_num))).trans mass
    have uniform' (j n) (hj : j + (m + m) ≤ 2 * M) (hn : n ≤ M) : ∀ y, ¬Bad y → UniformAt ((α / 2) ^ 3) n (T j (T m p)) y :=
      T_add j m p ▸ uniform (j + m) n (by omega) hn
    obtain ⟨Λ', ν', hΛ', factor, hν', below', share'⟩ := hν.next hq hp hτ hΛ (uniform m m (by omega) (by omega))
      (uniform' m m (by omega) (by omega)) (fun j => not_lt.1 fun hit => avoids ⟨j, hit⟩) (by grw [rare, w_le])
    refine ih (hp.smooth m) hν' (by omega) width' ?_ hΛ' ?_ uniform' below' ((mean_T m ν).trans_le share')
    · rw [pow_succ _ R] at mass
      linarith only [mass, share']
    · rw [le_div_iff₀ (by positivity), factor]
      linear_combination high

end RareSets

end SearchToDecision
