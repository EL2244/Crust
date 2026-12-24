import KRW.Towers.OneInversion
import KRW.Logarithmic.Implications

/-! # Every reading of the conjecture puts us in the secure case (Lemma 11.5) -/

noncomputable section

namespace KRW

open Filter

variable {M : Measure} {V : Version}

/-- Always put on top a function that adds `εk`. -/
theorem EveryInner.secure (h : EveryInner M V) : Secure M (3 / 4) := by
  obtain ⟨ε, hε, h⟩ := h
  refine (deepTowers_of_layers hε hε ?_).secure (by norm_num) (by norm_num)
  filter_upwards [h, eventually_gt_atTop 0] with k h pos n g nonconst few
  obtain ⟨f, adds⟩ := h n g.toPartial ((lg_mono (Nat.le_mul_of_pos_right n pos)).trans few) (nonconst.allowed V)
  exact ⟨f, .inl (by simpa using adds)⟩

/-- Always put underneath a function that adds `k/2`. -/
theorem WeakConjecture.secure (h : WeakConjecture) : Secure .depth (3 / 4) := by
  obtain ⟨c, h⟩ := h
  refine (deepTowers_of_layers (δ := 1 / (2 * (|c| + 1))) one_half_pos (by positivity) ?_).secure (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 2] with k two n f nonconst few
  obtain ⟨g, adds⟩ := h n k f nonconst two
  have loss : c * lg (n * k) ≤ k / 2 :=
    (mul_le_mul (b := |c| + 1) (by linarith [le_abs_self c]) few (lg_nonneg _) (by positivity)).trans_eq (by field_simp)
  exact ⟨g, .inr (by simp only [Measure.of]; linarith)⟩

theorem Doubling.secure {β a : ℝ} (h : Doubling M β a) (hβ : 1 < β) : ∃ θ, 0 < θ ∧ θ < 1 ∧ Secure M θ := by
  obtain ⟨γ, γ0, hγ⟩ := exists_two_rpow_lt hβ
  have pos : 0 < |a| + 1 := by positivity
  have deep := h.deepTowers (δ := 1 / (|a| + 1)) γ0.le hγ (abs_nonneg a) (by linarith [le_abs_self a]) (by positivity)
    ((div_le_one pos).2 (by linarith [abs_nonneg a])) (by rw [one_div_mul_eq_div, div_lt_one pos]; linarith)
  have gain : 0 < 1 / (|a| + 1) * γ := by positivity
  have e0 : 0 < 1 / (|a| + 1) * γ + 1 := by linarith
  obtain ⟨θ, above, below⟩ := exists_between ((div_lt_one (a := 1) e0).2 (by linarith))
  have θ0 : 0 < θ := (one_div_pos.2 e0).trans above
  exact ⟨θ, θ0, below, deep.secure θ0 ((div_lt_iff₀' e0).1 above)⟩

theorem SelfComposition.doubling (h : SelfComposition M V) : ∃ β > (1 : ℝ), Doubling M β 1 := by
  obtain ⟨ε, hε, c, h⟩ := h
  refine ⟨1 + ε, by linarith, c, fun n f nonconst => ?_⟩
  simpa only [toPartial_comp, Measure.ofPartial_toPartial, Real.rpow_one] using h n f.toPartial (nonconst.allowed V)

theorem SelfComposition.secure (h : SelfComposition M V) : ∃ θ, 0 < θ ∧ θ < 1 ∧ Secure M θ :=
  let ⟨_, hβ, doubling⟩ := h.doubling; doubling.secure hβ

/-- **Lemma 11.5.** -/
theorem conjecture_makes_inversion_deep : ConjectureMakesInversionDeep := by
  have doubled {M : Measure} (h : SelfComposition M .total) : InversionIsDeep M :=
    let ⟨_, h0, h1, secure⟩ := h.secure; secure.inversionIsDeep h0 h1
  refine ⟨?_, fun weak => weak.secure.inversionIsDeep (by norm_num) (by norm_num)⟩
  rintro M (h | h | h)
  exacts [doubled h.selfComposition, h.secure.inversionIsDeep (by norm_num) (by norm_num), doubled h]

/-- Towers of constant height are as deep as any multiple of `k`. -/
theorem SelfComposition.exists_tower (hyp : SelfComposition M V) (K : ℝ) :
    ∃ h : ℕ, 1 ≤ h ∧ ∀ᶠ k : ℕ in atTop, ∃ (n : ℕ) (f : BoolFn (Fin n)), IsTower k h f ∧ K * k ≤ M.of f :=
  let ⟨_, hβ, doubling⟩ := hyp.doubling; doubling.exists_tower hβ K

theorem Conjecture.doubling {a c : ℝ} (h : Conjecture M (fun mn => c * lg mn ^ a) V) : Doubling M 2 a := by
  refine ⟨c * 2 ^ a, fun n f nonconst => ?_⟩
  have := h n n f f.toPartial nonconst (nonconst.allowed V)
  simp only [toPartial_comp, Measure.ofPartial_toPartial] at this
  rw [← pow_two, lg_pow, Nat.cast_ofNat, Real.mul_rpow zero_le_two (lg_nonneg n)] at this
  linarith

/-- With a loss of `logᵃ` for `a < 2`, inversion is nearly as costly as the best known formulas. -/
theorem Conjecture.secure {a c θ : ℝ} (h : Conjecture M (fun mn => c * lg mn ^ a) V) (h1 : 1 ≤ a) (h2 : a < 2) (hθ : 1 / 2 < θ) :
    Secure M θ := by
  have θ0 : 0 < θ := by linarith
  have inverse : 1 / θ < 2 := (div_lt_iff₀ θ0).2 (by linarith)
  obtain ⟨e, above, below⟩ := exists_between (max_lt h2 inverse)
  rw [max_lt_iff, div_lt_iff₀ θ0] at above
  have hγ : (2 : ℝ) ^ (e - 1) < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (show e - 1 < 1 by linarith)
  exact (h.doubling.deepTowers (s := a - (e - 1)) (by linarith [above.1]) hγ (by linarith) (by linarith) zero_le_one le_rfl
    (by linarith [above.1])).secure θ0 (by linarith [above.2])

end KRW
