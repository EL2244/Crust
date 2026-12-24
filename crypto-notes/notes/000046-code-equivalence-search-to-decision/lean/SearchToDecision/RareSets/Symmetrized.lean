import SearchToDecision.Uniformity.Gowers
import SearchToDecision.RareSets.NotUniform

/-!
# The neighborhood of a rare set is rarer still (Lemma 11.5)

Unless there is a weak solver, the symmetrization of `a` is close to one value `z` on most codes. If `z` were not small, we
could cut `a` off where its symmetrization is much larger, and apply Lemma 11.4 to what is left. Uniformity would then fail on
a constant fraction of the equivalence classes, and that gives a weak solver too.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)
open RareSets

/-- A function that is mostly close to `z` keeps a mean of order `z` when it is cut off just above `z`. -/
theorem cut_off_above {Ω : Type} (μ : Law Ω) {u : Ω → ℝ} {z δ : ℝ} (nonneg : ∀ x, 0 ≤ u x) (bounded : ∀ x, |u x| ≤ 1)
    (δ_pos : 0 < δ) (δ_le : δ ≤ 1 / 8) (hz : 7 * δ ≤ z) (concentrated : (μ.pr fun x => δ < |u x - z|) ≤ 1 / 2) :
    (∀ x, u x * (1 - threshold (z + δ) δ (u x)) ≤ 2 * z) ∧ z / 4 ≤ μ.ex fun x => u x * (1 - threshold (z + δ) δ (u x)) := by
  have cut_nonneg (x) := sub_nonneg.2 (threshold_le_one (z + δ) δ (u x))
  constructor
  · intro x
    rcases le_total (u x) (z + δ + δ) with low | high
    · linarith [mul_nonneg (nonneg x) (threshold_nonneg (z + δ) δ (u x))]
    · linarith [mul_le_of_le_one_left (cut_nonneg x) (abs_le.1 (bounded x)).2, le_threshold δ_pos (bounded x) high]
  · have typical (x) : z / 2 ≤ z / 2 * ind (δ < |u x - z|) + u x * (1 - threshold (z + δ) δ (u x)) := by
      by_cases far : δ < |u x - z|
      · rw [ind_true far]
        linarith [mul_nonneg (nonneg x) (cut_nonneg x)]
      · obtain ⟨above, below⟩ := abs_le.1 (not_lt.1 far)
        have := nonneg x
        grw [ind_false far, threshold_le δ_pos (bounded x) (by linarith), δ_le]
        linarith
    have on_average := μ.const_le_ex typical
    grw [Law.ex_add, Law.ex_const_mul, ← pr_eq_ex_ind, concentrated] at on_average <;> linarith

/-- If the symmetrization of `a` is mostly close to `z`, some invariant below `a` has a mean of order `z` and is spread out
over the equivalence classes. -/
theorem Machine.Invariant.exists_spread_below {F : Type} [Field F] [Fintype F] [Bits F] {X : Setting F} {a : X.Mat → ℝ}
    {B₀ B : Finset X.Col} {s z δ : ℝ} (ha : X.Invariant a B s) (hs : 1 ≤ s) (sub : B₀ ⊆ B) (nonneg : ∀ Y, 0 ≤ a Y) (δ_pos : 0 < δ)
    (δ_le : δ ≤ 1 / 8) (hz : 7 * δ ≤ z) (concentrated : ℙ[Y, δ < |sym B₀ a Y - z|] ≤ 1 / 2) :
    ∃ a' : X.Mat → ℝ, X.Invariant a' B (2002 * (1 / δ ^ 3 * s)) ∧ (∀ Y, 0 ≤ a' Y) ∧ (∀ Y, a' Y ≤ a Y) ∧ z / 4 ≤ 𝔼 Y, a' Y ∧
      𝔼 Y, sym B₀ a' Y ^ 2 ≤ 64 * (𝔼 Y, a' Y) ^ 2 := by
  have cut := (ha.sym B₀).one_sub_threshold (by linarith) (z + δ) δ_pos (by linarith)
  let a' (Y : X.Mat) := a Y * (1 - threshold (z + δ) δ (sym B₀ a Y))
  have nonneg' (Y) : 0 ≤ a' Y := mul_nonneg (nonneg Y) (sub_nonneg.2 (threshold_le_one ..))
  have sym_eq (Y) : sym B₀ a Y * (1 - threshold (z + δ) δ (sym B₀ a Y)) = sym B₀ a' Y :=
    (Law.ex_mul_const ..).symm.trans (Law.ex_congr _ fun g : MonomialMap.fixing F B₀ => congrArg _ (cut.marked g.1 g.2 Y).symm)
  obtain ⟨capped, mean⟩ := cut_off_above (unif _) (u := sym B₀ a) (fun Y => Law.ex_nonneg _ _ fun _ => nonneg _)
    (ha.sym B₀).abs_le δ_pos δ_le hz concentrated
  simp only [sym_eq, mean_sym] at capped mean
  refine ⟨a', (ha.mul (cut.mark sub)).mono ?_, nonneg',
    fun Y => mul_le_of_le_one_right (nonneg Y) (sub_le_self 1 (threshold_nonneg ..)), mean, Law.ex_le_const _ fun Y => ?_⟩
  · have large : 1 ≤ 1 / δ ^ 3 := (one_le_div (by positivity)).2 (pow_le_one₀ δ_pos.le (by linarith))
    rw [div_eq_mul_one_div 1000]
    generalize 1 / δ ^ 3 = C at large
    nlinarith only [large, hs]
  · have capped' : sym B₀ a' Y ≤ 8 * (𝔼 Y, a' Y) := by linarith [capped Y]
    exact (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun _ => nonneg' _) capped' 2).trans_eq (by ring)

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- **Lemma 11.5 (the symmetrized invariant is small).** Think of `b` as the indicator of a set of measure `ς`, and of `a` as
that of the codes with a fair share of their neighbors in the set. Unless there is a weak solver, the density of `a` among the
codes equivalent to a typical one is much less than `ς`. -/
theorem sym_is_small (hq : 4 ≤ card F) (h ω : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∃ W₀ : ℕ, ∀ᶠ X in hard F A,
    ∀ (W : ℕ) (ς : ℝ) (a b : X.Mat → ℝ) (B₀ B : Finset X.Col), W₀ ≤ W → W ≤ X.N → 1 / W ^ ω ≤ ς → ς ≤ 1 / W ^ 50 →
      X.Invariant a B X.s → X.Invariant b B X.s → B₀ ⊆ B → B.card ≤ h → (∀ Y, 0 ≤ a Y) → (∀ Y, 0 ≤ b Y) →
      𝔼 Y, b Y ≤ ς → (∀ Y, T 64 b Y < 1 / W → a Y ≤ ς / W ^ 3) → ℙ[Y, ς / W < sym B₀ a Y] ≤ γ := by
  obtain ⟨c, not_uniform⟩ := not_uniform_near_rare_set F hq ω (m := 64) (by decide)
  obtain ⟨W₀, not_uniform⟩ := eventually_atTop.1 not_uniform
  refine ⟨W₀ + 2 ^ 20, ?_⟩
  filter_upwards [hard_resize (concentration F A h (ω + 2) (lt_min hγ one_half_pos)) 1,
    hard_resize (gowers_uniformity F A hq h (c + 2) (γ := 1 / 2 ^ 114) (by positivity)) ((ω + 2) * 3 + 1),
    of_large (large_one_le_s F A)]
  intro X concentrated uniform hs W ς a b B₀ B hW W_le ς_ge ς_le ha hb sub few a_nonneg b_nonneg rare near
  have W_large : (2 ^ 20 : ℝ) ≤ W := by exact_mod_cast (Nat.le_add_left ..).trans hW
  have W_le' : (W : ℝ) ≤ X.N := Nat.cast_le.2 W_le
  have W_pos : (0 : ℝ) < W := by linarith only [W_large]
  have W_ge : (1 : ℝ) ≤ W := by linarith only [W_large]
  have ς_pos : 0 < ς := lt_of_lt_of_le (by positivity) ς_ge
  obtain ⟨z, close⟩ : ∃ z, ℙ[Y, 1 / X.N ^ (ω + 2) < |sym B₀ a Y - z|] ≤ min γ (1 / 2) :=
    concentrated (X.s + 1) (by linarith only [hs]) (by nlinarith only [hs, W_large, W_le']) _ B₀ (ha.sym B₀)
      ((Finset.card_le_card sub).trans few)
  have precise : 1 / (X.N : ℝ) ^ (ω + 2) ≤ ς / W / 8 :=
    calc _ ≤ 1 / (W : ℝ) ^ (ω + 2) := by gcongr
      _ = 1 / W ^ ω / W / W := by ring
      _ ≤ _ := by gcongr; linarith only [W_large]
  refine le_trans (Law.pr_mono _ fun Y large => lt_of_lt_of_le ?_ (le_abs_self _)) (close.trans (min_le_left ..))
  suffices z < 7 / 8 * (ς / W) by linarith only [this, precise, large]
  -- Suppose that the typical value is not small.
  by_contra! hz
  have ς_div_le : ς / W ≤ 1 := by grw [← W_large, ς_le, ← W_ge]; norm_num
  obtain ⟨a', ha', nonneg, below, mean, spread⟩ := ha.exists_spread_below hs sub a_nonneg (by positivity)
    (by linarith only [precise, ς_div_le]) (by linarith only [precise, hz]) (close.trans (min_le_right ..))
  rw [one_div_pow, one_div_one_div, ← pow_mul] at ha'
  have near' : NearRareSet 64 (1 / W) ς a' b := by
    refine ⟨by positivity, by gcongr, ς_pos, by rwa [one_div_pow], nonneg, fun Y => (abs_le.1 (ha'.abs_le Y)).2, b_nonneg,
      fun Y => (abs_le.1 (hb.abs_le Y)).2, rare, ?_, fun Y away => (below Y).trans ((near Y away).trans_eq (by ring))⟩
    calc (1 / W) ^ 2 * ς = ς / W / W := by ring
      _ ≤ ς / W / 2 ^ 20 := by gcongr
      _ ≤ _ := by linarith only [mean, hz, div_pos ς_pos W_pos]
  have s_le : X.s ≤ X.N ^ ((ω + 2) * 3) * X.s := by grw [← W_le', ← W_ge, one_pow, one_mul]
  obtain ⟨J, _, f, n, R, count, -, hf, -, reaches⟩ := not_uniform W (by omega) X a' b B _ ς ha'
    (hb.mono (by linarith only [s_le, hs])) near' (by rwa [one_div_pow])
  -- Then uniformity fails on a constant fraction of the equivalence classes.
  have power_le {e} (he : e ≤ c + 2) : W ^ e ≤ X.N ^ (c + 2) := by gcongr; omega
  have rarely_fails : ℙ[Y : X.Mat, ∃ (j : J) (g : MonomialMap F X.Col),
      ¬UniformAt (1 / X.N ^ (c + 2)) (n j) (f j) (Y * g.matrix)] ≤ 1 / 2 ^ 114 := by
    refine uniform (2002 * (X.N ^ ((ω + 2) * 3) * X.s) + 1) (by linarith only [s_le, hs]) ?_ J f n
      (count.trans (power_le (by omega))) fun j => ⟨B, hf j, few⟩
    rw [pow_succ', mul_assoc]
    generalize (X.N : ℝ) ^ ((ω + 2) * 3) * X.s = t at s_le
    nlinarith only [hs.trans s_le, W_large.trans W_le']
  refine not_lt.2 rarely_fails (reaches.pr_gt (fun Y ⟨j, fails⟩ => ⟨j, 1, fun holds => fails ?_⟩) (fun g _ Y => ?_) spread)
  · rw [MonomialMap.matrix_one, Matrix.mul_one] at holds
    refine uniformAt_mono holds (by positivity) ?_
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast power_le (Nat.le_add_right c 2))
  · simp only [MonomialMap.mul_matrix_mul]
    exact congrArg ind (propext (exists_congr fun j => (Equiv.mulLeft g).exists_congr fun _ => .rfl))

end SearchToDecision
