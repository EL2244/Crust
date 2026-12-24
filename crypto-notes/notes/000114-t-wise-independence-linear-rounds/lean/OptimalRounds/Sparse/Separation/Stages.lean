import OptimalRounds.Sparse.Separation.IntermediateDegrees
import OptimalRounds.Sparse.Separation.Iteration
import OptimalRounds.Sparse.ThreeRounds
import OptimalRounds.Sparse.Trails
import Shared.Algebra.Codes.Volume

/-!
# In the sparse cipher, a step loses little mass and gains much entropy

Here the constants are chosen. Generic states differ in more than `m / D` words, and every large enough `D` will do.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Filter Finset Function AESIndependence
open Real (exp)

section
variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {b t d h n : ℕ} {R : Perm (State Pos b)}

theorem MEDPAtMost.pr_not_generic_le {E : Law (State Pos b → State Pos b)} {ζ count : ℝ} (medp : MEDPAtMost E ζ)
    (hζ : 0 ≤ ζ) (light : Code.ballVolume (2 ^ b) (Fintype.card Pos) d ≤ count) {x : Tuple Pos b t}
    (hx : Injective x) : (E.pr fun e => ¬Generic d (e ∘ x)) ≤ t * (t * (count * ζ)) := by
  replace light : #{δ : State Pos b | hammingNorm δ ≤ d} ≤ count := by simpa [Code.card_hammingNorm_le] using light
  have pair (j j') : (E.pr fun e => j ≠ j' ∧ hammingNorm (e (x j) + e (x j')) ≤ d) ≤ count * ζ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right light hζ)
    by_cases ne : j ≠ j'
    · exact (E.pr_mono fun e close => ⟨_, mem_filter.2 ⟨mem_univ _, close.2⟩, rfl⟩).trans
        (E.pr_exists_mem_le_card_mul _ fun δ _ => medp (x j) (x j') δ (hx.ne ne))
    · exact (E.pr_eq_zero fun _ close => ne close.1).trans_le (mul_nonneg (Nat.cast_nonneg _) hζ)
  simpa [Generic, Pairwise, hammingDist_eq_hammingNorm, ZModModule.neg_eq_self]
    using E.pr_exists_le_card_mul_const fun j => E.pr_exists_le_card_mul_const (pair j)

theorem stepGains_of_norm {ρ L G : ℝ} (floor : n + 1 ≤ L) (factor : 2 * ρ ≤ exp (-G))
    (bound : ∀ f : TupleSpace (State Pos b) t, (∀ x, 0 ≤ f x) → ∑ x, f x ≤ 1 →
      ‖step R d h f‖ ≤ 2 ^ n / √(Fintype.card (Tuple Pos b t)) + ρ * ‖f‖) :
    StepGains R t d h L G := fun f δ nonneg mass misses => by
  have pos : 0 < √(Fintype.card (Tuple Pos b t)) := Real.sqrt_pos.2 card_tuple_pos
  have scaled := mul_le_mul_of_nonneg_right (bound f nonneg mass) pos.le
  rw [add_mul, div_mul_cancel₀ _ pos.ne'] at scaled
  have low : (2 : ℝ) ^ (n + 1) ≤ exp (max L (δ - G)) :=
    (two_pow_le_exp _).trans (Real.exp_le_exp.2 (le_max_of_le_left (by exact_mod_cast floor)))
  have rest : 2 * ρ * (‖f‖ * √(Fintype.card (Tuple Pos b t))) ≤ exp (max L (δ - G)) := by
    refine (mul_le_mul factor misses (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, neg_add_eq_sub]
    exact Real.exp_le_exp.2 (le_max_right _ _)
  rw [pow_succ] at low
  unfold MissesAtMost
  linarith

end

variable {a b Γ : ℕ}

/-- **The delay occurs once.** After `O(log m)` rounds, all but an exponentially small fraction of the keys keep every
two states different in a constant fraction of their words. -/
theorem mostly_generic (ha : 4 ≤ a) (hb : 3 ≤ b) (hΓ : 0 < Γ) :
    ∃ (θ : ℝ) (C : ℕ), 0 < θ ∧ θ < 1 ∧ ∀ᶠ D in atTop, ForLarge fun m t => ∀ σ : Design m a b,
      σ.graph.LocalSparsity Γ → BothWays σ.round fun R => MostlyGeneric R t (m / D) (C * Nat.log 2 m) (θ ^ m) := by
  obtain ⟨z, C, z_pos, z_lt, trails⟩ := medp_and_melp ha hb hΓ
  obtain ⟨w, one_lt, small⟩ := exists_pow_mul_lt_one z_pos z_lt (k := a + 3) (by omega)
  have w_pos : 0 < w := one_pos.trans one_lt
  obtain ⟨x, x_pos, x_le, near⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ 1 + 2 ^ b * x ≤ w :=
    ⟨min 1 ((w - 1) / 2 ^ b), lt_min one_pos (div_pos (sub_pos.2 one_lt) (by positivity)), min_le_left _ _,
      le_sub_iff_add_le'.1 ((le_div_iff₀' (by positivity)).1 (min_le_right _ _))⟩
  refine ⟨_, C, by positivity, small, ?_⟩
  filter_upwards [eventually_pow_div_le one_lt (inv_pos.2 x_pos).le] with D few
  refine ⟨w, one_lt, trails.mono fun m trails t _ ht σ sparse => ?_⟩
  have light : (Code.ballVolume (2 ^ b) (Fintype.card (Fin m × Fin a)) (m / D) : ℝ) ≤ w ^ (m * a) * w ^ m := by
    refine ((le_div_iff₀ (by positivity)).2 (Code.ballVolume_mul_pow_le _ _ _ x_pos.le x_le)).trans ?_
    rw [div_eq_mul_inv, ← inv_pow, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    grw [Nat.sub_le, Nat.cast_pow, Nat.cast_ofNat, near, few m]
  have generic (R : Perm (State (Fin m × Fin a) b)) (medp : ∀ r ≥ C * Nat.log 2 m, MEDPAtMost (iterated R r) (z ^ m)) :
      MostlyGeneric R t (m / D) (C * Nat.log 2 m) ((w ^ (a + 3) * z) ^ m) := fun x hx r late =>
    calc _ ≤ _ := (medp r late).pr_not_generic_le (pow_nonneg z_pos.le m) light hx
      _ ≤ w ^ m * (w ^ m * (w ^ (m * a) * w ^ m * z ^ m)) := by clear light; gcongr ?_ * (?_ * _)
      _ = (w ^ (a + 3) * z) ^ m := by ring
  exact ⟨generic _ fun r late => (trails σ sparse r late).forward.1,
    generic _ fun r late => (trails σ sparse r late).backward.1⟩

/-- **Lemma 13.9**, with its constants. -/
theorem steps_gain (ha : 4 ≤ a) (hb : 3 ≤ b) (hΓ : 0 < Γ) (Δ₀ : ℕ) :
    ∃ Δ ≥ 2, ∀ᶠ D in atTop, ∀ κ, ∃ γ > 0, ∃ h₀, ForLarge fun m t => ∀ σ : Design m a b,
      σ.graph.LocalSparsity Γ → σ.graph.MultiscaleSparsity Δ₀ → σ.graph.EdgeExpansion (a ^ 3 * D) κ →
      BothWays σ.round fun R => ∀ h ≥ h₀, Δ ^ h * Δ ^ h ≤ m →
        StepGains R t (m / D) h (a * b * (m + t * m / (Δ : ℕ) ^ h)) (γ * gain m Δ h) := by
  obtain ⟨p, c, p_pos, p_lt, c_pos, light⟩ := light_masks_decay ha hb hΓ
  obtain ⟨Δ, hΔ, γ₀, γ₀_pos, intermediate⟩ := intermediate_degrees (a := a) p_pos p_lt c_pos (by omega) b Δ₀
  refine ⟨Δ, hΔ, ?_⟩
  filter_upwards [intermediate, eventually_gt_atTop 0,
    eventually_pow_div_le (w := 7 / 6) (c := 2 ^ b) (by norm_num) (by positivity)] with D intermediate D_pos few κ
  obtain ⟨τ, τ_pos, τ_lt, slow⟩ := three_rounds ha hb D_pos Γ κ one_lt_two
  obtain ⟨γ, γ_pos, γ_lt⟩ :=
    _root_.exists_between (lt_min γ₀_pos (lt_min (sub_pos.2 τ_lt) (by norm_num : (0 : ℝ) < 1 / 3)))
  simp only [lt_min_iff] at γ_lt
  obtain ⟨h₀, late⟩ := exists_nat_ge (28 / γ)
  refine ⟨γ / 2, by positivity, h₀, 8 / 7, by norm_num, ?_⟩
  filter_upwards [slow, eventually_gt_atTop 0] with m slow m_pos t _ ht σ sparse multiscale expands
  replace slow := slow σ sparse expands t (by
    exact_mod_cast ht.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (8 / 7 : ℝ) ≤ 2) m))
  suffices main : ∀ (H : ColumnGraph (Fin m × Fin a) m a) (R : Perm (State _ b)), Columnwise H R →
      H.MultiscaleSparsity Δ₀ → BothWays R (LightMasksDecay · m p c) →
      ThreeRoundsLeaveSlow R⁻¹ t (m / D) (2 ^ m) (τ ^ m) → ∀ h ≥ h₀, Δ ^ h * Δ ^ h ≤ m →
        StepGains R t (m / D) h (a * b * (m + t * m / (Δ : ℕ) ^ h)) (γ / 2 * gain m Δ h) from
    ⟨main _ _ σ.columnwise multiscale (light m σ sparse) slow.backward,
      main _ _ σ.columnwise.inv multiscale.reverse (light m σ sparse).inv slow.forward⟩
  intro H R hR multiscale light slow h ge room
  have half : ((1 / 3 : ℝ) ^ m) ^ 2 ≤ 1 / 2 := by
    rw [pow_right_comm]
    exact (pow_le_of_le_one (by norm_num) (by norm_num) m_pos.ne').trans (by norm_num)
  have rare : (t * (2 ^ b) ^ (m / D) : ℝ) ^ 2 ≤ ((1 / 3) ^ m) ^ 2 * 2 ^ Fintype.card (Fin m × Fin a) :=
    calc (t * (2 ^ b) ^ (m / D) : ℝ) ^ 2 ≤ ((8 / 7) ^ m * (7 / 6) ^ m) ^ 2 := by gcongr (?_ * ?_) ^ 2; exact few m
      _ = ((1 / 3) ^ m) ^ 2 * (2 ^ 4) ^ m := by
        rw [← mul_pow, pow_right_comm _ m, pow_right_comm _ m, ← mul_pow]; norm_num
      _ ≤ _ := by rw [H.card_pos, pow_mul]; gcongr; exact one_le_two
  refine stepGains_of_norm (n := Fintype.card (Fin m × Fin a) + b * (m / Δ ^ h) * t) ?_ ?_
    fun f nonneg mass => norm_step_le nonneg mass (by positivity) ?_ (intermediate m H R hR multiscale light h room t f)
      slow (by positivity) (by positivity) hb (by positivity) half rare
  · have count : a * m + b * (m / Δ ^ h) * t + 1 ≤ a * b * (m + t * (m / Δ ^ h)) := by
      generalize m / Δ ^ h = s
      linarith only [Nat.mul_le_mul_left (a * m) hb, Nat.mul_le_mul_right (b * s * t) (by omega : 1 ≤ a),
        Nat.mul_pos (by omega : 0 < a) m_pos]
    calc _ ≤ (a * b * (m + t * (m / Δ ^ h : ℕ)) : ℝ) := by rw [H.card_pos]; exact_mod_cast count
      _ ≤ _ := by rw [mul_div_assoc, ← Nat.cast_pow]; gcongr; exact Nat.cast_div_le
  · -- Each error term is at most `exp (-γ gain)`, and the gain is large enough to absorb their number.
    have gain_ge := le_gain hΔ room
    have gain_le : gain m Δ h ≤ m := by simpa [gain] using gain_anti (m := m) hΔ h.zero_le
    have gain_nonneg := (Nat.cast_nonneg h).trans gain_ge
    have decays {θ : ℝ} (nonneg : 0 ≤ θ) (le : θ ≤ -γ + 1) : θ ^ m ≤ exp (-(γ * gain m Δ h)) := by
      refine (pow_le_pow_left₀ nonneg (le.trans (Real.add_one_le_exp _)) m).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith only [gain_le, γ_pos]
    have first : exp (-(γ₀ * gain m Δ h)) ≤ exp (-(γ * gain m Δ h)) :=
      Real.exp_le_exp.2 (by nlinarith only [gain_nonneg, γ_lt.1])
    have second := decays (θ := 1 / 3) (by norm_num) (by linarith [γ_lt.2.2])
    have third := decays (θ := 1 / 3 * 2) (by norm_num) (by linarith [γ_lt.2.2])
    have fourth := decays τ_pos.le (by linarith [γ_lt.2.1])
    have absorbs : 14 ≤ exp (γ / 2 * gain m Δ h) := by
      linarith [Real.add_one_le_exp (γ / 2 * gain m Δ h),
        (div_le_iff₀ γ_pos).1 (late.trans ((Nat.cast_le.2 ge).trans gain_ge))]
    rw [mul_pow] at third
    calc _ ≤ 14 * exp (-(γ * gain m Δ h)) := by linarith only [first, second, third, fourth]
      _ ≤ exp (γ / 2 * gain m Δ h) * exp (-(γ * gain m Δ h)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · rw [div_pow, Real.sq_sqrt card_tuple_pos.le, div_mul_cancel₀ _ card_tuple_pos.ne']
    exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero

end OptimalRounds.Sparse
