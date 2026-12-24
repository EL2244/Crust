import CoinFlipping.LongMessages.Grid
import CoinFlipping.ManyValues.LowDegree
import CoinFlipping.ManyValues.SmallSets
import CoinFlipping.Statements
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.Chebyshev

/-!
# Forcing one of many values (Theorem 10.1)

Some value has probability at least `1 / M`. The players join the coalition at random times, and we show that the time
at which it can force this value is concentrated, hence early. The proof has the paper's four steps.

1. Fix the messages of a set `H` so that the function becomes stable (`exists_stable`).
2. Then no small set gains much by joining at once (`Stable.condEx_gain_le`).
3. The gains of single players have a small sum (`sum_gain_le`).
4. By Lemma 10.2 the variance is small (`sharp_threshold`).

Unlike the paper, we first pass to a finite grid and let time be discrete, so that all distributions are finite.
-/

noncomputable section

namespace CoinFlipping

open EfronStein Finset Real

namespace Joining

/-! ## Step 4: concentration -/

/-- The one-sided Chebyshev inequality, at half the mean. -/
theorem pr_le_half_mean {Ω : Type} (μ : Law Ω) {g : Ω → ℝ} (pos : 0 < μ.ex g) :
    (μ.pr fun y => g y ≤ μ.ex g / 2) ≤ 4 * μ.variance g / μ.ex fun y => g y ^ 2 := by
  have cantelli := Law.cantelli (μ := μ) (X := fun y => -g y) (half_pos pos)
  rw [show (μ.variance fun y => -g y) = μ.variance g by simp [Law.variance_eq, Law.ex_neg], Law.ex_neg] at cantelli
  refine (μ.pr_mono fun y hy => by linarith).trans (cantelli.trans ?_)
  have V0 := μ.variance_nonneg g
  rw [← eq_sub_iff_add_eq.1 (μ.variance_eq g), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [sq_nonneg (μ.variance g)]

variable {n L : ℕ} {α V : Type} {β η : ℝ}

/-- **Step 4.** If a value has probability `1 / M`, and fixing fewer than `s` players leaves the mean gain of every
player below `γ = (3ˢ s M)⁻²`, then the value can almost always be forced early. -/
theorem sharp_threshold {ν : Law α} {τ : Law ℕ} {f : (Fin n → α) → V} {b : V} {ρ δ K M : ℝ} {s : ℕ} (ρ0 : 0 ≤ ρ)
    (ρ1 : ρ ≤ 1) (δ0 : 0 < δ) (M0 : 0 < M) (s0 : 0 < s) (rate : 1 - ρ ≤ K * δ) (hτ : ∀ t < L, δ ≤ τ.mass t)
    (fine : n * δ ≤ 1 / M / 4) (common : 1 / M ≤ ((ν.prod τ).iid (Fin n)).pr fun y => f (fun i => (y i).1) = b)
    (small : ∀ i J, #J < s → ∀ y, condEx (fun _ => ν.prod τ) (gain ρ L f b {i}) J y ≤ (1 / (3 ^ s * s * M)) ^ 2) :
    (((ν.prod τ).iid (Fin n)).pr fun y => earliness ρ L f b y ≤ 1 / M / 2) ≤ 12 * K / s := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have K0 : 0 ≤ K := le_of_mul_le_mul_right (by linarith) δ0
  have variance := variance_le_of_small_effects (g := earliness ρ L f b) (h := fun i => gain ρ L f b {i})
    (fun i y a => by
      simp only [gain, add_sub_cancel]
      exact congrArg (ρ ^ ·) (forcingTime_joinAt_congr fun j hj => Function.update_of_ne (by simpa using hj) _ _))
    (fun _ _ => gain_nonneg ρ0 ρ1) (fun _ _ => gain_le_one ρ0 ρ1) fun i J hJ => small i J (Nat.lt_succ_of_le hJ)
  have gains := sum_gain_le (f := f) (b := b) ρ0 ρ1 δ0 rate ν hτ
  have squares := sum_gain_sq_le (f := f) (b := b) ρ0 ρ1 δ0 rate ν hτ
  -- If `f` has the value `b` to begin with, then `g = 1`.
  have moment (j : ℕ) : 1 / M ≤ ((ν.prod τ).iid (Fin n)).ex fun y => earliness ρ L f b y ^ j :=
    common.trans <| Law.pr_le_ex _ (fun _ => pow_nonneg (pow_nonneg ρ0 _) j) fun y hy => by
      rw [earliness, Nat.le_zero.1 (forcingTime_le_iff.2 (.inr (canForce_of_eq hy))), pow_zero, one_pow]
  have first := moment 1
  have second := moment 2
  simp only [pow_one] at first
  rw [sqrt_sq (by positivity), ← Law.iid] at variance
  generalize (ν.prod τ).iid (Fin n) = μ at *
  have one : μ.ex (earliness ρ L f b) ≤ 1 := μ.ex_le_const fun _ => pow_le_one₀ ρ0 ρ1
  have pos := one_div_pos.2 M0
  refine (μ.pr_mono fun y hy => by linarith).trans ((pr_le_half_mean μ (pos.trans_le first)).trans ?_)
  generalize (μ.ex fun y => earliness ρ L f b y ^ 2) = E at *
  rw [div_le_iff₀ (pos.trans_le second)]
  push_cast at variance ⊢
  calc _ ≤ 4 * (3 ^ k * (1 / (3 ^ (k + 1) * (k + 1) * M)) * (K * (3 / 2)) + 2 * K * (5 / 4 * E) / (k + 1)) := by
        refine mul_le_mul_of_nonneg_left (variance.trans ?_) four_pos.le
        gcongr
        · exact gains.trans (mul_le_mul_of_nonneg_left (by linarith) K0)
        · exact squares.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    _ = K / (k + 1) * (2 * (1 / M) + 10 * E) := by rw [pow_succ]; field_simp; ring
    _ ≤ K / (k + 1) * (2 * E + 10 * E) := by gcongr
    _ = _ := by ring

/-! ## The times -/

/-- The time at which a player joins. With probability `β` it joins before the horizon `L`: in half of these cases at
once, and otherwise at a uniform time. -/
def clock (β : ℝ) (L : ℕ) [NeZero L] : Law ℕ := (coin β).bind fun joins =>
  if joins then (unif Bool).bind fun atOnce => if atOnce then .pure 0 else law fun t : Fin L => t.1 else .pure L

section

variable [NeZero L] (β0 : 0 ≤ β) (β1 : β ≤ 1)
include β0 β1

theorem mass_clock {t : ℕ} (ht : t < L) : (clock β L).mass t = (if 0 = t then β / 2 else 0) + β / 2 / L := by
  have uniform : (law fun t : Fin L => t.1).mass t = 1 / L :=
    (Law.mass_map_of_injective _ Fin.val_injective ⟨t, ht⟩).trans (by rw [mass_unif, Fintype.card_fin])
  simp only [clock, Law.mass_bind, ex_coin β0 β1, ex_unif_bool, Bool.false_eq_true, ite_true, ite_false, Law.mass_pure,
    uniform, ite_eq_right ht.ne']
  split_ifs <;> ring

/-- The players who join before the horizon form a `β`-random set, which is independent of the messages. -/
theorem pr_clock (ν : Law α) (E : Finset (Fin n) → (Fin n → α) → Prop) :
    (((ν.prod (clock β L)).iid (Fin n)).pr fun y => E {i | (y i).2 < L} fun i => (y i).1) =
      (randomSubset (Fin n) β).ex fun R => (ν.iid (Fin n)).pr (E R) := by
  have joins : coin β = (clock β L).map fun t => decide (t < L) :=
    Law.ext' fun φ => by simp [clock, ex_coin β0 β1, ex_unif_bool, ex_law, Nat.pos_of_neZero L]
  rw [randomSubset, joins, Law.iid, Law.iid, Law.pi_map, Law.pi_prod, Law.pr_map, Law.pr_prod']
  simp

end

/-! ## The theorem -/

/-- The size of the chosen set: `(s M)³ (18 / β)ˢ ≤ (40 / β)ˢ`. -/
theorem cube_le {M : ℝ} {s : ℕ} (M0 : 0 < M) (hs : 24 * log (2 * M) ≤ s) : (s * M) ^ 3 ≤ (20 / 9) ^ s := by
  have hM : 2 * M ≤ exp (s / 24) := (log_le_iff_le_exp (by positivity)).1 (by linarith)
  have half : (s : ℝ) / 2 ≤ exp (s / 5) := calc
    _ = 5 / 2 * ((s : ℝ) / 5 - 1 + 1) := by ring
    _ ≤ exp 1 * exp (s / 5 - 1) := mul_le_mul (by numerical) (add_one_le_exp _) (by simp; positivity) (exp_pos 1).le
    _ = _ := by rw [← exp_add, add_sub_cancel]
  calc _ = (s / 2 * (2 * M)) ^ 3 := by ring
    _ ≤ (exp (s / 5) * exp (s / 24)) ^ 3 := by gcongr
    _ = exp (29 / 40) ^ s := by rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (by numerical) s

/-- Theorem 10.1 for finitely many messages. -/
theorem force_one_of_many [Finite α] [Nonempty α] {M : ℕ} (β0 : 0 < β) (β1 : β ≤ 1) (η0 : 0 < η) (η1 : η ≤ 1) (ν : Law α)
    (f : (Fin n → α) → Fin M) {s : ℕ} (hs : 24 * log (2 * M) / (β * η) ≤ s) :
    ∃ (b : Fin M) (H : Finset (Fin n)), #H ≤ (40 / β) ^ s ∧
      1 - η ≤ (randomSubset (Fin n) β).ex fun R => (ν.iid (Fin n)).pr (CanForce (H ∪ R) f b) := by
  have : Nonempty (Fin M) := Nonempty.map f inferInstance
  have M1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 this.some.pos
  have M0 := one_pos.trans_le M1
  have log0 : 0 < log (2 * M) := log_pos (by linarith)
  have s0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
  rw [div_le_iff₀ (by positivity)] at hs
  -- Take `L` times, with `ρ ^ L = 1 / (2M)`. The paper's `p` is `β / 2`.
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * M * n * β)
  have L0 : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
  have : NeZero L := ⟨(Nat.cast_pos.1 L0).ne'⟩
  obtain ⟨ρ, ρ0, ρ1, rate, horizon⟩ :
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1 - ρ ≤ log (2 * M) / (β / 2) * (β / 2 / L) ∧ ρ ^ L = 1 / M / 2 := by
    refine ⟨exp (-(log (2 * M) / L)), (exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), ?_, ?_⟩
    · rw [div_mul_div_cancel₀ (by positivity)]
      linarith [add_one_le_exp (-(log (2 * M) / L))]
    · rw [← exp_nat_mul, mul_neg, mul_div_cancel₀ _ L0.ne', exp_neg, exp_log (by positivity)]
      field_simp
  have at_once : β / 2 ≤ (ν.prod (clock β L)).pr (·.2 = 0) := by
    rw [← Law.mass_map, Law.prod_map_snd, mass_clock β0.le β1 (Nat.cast_pos.1 L0), ite_eq_left rfl]
    exact le_add_of_nonneg_right (by positivity)
  -- Make the function stable, and choose its most common value.
  have ξ0 : 0 < (1 / (3 ^ s * s * M)) ^ 2 * (β / 2) ^ s / s := by positivity
  obtain ⟨H, z, few, stable⟩ := exists_stable ρ0 ρ1 ξ0 (ν.prod (clock β L)) L f
  obtain ⟨b, -, common⟩ := exists_le_of_sum_le (f := fun _ : Fin M => (1 / M : ℝ)) univ_nonempty <| le_of_eq <|
    Eq.trans (by simp [M0.ne'])
      (((ν.prod (clock β L)).iid (Fin n)).map fun y => fixMessages H z f fun i => (y i).1).sum_mass.symm
  refine ⟨b, H, few.trans ?_, ?_⟩
  · calc _ = (s * M : ℝ) ^ 3 * (3 * 3 / (β / 2)) ^ s := by
          rw [Fintype.card_fin, div_pow (3 * 3), mul_pow 3 3]; field_simp
      _ ≤ (20 / 9) ^ s * (3 * 3 / (β / 2)) ^ s := by
          gcongr
          exact cube_le M0 (hs.trans (mul_le_of_le_one_right s0.le (mul_le_one₀ β1 η0.le η1)))
      _ = _ := by rw [← mul_pow]; congr 1; field_simp; norm_num
  have rare := sharp_threshold (s := s) ρ0 ρ1 (by positivity) M0 (Nat.cast_pos.1 s0) rate
    (fun t ht => (le_add_of_nonneg_left (by split_ifs <;> positivity)).trans (mass_clock β0.le β1 ht).ge)
    (by rw [← mul_div_assoc, div_div 1, div_le_div_iff₀ L0 (by positivity)]; linarith) common
    fun i J hJ y => (stable.condEx_gain_singleton_le ρ0 ρ1 ξ0.le (half_pos β0) at_once i hJ y).trans_eq (by field_simp)
  have error : 12 * (log (2 * M) / (β / 2)) / s ≤ η := by
    rw [div_le_iff₀ s0, ← mul_div_assoc, div_le_iff₀ (half_pos β0)]
    linarith
  -- Outside the rare event, the value is forced before the horizon.
  rw [← pr_clock (L := L) β0.le β1 ν fun R => CanForce (H ∪ R) f b]
  refine (sub_le_sub_left (rare.trans error) 1).trans ((Law.pr_not _ _).ge.trans (Law.pr_mono _ fun y hy => ?_))
  have early : forcingTime L (fixMessages H z f) b y < L :=
    not_le.1 fun late => hy (horizon ▸ pow_le_pow_of_le_one ρ0 ρ1 late)
  exact canForce_of_fixMessages <| ((forcingTime_le_iff.1 le_rfl).resolve_left (not_le.2 early)).mono fun i hi =>
    mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.trans_lt early⟩

end Joining

/-- **Theorem 10.1.** -/
theorem manyValues : ManyValues := by
  intro n M β η β0 β1 η0 η1 X _ μ _ f hf
  refine random_coalition_of_grids μ f (fun b => hf (.singleton b)) fun m g => ?_
  rw [unif_fun]
  exact Joining.force_one_of_many β0 β1 η0 η1 _ g (Nat.le_ceil _)

end CoinFlipping
