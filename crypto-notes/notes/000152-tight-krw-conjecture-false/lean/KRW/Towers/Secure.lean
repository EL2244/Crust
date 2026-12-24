import KRW.Towers.Basic
import KRW.Inversion.Basic

/-!
# The secure case

The conclusion of Lemma 11.5, that `Δ(u) ≥ u^(1 + γ)`, is put here in the form in which it is used, with `u = ⌈m^θ⌉`. It also
serves for Theorem 1.1, where the paper gets by with slower growth.
-/

noncomputable section

namespace KRW

open Filter Real

/-- **The secure case**: inversion in dimension `2^(m^θ)` costs more than any multiple of `m`. It is of use when `θ < 1`. -/
def Secure (M : Measure) (θ : ℝ) : Prop := ∀ K : ℝ, ∀ᶠ m : ℕ in atTop, K * m ≤ Δ M ⌈(m : ℝ) ^ θ⌉₊

theorem Secure.depth {M : Measure} {θ : ℝ} (h : Secure M θ) : Secure .depth θ :=
  fun K => (h K).mono fun _ hm => hm.trans (M.of_le_depth _)

/-- Every large `u` is `⌈m^θ⌉` for `m = ⌊u^(1/θ)⌋`. -/
theorem Secure.inversionIsDeep {M : Measure} {θ : ℝ} (secure : Secure M θ) (h0 : 0 < θ) (h1 : θ < 1) : InversionIsDeep M := by
  obtain ⟨γ, γ0, inverse⟩ : ∃ γ > (0 : ℝ), (1 + γ) * θ = 1 :=
    ⟨θ⁻¹ - 1, sub_pos.2 ((one_lt_inv₀ h0).2 h1), by rw [add_sub_cancel, inv_mul_cancel₀ h0.ne']⟩
  have root {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 + γ)) ^ θ = x := by rw [← rpow_mul hx, inverse, rpow_one]
  have grows : Tendsto (fun u : ℕ => ⌊(u : ℝ) ^ (1 + γ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  refine ⟨γ, γ0, ?_⟩
  filter_upwards [grows.eventually (secure 2), grows.eventually_ge_atTop 1, eventually_gt_atTop 1] with u deep one large
  have u1 : (1 : ℝ) < u := by exact_mod_cast large
  have pred := sub_pos.2 u1
  have below := Nat.floor_le (rpow_nonneg u.cast_nonneg (1 + γ))
  have above := Nat.lt_floor_add_one ((u : ℝ) ^ (1 + γ))
  generalize ⌊(u : ℝ) ^ (1 + γ)⌋₊ = m at deep one below above
  have gap : ((u : ℝ) - 1) ^ (1 + γ) + 1 ≤ (u : ℝ) ^ (1 + γ) := by
    rw [rpow_add pred, rpow_add (one_pos.trans u1), rpow_one, rpow_one]
    linarith only [one_le_rpow u1.le γ0.le,
      mul_le_mul_of_nonneg_left (rpow_le_rpow pred.le (sub_le_self _ zero_le_one) γ0.le) pred.le]
  have hit : ⌈(m : ℝ) ^ θ⌉₊ = u := by
    rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub large.le, Nat.cast_one]
    exact ⟨(root pred.le).ge.trans_lt (rpow_lt_rpow (rpow_nonneg pred.le _) (by linarith only [gap, above]) h0),
      (rpow_le_rpow m.cast_nonneg below h0.le).trans_eq (root u.cast_nonneg)⟩
  rw [hit] at deep
  linarith only [deep, above, Nat.one_le_cast (α := ℝ).2 one]

end KRW
