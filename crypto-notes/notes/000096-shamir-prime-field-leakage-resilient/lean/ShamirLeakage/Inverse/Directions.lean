import ShamirLeakage.Background.Differencing
import ShamirLeakage.Relations.Basic

/-!
# Removing parties by taking derivatives (Section 16.3)

A direction is a random sharing that gives the share `0` to each of `k / 8` chosen parties. The Cauchy–Schwarz
inequality removes those parties, and replaces each other function by its derivative in a random direction. The entries
of a direction are independent, `7 k / 8` at a time.
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {I U : Finset (ZMod p)} {Z h : (ZMod p)[X]} {d k : ℕ}

/-- A random direction: a uniform multiple of `Z`, the polynomial that vanishes at the removed parties. -/
def directions (Z : (ZMod p)[X]) (k : ℕ) : Law (ZMod p)[X] := randomMultiple Z (k - k / 8)

/-- The multiplicative derivatives of the parties' functions in the direction `h`. -/
def derivatives (ψ : ZMod p → ZMod p → ℂ) (h : (ZMod p)[X]) (z x : ZMod p) : ℂ := ψ z (x + h.eval z) * conj (ψ z x)

theorem norm_shift_mul_conj_le {u : ZMod p → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1) (y x : ZMod p) :
    ‖u (x + y) * conj (u x)‖ ≤ 1 := by
  simpa using mul_le_one₀ (hu (x + y)) (norm_nonneg _) (hu x)

theorem norm_derivatives_le {ψ : ZMod p → ZMod p → ℂ} (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) (h : (ZMod p)[X]) (z x : ZMod p) :
    ‖derivatives ψ h z x‖ ≤ 1 := norm_shift_mul_conj_le (hψ z) _ x

theorem norm_productMean_le_one {ψ : ZMod p → ZMod p → ℂ} (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) : ‖productMean I k ψ‖ ≤ 1 := by
  rw [productMean_eq_mean]
  exact norm_mean_le_const fun _ => norm_prod_le_one fun z => hψ z _

/-- **Inequality (16.4).** The parties of `U` are removed, and the quantity that we track is squared. -/
theorem sq_le_mean_derivatives (hU : U ⊆ I) (size : #U = k / 8) {ψ : ZMod p → ZMod p → ℂ} (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) :
    ‖productMean I k ψ‖ ^ 2 ≤ ‖𝔼 h ∼ directions (vanishing U) k, productMean (I \ U) k (derivatives ψ h)‖ := by
  have := sq_le_mean_differences (q := vanishing U) (s := k - k / 8) (k := k) (by rw [natDegree_vanishing]; omega)
    (b := fun f => ∏ z ∈ U, ψ z (f.eval z)) (fun f => norm_prod_le_one fun z => hψ z _)
    (fun f _ w hw => prod_congr rfl fun z hz => by
      obtain ⟨g, rfl⟩ := dvd_of_mem_randomMultiple hw
      simp [eval_vanishing_eq_zero.2 hz])
    fun f => ∏ z ∈ I \ U, ψ z (f.eval z)
  simp only [mul_comm (∏ z ∈ U, _), prod_sdiff hU] at this
  simpa only [directions, productMean_eq_mean, derivatives, map_prod, eval_add, prod_mul_distrib] using this

/-- An event that at most one field element satisfies is rare. -/
theorem pr_le_inv_of_unique {E : ZMod p → Prop} (unique : ∀ y y', E y → E y' → y = y') :
    (unif (ZMod p)).pr E ≤ (p : ℝ)⁻¹ := by
  classical
  rw [pr_unif, ZMod.card, ← one_div]
  gcongr
  exact Nat.cast_le_one.2 (card_le_one.2 fun y hy y' hy' => unique y y' (mem_filter.1 hy).2 (mem_filter.1 hy').2)

/-- The setting after the removal: `I` is the set of remaining parties, and `Z` vanishes just at the removed ones. -/
structure Setting (I : Finset (ZMod p)) (Z : (ZMod p)[X]) (d k : ℕ) : Prop extends IsConfiguration I d k where
  ne_zero : Z ≠ 0
  natDegree_eq : Z.natDegree = k / 8
  eval_ne : ∀ z ∈ I, Z.eval z ≠ 0
  large : 1000 * (d + 1) ≤ k

/-- The paper's `ε_* k`: the number of parties that one step of the argument may give up. -/
def spare (d k : ℕ) : ℕ := k / (1000 * (d + 1))

theorem mul_spare_le (d k : ℕ) : 1000 * (d * spare d k + spare d k) ≤ k := by
  have := Nat.mul_div_le k (1000 * (d + 1))
  unfold spare
  linarith

/-- Few parties can each cost a factor `2 ^ (-1000 (d + 1) (E + 1))`, if together they cost at most `2 ^ (-E k)`. -/
theorem le_spare {E m : ℕ} (h : 1000 * (d + 1) * (E + 1) * m ≤ E * k) : m ≤ spare d k :=
  (Nat.le_div_iff_mul_le (by positivity)).2 (Nat.le_of_mul_le_mul_left (c := E + 1) (by nlinarith) E.succ_pos)

namespace Setting

variable (setting : Setting I Z d k)
include setting

theorem mem_degreeLT (hh : h ∈ (directions Z k).support) : h ∈ degreeLT (ZMod p) k :=
  mem_degreeLT_of_mem_randomMultiple hh (by rw [setting.natDegree_eq]; omega)

theorem mem_directions : h ∈ (directions Z k).support ↔ Z ∣ h ∧ h ∈ degreeLT (ZMod p) k := by
  refine ⟨fun hh => ⟨dvd_of_mem_randomMultiple hh, setting.mem_degreeLT hh⟩, ?_⟩
  rintro ⟨⟨g, rfl⟩, low⟩
  refine Law.mem_support_map.2 ⟨g, mem_support_randomPoly.2 ?_, rfl⟩
  obtain rfl | ne := eq_or_ne g 0
  · exact Submodule.zero_mem _
  have := natDegree_lt_of_mem_degreeLT low (mul_ne_zero setting.ne_zero ne)
  rw [natDegree_mul setting.ne_zero ne, setting.natDegree_eq] at this
  exact mem_degreeLT_of_natDegree_lt (by omega)

theorem cast_ne_zero {j : ℕ} (hj : j ≤ d) : (j + 1 : ZMod p) ≠ 0 := by
  have := setting.large
  have := setting.lt_prime
  exact natCast_succ_ne_zero (by omega)

theorem pr_forall_le {T : Finset (ZMod p)} (hT : T ⊆ I) (few : #T ≤ k / 2) {A : ZMod p → ZMod p → Prop} {δ : ℝ}
    (rare : ∀ z ∈ T, (unif (ZMod p)).pr (A z) ≤ δ) :
    (directions Z k).pr (fun h => ∀ z ∈ T, A z (h.eval z)) ≤ δ ^ #T := by
  rw [directions, pr_forall_values (by omega) fun z hz => setting.eval_ne z (hT hz), ← prod_const]
  exact prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) rare

/-- **Fact (16.5).** A dense set of directions has a dense set of entries at almost every party. -/
theorem card_thin_le {G : (ZMod p)[X] → Prop} {E : ℕ} (dense : 2⁻¹ ^ (E * k) ≤ (directions Z k).pr G) :
    #{z ∈ I | (unif (ZMod p)).pr (fun y => ∃ h, G h ∧ h.eval z = y) < 2⁻¹ ^ (1000 * (d + 1) * (E + 1))} ≤
      spare d k := by
  by_contra! many
  obtain ⟨T, thin, size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have := mul_spare_le d k
  have := setting.large
  have sparse := setting.pr_forall_le (thin.trans (filter_subset _ _)) (by omega)
    fun z hz => (mem_filter.1 (thin hz)).2.le
  rw [← pow_mul] at sparse
  have := le_spare (half_pow_le_iff.1 (dense.trans ((Law.pr_mono _ fun h hh _ _ => ⟨h, hh, rfl⟩).trans sparse)))
  omega

end Setting

end ShamirLeakage.Inverse
