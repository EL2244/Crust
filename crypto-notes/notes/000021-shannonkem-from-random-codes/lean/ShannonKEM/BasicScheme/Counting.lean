import Shared.Probability.Basic
/-!
# Counting

Whatever the probability of an event, the square root of its frequency in `N` runs is accurate to about
`1 / √N`. So a distance `d` anywhere on the scale of square roots shows after about `1 / d²` runs.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Classical Finset
variable {Ω : Type} {N : ℕ}

/-- The number of runs in which the event occurs. -/
def count (E : Ω → Prop) (ω : Fin N → Ω) : ℕ := (univ.filter fun i => E (ω i)).card

/-- The threshold `θ` tells probabilities up to `a²` from those of at least `b²`. -/
def Separates (N θ : ℕ) (a b error : ℝ) : Prop :=
  ∀ {Ω : Type} (μ : Law Ω) (E : Ω → Prop),
    (√(μ.pr E) ≤ a → (μ.iid (Fin N)).pr (θ ≤ count E ·) ≤ error) ∧
    (b ≤ √(μ.pr E) → (μ.iid (Fin N)).pr (count E · < θ) ≤ error)

/-- Markov's inequality for a weight that each run multiplies by `v`, and each occurrence by `z`. -/
private theorem pr_le_weight (μ : Law Ω) (E : Ω → Prop) {z v : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v)
    {P : ℕ → Prop} (heavy : ∀ j, P j → 1 ≤ v ^ N * z ^ j) {w : ℝ}
    (one : v * (1 + μ.pr E * (z - 1)) ≤ w) : (μ.iid (Fin N)).pr (fun ω => P (count E ω)) ≤ w ^ N := by
  have product (ω : Fin N → Ω) : v ^ N * z ^ count E ω = ∏ i, v * if E (ω i) then z else 1 := by
    rw [prod_mul_distrib, ← prod_filter, prod_const, prod_const, card_univ, Fintype.card_fin, count]
  refine (Law.pr_le_ex _ (fun ω => by positivity) fun ω => heavy (count E ω)).trans ?_
  simp only [product]
  rw [Law.ex_pi_prod (fun _ : Fin N => μ) fun _ x => v * if E x then z else 1, prod_const, card_univ,
    Fintype.card_fin]
  refine pow_le_pow_left₀ (μ.ex_nonneg _ fun x => by split_ifs <;> positivity) ?_ N
  rw [Law.ex_const_mul, Law.ex_ite]
  linarith

/-- **The counting lemma.** The threshold is where the ratio of the two likelihoods passes 1. -/
theorem counting {a b : ℝ} (a0 : 0 < a) (ab : a ≤ b) (b1 : b < 1) (N : ℕ) :
    ∃ θ ≤ N, Separates N θ a b (Real.exp (-(N * (b - a) ^ 2 / 2))) := by
  have b0 : 0 < b := a0.trans_le ab
  have complement {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : ∃ y, 0 < y ∧ y ^ 2 = 1 - x ^ 2 :=
    have : 0 < 1 - x ^ 2 := by nlinarith
    ⟨_, Real.sqrt_pos.2 this, Real.sq_sqrt this.le⟩
  obtain ⟨a', a'0, ha⟩ := complement a0 (ab.trans_lt b1)
  obtain ⟨b', b'0, hb⟩ := complement b0 b1
  have ba : b' ≤ a' := by nlinarith
  -- The square root of the ratio is `v ^ N * z ^ j` if the event occurs `j` times.
  obtain ⟨z, hz⟩ : ∃ z, z = b * a' / (a * b') := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = b' / a' := ⟨_, rfl⟩
  have z1 : 1 ≤ z := hz ▸ (one_le_div (by positivity)).2 (mul_le_mul ab ba b'0.le b0.le)
  have z0 : 0 < z := by linarith
  have v0 : 0 < v := by rw [hv]; positivity
  have last : 1 ≤ v ^ N * z ^ N := by
    rw [← mul_pow, show v * z = b / a by rw [hv, hz]; field_simp]
    exact one_le_pow₀ ((one_le_div a0).2 ab)
  have passes : ∃ j, 1 ≤ v ^ N * z ^ j := ⟨N, last⟩
  have overlap : a * b + a' * b' ≤ Real.exp (-((b - a) ^ 2 / 2)) := by
    linarith [Real.add_one_le_exp (-((b - a) ^ 2 / 2)), sq_nonneg (a' - b')]
  rw [show -(N * (b - a) ^ 2 / 2) = N * -((b - a) ^ 2 / 2) by ring, Real.exp_nat_mul]
  refine ⟨Nat.find passes, Nat.find_min' passes last, fun μ E => ⟨fun rare => ?_, fun often => ?_⟩⟩
  · refine pr_le_weight μ E z0.le v0.le (P := (Nat.find passes ≤ ·)) (fun j hj =>
      (Nat.find_spec passes).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z1 hj) (by positivity))) ?_
    have extreme : v * ((1 - a ^ 2) + a ^ 2 * z) = a * b + a' * b' := by
      rw [← ha, hv, hz]; field_simp; ring
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.1 rare).2 (mul_nonneg v0.le (sub_nonneg.2 z1))]
  · refine pr_le_weight μ E (z := z⁻¹) (v := v⁻¹) (by positivity) (by positivity)
      (P := (· < Nat.find passes)) (fun j hj => ?_) ?_
    · rw [inv_pow, inv_pow, ← mul_inv, ← one_div, one_le_div (by positivity)]
      exact (not_le.1 (Nat.find_min passes hj)).le
    have extreme : v⁻¹ * ((1 - b ^ 2) + b ^ 2 * z⁻¹) = a * b + a' * b' := by
      rw [← hb, hv, hz]; field_simp; ring
    linarith [mul_le_mul_of_nonneg_left ((Real.le_sqrt b0.le (μ.pr_nonneg E)).1 often)
      (mul_nonneg (inv_pos.2 v0).le (sub_nonneg.2 (inv_le_one_of_one_le₀ z1)))]

end ShannonKEM.KEM.Basic
