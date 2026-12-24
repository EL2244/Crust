import CollisionMemory.Surroundings.AtZero
import CollisionMemory.Surroundings.Product

/-!
# The surroundings at tiny settings (Lemmas 6.10 and 10.7)

At tiny settings the inner products of the characters are those at the setting zero, times `exp (Φ - Φ₀)`. That factor
is a power series in the indicators of the exposed positions. Multiplying by an indicator amounts to shifting one of the
four states, and a shifted state has almost the same moments. So the bound at the setting zero carries over.
-/

noncomputable section
namespace CollisionMemory.Surroundings
open Finset Shared.Quantum ComplexConjugate
variable {X Γ L O E : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Fintype L] [Fintype O] [Fintype E]

omit [Fintype Γ] in
theorem sensitivity_raise (j : X) (z : Γ) (k : ℕ) (y : Fin k → Γ) (G : (X → Γ) → Ket E) (g : X → Γ) :
    sensitivity k y (fun g => G (raise j z g)) g = sensitivity k y G (raise j z g) := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    refine sum_congr rfl fun i _ => ?_
    have commute (g : X → Γ) : raise j z (raise i (y 0) g) = raise i (y 0) (raise j z g) := by
      by_cases h : j = i
      · simp only [raise, h, Function.update_self, Function.update_idem]
        rw [max_right_comm]
      · simp only [raise, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
        exact Function.update_comm (Ne.symm h) _ _ _
    rw [← ih]
    exact congrArg (sensitivity k _ · g) (funext fun g => by simp only [difference, commute])

variable [Nonempty Γ] {c : Clusters Γ} {Δ B s : ℝ}

/-- A shift multiplies the density of the input by at most the number of values. -/
theorem hasMoments_raise {G : (X → Γ) → Ket E} (m : c.HasMoments Δ B G) (hs : s ^ 4 = Fintype.card Γ) (j : X) (z : Γ) :
    c.HasMoments Δ (s * B) fun g => G (raise j z g) := by
  have density {φ : (X → Γ) → ℝ} (nonneg : ∀ g, 0 ≤ φ g) :
      (unif (X → Γ)).ex (fun g => φ (raise j z g)) ≤ Fintype.card Γ * (unif (X → Γ)).ex φ := by
    rw [unif_fun, Law.ex_pi_update _ j φ, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun g => ?_
    rw [← sum_eq_card_mul_ex_unif]
    exact single_le_sum (f := fun v => φ (Function.update g j v)) (fun _ _ => nonneg _) (mem_univ _)
  intro k
  rw [mul_pow, hs, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (m k) (Nat.cast_nonneg _))
  simp only [mul_sum, sensitivity_raise]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (density fun g => sq_nonneg (sensitivity k y G g)) (prod_nonneg fun _ _ => c.rate_nonneg _)

variable (X L O E c Δ) in
/-- The coefficients of any four states with bounded moments, divided by their bounds. -/
def tests : Set (Two X Γ × Two X Γ → ℂ) :=
  {t | ∃ (G₁ G₃ : (X → Γ) → Ket (O × E)) (G₂ G₄ : (X → Γ) → Ket (L × E)) (B₁ B₂ B₃ B₄ : ℝ),
    (0 < B₁ ∧ c.HasMoments Δ B₁ G₁) ∧ (0 < B₂ ∧ c.HasMoments Δ B₂ G₂) ∧ (0 < B₃ ∧ c.HasMoments Δ B₃ G₃) ∧
    (0 < B₄ ∧ c.HasMoments Δ B₄ G₄) ∧ ∀ a, t a = coefficient G₁ G₂ G₃ G₄ a / (B₁ * B₂ * B₃ * B₄ : ℝ)}

/-- The indicator of an exposed position is the identity minus a shift. -/
theorem indicators_exposed (pos : 0 < s) (hs : s ^ 4 = Fintype.card Γ) (y : Γ) {slot : Two X Γ × Two X Γ → X → Γ}
    (one_of : slot = (·.2.1) ∨ slot = (·.2.2) ∨ slot = (·.1.1) ∨ slot = (·.1.2)) :
    Indicators (tests X L O E c Δ) (fun a => exposed (slot a) y) (1 + s) := by
  intro j
  have closed : ∀ t ∈ tests X L O E c Δ,
      (fun a => t a * (1 - indicator (exposed (slot a) y) j) / s) ∈ tests X L O E c Δ := by
    rintro t ⟨G₁, G₃, G₂, G₄, B₁, B₂, B₃, B₄, m₁, m₂, m₃, m₄, eq⟩
    have shift {E : Type} [Fintype E] {G : (X → Γ) → Ket E} {B : ℝ} (m : 0 < B ∧ c.HasMoments Δ B G) :=
      And.intro (mul_pos pos m.1) (hasMoments_raise m.2 hs j y)
    rcases one_of with rfl | rfl | rfl | rfl
    on_goal 1 => refine ⟨_, _, _, _, _, _, _, _, shift m₁, m₂, m₃, m₄, fun a => ?_⟩
    on_goal 2 => refine ⟨_, _, _, _, _, _, _, _, m₁, shift m₂, m₃, m₄, fun a => ?_⟩
    on_goal 3 => refine ⟨_, _, _, _, _, _, _, _, m₁, m₂, shift m₃, m₄, fun a => ?_⟩
    on_goal 4 => refine ⟨_, _, _, _, _, _, _, _, m₁, m₂, m₃, shift m₄, fun a => ?_⟩
    all_goals
      have left (z : ℂ) (ψ' : Ket (O × E)) (ψ : Ket (L × E)) : contract (z • ψ') ψ = conj z • contract ψ' ψ := by
        simpa using contract_smul z 1 ψ' ψ
      have right (z : ℂ) (ψ' : Ket (O × E)) (ψ : Ket (L × E)) : contract ψ' (z • ψ) = z • contract ψ' ψ := by
        simpa using contract_smul 1 z ψ' ψ
      simp only [eq, coefficient, productHat, hatKet_raise, left, right, braket_smul_left, braket_smul_right,
        Complex.star_def, map_sub, map_one, conj_indicator, Complex.ofReal_mul]
      ring
  have shift : Multiplier (tests X L O E c Δ) (fun a => 1 - indicator (exposed (slot a) y) j) s := by
    refine ⟨pos.le, fun ψ d _ small t ht => ?_⟩
    have := small _ (closed t ht)
    simp only [div_mul_eq_mul_div, ← sum_div, mul_assoc] at this
    rwa [norm_div, Complex.norm_of_nonneg pos.le, div_le_iff₀' pos] at this
  exact ((Multiplier.const (z := 1) norm_one.le).sub shift).congr fun a => sub_sub_cancel _ _

variable (c) in
/-- The inner products of the Poisson products at the setting zero, with `z = |θ|²`. -/
def zeroKernel (z : ℂ) (a : Two X Γ × Two X Γ) : ℂ :=
  (∑ g, character (meet a) g) / Fintype.card (X → Γ) * Complex.exp (z * ∑ y, c.rate y * pairingsAt y a)

theorem small_zeroKernel (z : ℂ) : Small (tests X L O E c Δ) (zeroKernel c z) (Real.exp (3 * Δ ^ 2 * ‖z‖)) := by
  rintro t ⟨G₁, G₃, G₂, G₄, B₁, B₂, B₃, B₄, ⟨p₁, m₁⟩, ⟨p₂, m₂⟩, ⟨p₃, m₃⟩, ⟨p₄, m₄⟩, eq⟩
  have bound := norm_at_zero_le m₁ m₂ m₃ m₄ p₁ p₂ p₃ p₄ z
  have all : 0 < B₁ * B₂ * B₃ * B₄ := mul_pos (mul_pos (mul_pos p₁ p₂) p₃) p₄
  generalize B₁ * B₂ * B₃ * B₄ = B at all eq bound
  simp only [eq, div_mul_eq_mul_div, ← sum_div]
  rw [norm_div, Complex.norm_of_nonneg all.le, div_le_iff₀' all]
  simpa only [zeroKernel, mul_assoc] using bound

/-- The part of `Φ - Φ₀` that comes from the clusters with the value `y`. -/
def exponentChange (β θ α : ℂ) (y : Γ) (a : Two X Γ × Two X Γ) : ℂ :=
  productExponent θ (conj θ) β α (conj β) (conj α) (exposed a.2.1 y) (exposed a.2.2 y) (exposed a.1.1 y) (exposed a.1.2 y) -
    (-((exposed a.2.1 y ∪ exposed a.2.2 y ∪ exposed a.1.1 y ∪ exposed a.1.2 y).card : ℂ) + θ * conj θ * pairingsAt y a)

theorem productKernel_eq (β θ α : ℂ) (a : Two X Γ × Two X Γ) : productKernel c θ ((β, α), a.1) ((β, α), a.2) =
    Complex.exp (∑ y, c.rate y * exponentChange β θ α y a) * zeroKernel c (θ * conj θ) a := by
  have union (y : Γ) : exposed (meet a) y = exposed a.2.1 y ∪ exposed a.2.2 y ∪ exposed a.1.1 y ∪ exposed a.1.2 y := by
    rw [meet, inf_comm]
    simp only [exposed_inf, union_assoc]
  have split (p z : ℂ) (Φ m ζ : Γ → ℂ) : p * Complex.exp (∑ y, c.rate y * Φ y) =
      Complex.exp (∑ y, c.rate y * (Φ y - (m y + z * ζ y))) *
        (p * Complex.exp (∑ y, c.rate y * m y) * Complex.exp (z * ∑ y, c.rate y * ζ y)) := by
    rw [mul_assoc p, mul_left_comm (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    exact congrArg (p * Complex.exp ·) (sum_congr rfl fun y _ => by ring)
  rw [zeroKernel, ← c.prior_mul_exp]
  simp only [union, exponentChange, productKernel]
  exact split _ _ _ _ _

variable {ε : ℝ} {β θ α : ℂ}

theorem multiplier_exponentChange (ε_pos : 0 < ε) (hβ : ‖β‖ = ε) (hα : ‖α‖ = ε) (ε_le : ε ≤ ‖θ‖) (θ_le : ‖θ‖ ≤ 1)
    (tiny : ε * (10 ^ 7 * Fintype.card X ^ 2 * Fintype.card Γ ^ 2) ≤ 1) (y : Γ) :
    Multiplier (tests X L O E c Δ) (exponentChange β θ α y) 1 := by
  obtain ⟨s, one_le, hs⟩ : ∃ s : ℝ, 1 ≤ s ∧ s ^ 4 = Fintype.card Γ := by
    refine ⟨√√(Fintype.card Γ), Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)), ?_⟩
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have pos : 0 < s := one_pos.trans_le one_le
  have count : Fintype.card X * (1 + s) ^ 4 ≤ (Fintype.card X * (16 * Fintype.card Γ) : ℕ) := by
    push_cast
    rw [← hs, show 16 * s ^ 4 = (s + s) ^ 4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [pos]) (by linarith only [one_le]) 4) (Nat.cast_nonneg _)
  have small : ε * ((Fintype.card X * (16 * Fintype.card Γ) : ℕ) : ℝ) ^ 2 ≤ 1 / 20000 := by push_cast; linarith only [tiny]
  have bound := multiplier_productExponent (tests := tests X L O E c Δ)
    (indicators_exposed pos hs y (.inl rfl)) (indicators_exposed pos hs y (.inr (.inl rfl)))
    (indicators_exposed pos hs y (.inr (.inr (.inl rfl)))) (indicators_exposed pos hs y (.inr (.inr (.inr rfl))))
    (le_add_of_nonneg_right pos.le) count ε_pos ε_le θ_le small rfl (Complex.norm_conj θ) hβ hα
    ((Complex.norm_conj β).trans hβ) ((Complex.norm_conj α).trans hα)
  unfold exponentChange pairingsAt
  exact bound

/-- **The squared norm of the surroundings is at most `B⁴ exp (1 + 3 Δ² |θ|²)`,** for any amount of memory. -/
theorem norm_product_le {G' : (X → Γ) → Ket (O × E)} {G : (X → Γ) → Ket (L × E)}
    (total : ∑ y, c.rate y ≤ 1) (B_pos : 0 < B) (m' : c.HasMoments Δ B G') (m : c.HasMoments Δ B G) (ε_pos : 0 < ε)
    (hβ : ‖β‖ = ε) (hα : ‖α‖ = ε) (ε_le : ε ≤ ‖θ‖) (θ_le : ‖θ‖ ≤ 1)
    (tiny : ε * (10 ^ 7 * Fintype.card X ^ 2 * Fintype.card Γ ^ 2) ≤ 1) :
    ‖∑ a, coefficient G' G G' G a * productKernel c θ ((β, α), a.1) ((β, α), a.2)‖ ≤
      B ^ 4 * Real.exp (1 + 3 * Δ ^ 2 * ‖θ‖ ^ 2) := by
  have change : Multiplier (tests X L O E c Δ) (fun a => ∑ y, c.rate y * exponentChange β θ α y a) 1 :=
    (Multiplier.sum univ fun y => (multiplier_exponentChange ε_pos hβ hα ε_le θ_le tiny y).const_mul
      (Complex.norm_of_nonneg (c.rate_nonneg y)).le).mono (by simpa only [mul_one] using total)
  have test : (fun a => coefficient G' G G' G a / (B ^ 4 : ℝ)) ∈ tests X L O E c Δ :=
    ⟨G', G', G, G, B, B, B, B, ⟨B_pos, m'⟩, ⟨B_pos, m⟩, ⟨B_pos, m'⟩, ⟨B_pos, m⟩,
      fun _ => by rw [show B * B * B * B = B ^ 4 by ring]⟩
  have bound := change.exp.small _ _ (Real.exp_pos _).le (small_zeroKernel (θ * conj θ)) _ test
  simp only [← productKernel_eq, div_mul_eq_mul_div, ← sum_div] at bound
  rwa [norm_div, Complex.norm_of_nonneg (pow_pos B_pos 4).le, div_le_iff₀' (pow_pos B_pos 4), ← Real.exp_add, norm_mul,
    Complex.norm_conj, ← sq ‖θ‖] at bound

end CollisionMemory.Surroundings
