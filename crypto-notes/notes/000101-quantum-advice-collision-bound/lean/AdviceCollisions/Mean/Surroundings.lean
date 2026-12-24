import AdviceCollisions.Mean.Product
import AdviceCollisions.Mean.Moments
import AdviceCollisions.Mean.LargeClusters
import CollisionMemory.Model.Outputs

/-!
# The surroundings of a segment are not too large (Lemma 6.10)

The states before and after a segment have each read about `Δ d` positions. When we multiply them at the setting `θ`, the dial puts
about `(Δ d |θ|)²` pairs of these positions in a common cluster, and each pair costs a constant factor. The bound on the memory does
not enter.

We first give the two states the settings `α = β = 0`. Giving them tiny settings multiplies by a power series in shifts, and a
shifted query state is again a query state.
-/

noncomputable section
namespace AdviceCollisions
open Finset ComplexConjugate Shared.Quantum CollisionMemory CollisionMemory.Surroundings
variable {X Γ Kind L O E : Type} [Fintype X] [DecidableEq X] [LinearOrder Γ] [Fintype Kind] [Fintype L] [Fintype O] [Fintype E]
  {d D : ℕ}

/-! ## Shifts (Step 2) -/

theorem queryState_raise {G : (X → Γ) → Ket E} (state : QueryState d D G) (j : X) (y : Γ) :
    QueryState d D fun g => G (raise j y g) := by
  have pointwise (g : X → Γ) : raise j y g = fun i => if i = j then max (g i) y else g i := by
    funext i
    by_cases h : i = j <;> simp [raise, h]
  simp only [pointwise]
  exact state.substitute id fun i v => if i = j then max v y else v

variable [Fintype Γ]

variable (X Γ L O E) in
/-- The inner product of two Poisson products is a sum over four characters. These are its coefficients, for any four states with
`d` queries. -/
def fourStates (d D : ℕ) : Set (Two X Γ × Two X Γ → ℂ) :=
  {t | ∃ (G₁ G₃ : (X → Γ) → Ket (O × E)) (G₂ G₄ : (X → Γ) → Ket (L × E)),
    QueryState d D G₁ ∧ QueryState d D G₂ ∧ QueryState d D G₃ ∧ QueryState d D G₄ ∧ t = coefficient G₁ G₂ G₃ G₄}

/-- The indicator that one of the four characters is exposed at a position is the identity minus a shift, so its norm is at
most 2. -/
theorem indicators_exposed (y : Γ) {slot : Two X Γ × Two X Γ → X → Γ}
    (one_of : slot = (·.2.1) ∨ slot = (·.2.2) ∨ slot = (·.1.1) ∨ slot = (·.1.2)) :
    Indicators (fourStates X Γ L O E d D) (fun a => exposed (slot a) y) 2 := by
  intro j
  have closed : ∀ t ∈ fourStates X Γ L O E d D,
      (fun a => t a * (1 - indicator (exposed (slot a) y) j)) ∈ fourStates X Γ L O E d D := by
    rintro _ ⟨G₁, G₃, G₂, G₄, s₁, s₂, s₃, s₄, rfl⟩
    have left (z : ℂ) (ψ' : Ket (O × E)) (ψ : Ket (L × E)) : contract (z • ψ') ψ = conj z • contract ψ' ψ := by
      simpa using contract_smul z 1 ψ' ψ
    have right (z : ℂ) (ψ' : Ket (O × E)) (ψ : Ket (L × E)) : contract ψ' (z • ψ) = z • contract ψ' ψ := by
      simpa using contract_smul 1 z ψ' ψ
    rcases one_of with rfl | rfl | rfl | rfl
    on_goal 1 => refine ⟨_, _, _, _, queryState_raise s₁ j y, s₂, s₃, s₄, funext fun a => ?_⟩
    on_goal 2 => refine ⟨_, _, _, _, s₁, queryState_raise s₂ j y, s₃, s₄, funext fun a => ?_⟩
    on_goal 3 => refine ⟨_, _, _, _, s₁, s₂, queryState_raise s₃ j y, s₄, funext fun a => ?_⟩
    on_goal 4 => refine ⟨_, _, _, _, s₁, s₂, s₃, queryState_raise s₄ j y, funext fun a => ?_⟩
    all_goals
      simp only [coefficient, productHat, hatKet_raise, left, right, braket_smul_left, braket_smul_right, Complex.star_def,
        map_sub, map_one, conj_indicator]
      ring
  have shift : Multiplier (fourStates X Γ L O E d D) (fun a => 1 - indicator (exposed (slot a) y) j) 1 :=
    ⟨zero_le_one, fun ψ B _ small t ht => by simpa only [mul_assoc, one_mul] using small _ (closed t ht)⟩
  exact (((Multiplier.const (z := 1) norm_one.le).sub shift).congr fun a => sub_sub_cancel _ _).mono (by norm_num)

variable [Nonempty Γ]

/-! ## The case `α = β = 0` (Step 1) -/

/-- The term for `k` clusters that are shared by the states, where the value `y` has the weight `w y`. It takes `k` differences of
each state, and so Lemma 6.3 bounds it. -/
theorem norm_shared_le {t : Two X Γ × Two X Γ → ℂ} (ht : t ∈ fourStates X Γ L O E d D) (hd : 1 ≤ d) {w : Γ → ℂ} {R : ℝ}
    (R_nonneg : 0 ≤ R) (hw : ∀ y, ‖w y‖ ≤ R / Fintype.card Γ) (k : ℕ) :
    ‖∑ a, t a * ((∑ g, character (meet a) g) / Fintype.card (X → Γ)) * (∑ y, w y * pairingsAt y a) ^ k‖ ≤
      Real.exp 2 * (3 * R * Δ d ^ 2) ^ k := by
  obtain ⟨G₁, G₃, G₂, G₄, s₁, s₂, s₃, s₄, rfl⟩ := ht
  let average (y : Fin k → Γ) (g : X → Γ) : ℝ :=
    (sensitivity k y G₁ g ^ 2 + sensitivity k y G₂ g ^ 2 + sensitivity k y G₃ g ^ 2 + sensitivity k y G₄ g ^ 2) / 4
  calc _ = ‖∑ y : Fin k → Γ, (∏ i, w (y i)) * ((∑ g, ∑ a, coefficient G₁ G₂ G₃ G₄ a *
          ((∏ i, pairingsAt (y i) a) * character (meet a) g)) / Fintype.card (X → Γ))‖ := by
        simp only [Fintype.sum_pow, sum_div, mul_sum, sum_mul, prod_mul_distrib]
        refine congrArg _ (sum_comm.trans (sum_congr rfl fun y _ => sum_comm.trans
          (sum_congr rfl fun g _ => sum_congr rfl fun a _ => ?_)))
        ring
    _ ≤ ∑ y : Fin k → Γ, (R / Fintype.card Γ) ^ k * (unif (X → Γ)).ex fun g => 3 ^ k * average y g := by
        refine norm_sum_le_of_le _ fun y _ => norm_mul_le_of_le ?_ ?_
        · rw [norm_prod, ← Fin.prod_const]
          exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hw _
        rw [norm_div, Complex.norm_natCast, ex_unif]
        refine div_le_div_of_nonneg_right (norm_sum_le_of_le _ fun g _ => ?_) (Nat.cast_nonneg _)
        refine (norm_sum_pairings_le G₁ G₂ G₃ G₄ k y g).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact (prod_sqrt_le (sensitivity_nonneg ..) (sensitivity_nonneg ..) (sensitivity_nonneg ..) (sensitivity_nonneg ..)
          one_pos one_pos one_pos one_pos).trans_eq (by simp only [average]; ring)
    _ = (3 * R) ^ k * (unif (Fin k → Γ)).ex fun y => (unif (X → Γ)).ex fun g => average y g := by
        simp only [Law.ex_const_mul, ← mul_sum]
        rw [ex_unif (Fin k → Γ), Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow, mul_pow]
        ring
    _ ≤ (3 * R) ^ k * (Real.exp 2 * (Δ d ^ 2) ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [average, Law.ex_div_const, Law.ex_add]
        linarith [ex_sensitivity_sq_le s₁ hd k, ex_sensitivity_sq_le s₂ hd k, ex_sensitivity_sq_le s₃ hd k,
          ex_sensitivity_sq_le s₄ hd k]
    _ = _ := by rw [mul_pow (3 * R), mul_left_comm]

namespace Mixture
variable (p : Mixture Γ Kind) {c : Clusters Γ}

omit [LinearOrder Γ] [Fintype Γ] [Nonempty Γ] in
theorem mean_size_le (y : Γ) : ∑ m, p.weight m * p.size y m ≤ 5 := by
  have tangent := (sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p.size y m / 5)) (p.weight_nonneg m)).trans (p.light y)
  simp only [mul_add_one, sum_add_distrib, p.sum_weight, ← mul_div_assoc, ← sum_div] at tangent
  linarith

variable (c) in
/-- The limit `Φ₀` of the exponent, for four characters. The first term gives the mean of their product on a uniform input, and the
second counts the ways in which a cluster can pair them up. -/
def exponentAtZero (θ : ℂ) (a : Two X Γ × Two X Γ) : ℂ :=
  ∑ z, p.rate c z * (-((exposed (meet a) z.1).card : ℂ) + p.scale z * θ * conj (p.scale z * θ) * pairingsAt z.1 a)

/-- At `α = β = 0`, only the mean size of the clusters matters. -/
theorem exponentAtZero_eq (θ : ℂ) (a : Two X Γ × Two X Γ) : p.exponentAtZero c θ a =
    ∑ y, c.rate y * -((exposed (meet a) y).card : ℂ) +
      ∑ y, (c.rate y * (∑ m, p.weight m * p.size y m) * ‖θ‖ ^ 2 : ℝ) * pairingsAt y a := by
  have modulus (z : Γ × Kind) : p.scale z * θ * conj (p.scale z * θ) = (p.size z.1 z.2 * ‖θ‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_of_nonneg (p.scale_pos z).le, mul_pow, scale_sq]
  have total : ∑ m, (p.weight m : ℂ) = 1 := by exact_mod_cast p.sum_weight
  simp only [exponentAtZero, modulus, Fintype.sum_prod_type, rate, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => arg 1; rw [← mul_one (_ * _), ← total]
  push_cast
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by ring

/-- **The surroundings at `α = β = 0`.** The terms for `k` shared clusters add up to an exponential series. -/
theorem small_at_zero (rates : ∀ y, c.rate y ≤ 2 / Fintype.card Γ) (hd : 1 ≤ d) (θ : ℂ) :
    Surroundings.Small (fourStates X Γ L O E d D) (fun a => c.prior (meet a) * Complex.exp (p.exponentAtZero c θ a))
      (Real.exp 2 * Real.exp (3 * (10 * ‖θ‖ ^ 2) * Δ d ^ 2)) := by
  intro t ht
  simp only [exponentAtZero_eq, Complex.exp_add, ← mul_assoc (c.prior _ : ℂ), c.prior_mul_exp, ← mul_assoc (t _)]
  refine norm_sum_mul_exp_le (Real.exp_pos _).le (by positivity) (norm_shared_le ht hd (by positivity) fun y => ?_)
  have size_nonneg := sum_nonneg (s := univ) fun m _ => mul_nonneg (p.weight_nonneg m) (p.size_pos y m).le
  rw [Complex.norm_of_nonneg (mul_nonneg (mul_nonneg (c.rate_nonneg y) size_nonneg) (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (rates y) (p.mean_size_le y) size_nonneg ((c.rate_nonneg y).trans (rates y)))
    (sq_nonneg _)).trans_eq (by ring)

/-! ## Tiny settings (Step 4) -/

/-- **Lemma 6.10,** with other constants. -/
theorem productNorm_le (rates : ∀ y, c.rate y ≤ 2 / Fintype.card Γ) (hd : 1 ≤ d) {G' : (X → Γ) → Ket (O × E)}
    {G : (X → Γ) → Ket (L × E)} (after : QueryState d D G') (before : QueryState d D G) {β θ α : ℂ} {ε : ℝ} (ε_pos : 0 < ε)
    (hβ : ‖β‖ = ε) (hα : ‖α‖ = ε) (ε_le : ε ≤ ‖θ‖) (θ_le : ‖θ‖ ≤ 1) (tiny : ε * (10 ^ 8 * Fintype.card X ^ 2) ≤ 1) :
    p.productNorm c G' G β θ α ≤ Real.exp (3 + 15 * (Δ d * ‖θ‖) ^ 2) := by
  have each (z : Γ × Kind) := multiplier_cluster (tests := fourStates X Γ L O E d D) (indicators_exposed z.1 (.inl rfl))
    (indicators_exposed z.1 (.inr (.inl rfl))) (indicators_exposed z.1 (.inr (.inr (.inl rfl))))
    (indicators_exposed z.1 (.inr (.inr (.inr rfl)))) (p.scale_pos z) ε_pos hβ hα ε_le θ_le tiny
  -- Large clusters are rare, so `Φ - Φ₀` has norm at most 4.
  have difference := (Multiplier.sum univ fun z => (each z).const_mul (Complex.norm_of_nonneg (p.rate_nonneg c z)).le).mono
    (p.sum_rate_mul_exp_le rates)
  have bound := difference.exp.small _ _ (by positivity) (p.small_at_zero rates hd θ) _
    ⟨G', G', G, G, after, before, after, before, rfl⟩
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, (Complex.re_le_norm _).trans (le_of_eq_of_le ?_ (bound.trans_eq ?_))⟩
  · refine congrArg _ (sum_congr rfl fun a _ => congrArg _ ?_)
    dsimp only
    rw [mul_left_comm, ← Complex.exp_add, exponentAtZero, ← sum_add_distrib, productKernel]
    refine congrArg (_ * Complex.exp ·) (sum_congr rfl fun z _ => ?_)
    have union : exposed (meet a) z.1 = exposed a.2.1 z.1 ∪ exposed a.2.2 z.1 ∪ exposed a.1.1 z.1 ∪ exposed a.1.2 z.1 := by
      rw [meet, inf_comm]
      simp only [exposed_inf, union_assoc]
    rw [← mul_add, union, pairingsAt, sub_add_cancel]
  · rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)

end Mixture
end AdviceCollisions
