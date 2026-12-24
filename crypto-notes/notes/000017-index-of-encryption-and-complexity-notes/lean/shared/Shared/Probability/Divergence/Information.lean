import Shared.Probability.Divergence.Pinsker
import Shared.Probability.Entropy.Conditional

/-!
# Entropy and mutual information as divergences

Entropies are in bits and divergences in nats, which accounts for the factors `log 2`. Pinsker's inequality then shows
that a law of nearly full entropy is nearly uniform, and that variables with little mutual information are nearly
independent.
-/

noncomputable section

open Real Law

variable {Ω α β γ : Type*}

private theorem ex_log_mass (μ : Law α) : (μ.ex fun a => log (μ.mass a)) = -(log 2 * μ.entropy) := by
  simp only [entropy, logb, ex_neg, ex_div_const]
  rw [mul_neg, neg_neg, mul_div_cancel₀ _ (log_pos one_lt_two).ne']

private theorem log_two_mul_le {x : ℝ} (h : 0 ≤ log 2 * x) : log 2 * x ≤ x :=
  mul_le_of_le_one_left (le_of_mul_le_mul_left (by rwa [mul_zero]) (log_pos one_lt_two))
    (by linarith [log_le_sub_one_of_pos (two_pos (α := ℝ))])

/-! ## Divergence from a uniform law -/

theorem klDiv_unifOn {μ : Law α} {s : Finset α} (hs : s.Nonempty) (h : μ.support ⊆ s) :
    klDiv μ (unifOn s hs) = log 2 * (logb 2 s.card - μ.entropy) := by
  classical
  rw [klDiv_eq_sub ((support_unifOn s hs).symm ▸ h), ex_log_mass,
    μ.ex_congr_support (ψ := fun _ => -log s.card) fun a ha => by rw [mass_unifOn, ite_eq_left (h ha), one_div, log_inv],
    ex_const, mul_sub, logb, mul_div_cancel₀ _ (log_pos one_lt_two).ne']
  ring

theorem klDiv_unif [Fintype α] [Nonempty α] (μ : Law α) :
    klDiv μ (unif α) = log 2 * (logb 2 (Fintype.card α) - μ.entropy) := by
  rw [unif_eq_unifOn, klDiv_unifOn _ (Finset.subset_univ _), Finset.card_univ]

theorem statDist_unifOn_le_sqrt_deficiency {μ : Law α} {s : Finset α} (hs : s.Nonempty) (h : μ.support ⊆ s) :
    statDist μ (unifOn s hs) ≤ √((logb 2 s.card - μ.entropy) / 2) := by
  have sub : μ.support ⊆ (unifOn s hs).support := (support_unifOn s hs).symm ▸ h
  have e := klDiv_unifOn hs h
  exact le_sqrt_of_sq_le (by linarith [pinsker sub, log_two_mul_le ((klDiv_nonneg sub).trans_eq e)])

/-- A law of nearly full entropy is nearly uniform. -/
theorem statDist_unif_le_sqrt_deficiency [Fintype α] [Nonempty α] (μ : Law α) :
    statDist μ (unif α) ≤ √((logb 2 (Fintype.card α) - μ.entropy) / 2) := by
  rw [unif_eq_unifOn]
  exact statDist_unifOn_le_sqrt_deficiency _ (Finset.subset_univ _)

/-! ## Mutual information -/

/-- The mean divergence of the components from their mixture is the entropy gained by mixing. -/
theorem ex_klDiv_bind_eq_entropy_sub (μ : Law α) (f : α → Law β) :
    (μ.ex fun a => klDiv (f a) (μ.bind f)) = log 2 * ((μ.bind f).entropy - μ.ex fun a => (f a).entropy) := by
  rw [μ.ex_congr_support fun a ha => klDiv_eq_sub (support_subset_support_bind f ha), ex_sub,
    ← ex_bind μ f fun b => log ((μ.bind f).mass b), ex_log_mass]
  simp only [ex_log_mass, ex_neg, ex_const_mul]
  ring

variable (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)

/-- Mutual information is the divergence of the joint law from the product of the marginals. -/
theorem klDiv_joint_eq_mutualInfo :
    klDiv (μ.map fun ω => (X ω, Y ω)) ((μ.map X).prod (μ.map Y)) = log 2 * μ.mutualInfo X Y := by
  have split : ((μ.map fun ω => (X ω, Y ω)).ex fun w => log (((μ.map X).prod (μ.map Y)).mass w)) =
      ((μ.map X).ex fun x => log ((μ.map X).mass x)) + (μ.map Y).ex fun y => log ((μ.map Y).mass y) := by
    simp only [ex_map, ← ex_add, mass_prod]
    exact μ.ex_congr_support fun ω h => log_mul (pr_fiber_pos X h).ne' (pr_fiber_pos Y h).ne'
  rw [klDiv_eq_sub (μ.support_subset_prod_marginals X Y), split, ex_log_mass, ex_log_mass, ex_log_mass, mutualInfo_eq]
  ring

/-- Mutual information is the mean divergence of the law of `X` given `Y` from the law of `X`. -/
theorem ex_klDiv_cond_eq_mutualInfo :
    ((μ.map Y).ex fun y => klDiv ((μ.cond (Y · = y)).map X) (μ.map X)) = log 2 * μ.mutualInfo X Y := by
  have h := ex_klDiv_bind_eq_entropy_sub (μ.map Y) fun y => (μ.cond (Y · = y)).map X
  rwa [← bind_map, map_bind_cond, ← condEntropy_eq_ex] at h

/-- Any other reference law `ρ` gives a larger mean divergence, and so an upper bound on the information. -/
theorem ex_klDiv_cond_eq_mutualInfo_add {ρ : Law α} (h : (μ.map X).support ⊆ ρ.support) :
    ((μ.map Y).ex fun y => klDiv ((μ.cond (Y · = y)).map X) ρ) = log 2 * μ.mutualInfo X Y + klDiv (μ.map X) ρ := by
  rw [ex_klDiv_eq_add _ fun y _ => (support_map_mono (support_cond_subset μ (Y · = y)) X).trans h, ← bind_map,
    map_bind_cond, ex_klDiv_cond_eq_mutualInfo]

/-- Pinsker's inequality for mutual information, with the sharp constant. -/
theorem two_mul_statDist_sq_le_mutualInfo :
    2 * statDist (μ.map fun ω => (X ω, Y ω)) ((μ.map X).prod (μ.map Y)) ^ 2 ≤ log 2 * μ.mutualInfo X Y :=
  (pinsker (μ.support_subset_prod_marginals X Y)).trans_eq (klDiv_joint_eq_mutualInfo μ X Y)

private theorem nats_le_bits : log 2 * μ.mutualInfo X Y ≤ μ.mutualInfo X Y :=
  log_two_mul_le (mul_nonneg (log_pos one_lt_two).le (μ.mutualInfo_nonneg X Y))

theorem statDist_le_sqrt_mutualInfo :
    statDist (μ.map fun ω => (X ω, Y ω)) ((μ.map X).prod (μ.map Y)) ≤ √(μ.mutualInfo X Y / 2) :=
  le_sqrt_of_sq_le (by linarith [two_mul_statDist_sq_le_mutualInfo μ X Y, nats_le_bits μ X Y])

/-- On average, learning `Y` moves the law of `X` by at most `√(I(X ; Y) / 2)`. -/
theorem ex_statDist_cond_le_sqrt_mutualInfo :
    ((μ.map Y).ex fun y => statDist ((μ.cond (Y · = y)).map X) (μ.map X)) ≤ √(μ.mutualInfo X Y / 2) :=
  (ex_statDist_le_sqrt_ex_klDiv _ fun y _ => support_map_mono (support_cond_subset μ (Y · = y)) X).trans
    (sqrt_le_sqrt (by rw [ex_klDiv_cond_eq_mutualInfo]; linarith [nats_le_bits μ X Y]))

/-- Pinsker's inequality for conditional mutual information. -/
theorem ex_statDist_le_sqrt_condMutualInfo :
    ((μ.map Z).ex fun z => statDist ((μ.cond (Z · = z)).map fun ω => (X ω, Y ω))
      (((μ.cond (Z · = z)).map X).prod ((μ.cond (Z · = z)).map Y))) ≤ √(μ.condMutualInfo X Y Z / 2) := by
  rw [condMutualInfo_eq_ex, ← ex_div_const]
  exact le_sqrt_of_sq_le ((ex_sq_le _ _).trans (ex_mono _ fun z => by
    linarith [two_mul_statDist_sq_le_mutualInfo (μ.cond (Z · = z)) X Y, nats_le_bits (μ.cond (Z · = z)) X Y]))

/-- If every test `φ · y` has a small exponential moment, the one that `Y` chooses has a small mean. -/
theorem ex_le_mutualInfo_add {φ : α → β → ℝ} {c : ℝ} (h : ∀ y, (μ.ex fun ω => exp (φ (X ω) y)) ≤ exp c) :
    (μ.ex fun ω => φ (X ω) (Y ω)) ≤ log 2 * μ.mutualInfo X Y + c :=
  klDiv_joint_eq_mutualInfo μ X Y ▸ ex_le_klDiv_add (μ.support_subset_prod_marginals X Y) (φ := fun w => φ w.1 w.2)
    ((ex_prod' _ _ _).trans_le (ex_le_const _ h))
