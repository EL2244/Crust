import Shared.Probability.Entropy.Definitions
import Shared.Probability.Bernoulli
import Shared.LinearAlgebra.Logb

/-!
# Shannon entropy

Everything follows from Gibbs' inequality, and from the fact that the entropy of a random variable depends only on
how it partitions the sample space.
-/

noncomputable section

open Real

namespace Law

variable {Ω α β γ ι : Type*}

/-! ## The entropy of a law -/

theorem entropy_eq_sum_support (μ : Law α) : μ.entropy = -∑ a ∈ μ.support, μ.mass a * logb 2 (μ.mass a) := by
  rw [entropy, ex_neg, ex_eq_sum_support]
theorem entropy_eq_sum [Fintype α] (μ : Law α) : μ.entropy = -∑ a, μ.mass a * logb 2 (μ.mass a) := by
  rw [entropy, ex_neg, ex_eq_sum_mass]
/-- Entropy in nats. -/
theorem entropy_mul_log_two (μ : Law α) : μ.entropy * log 2 = μ.ex fun a => -log (μ.mass a) := by
  simp only [entropy, ← ex_mul_const, neg_mul, logb_mul_log one_lt_two]
/-- Entropy in terms of Mathlib's `Real.negMulLog`. -/
theorem entropy_eq_sum_negMulLog (μ : Law α) : μ.entropy = (∑ a ∈ μ.support, negMulLog (μ.mass a)) / log 2 := by
  simp only [entropy, ex_eq_sum_support, Finset.sum_div, negMulLog, logb, mul_neg, neg_mul, neg_div, mul_div_assoc]
theorem entropy_nonneg (μ : Law α) : 0 ≤ μ.entropy :=
  μ.ex_nonneg _ fun a => neg_nonneg.2 (logb_nonpos one_lt_two (μ.mass_nonneg a) (μ.mass_le_one a))
positivity_lemma entropy_nonneg
@[simp] theorem entropy_pure (a : α) : (Law.pure a).entropy = 0 := by simp [entropy, mass, pr]

private theorem ex_mass_div (μ ν : Law α) : (μ.ex fun a => ν.mass a / μ.mass a - 1) = ν.pr (· ∈ μ.support) - 1 := by
  rw [ex_sub, ex_const, ex_eq_sum_support, pr_mem]
  exact congrArg (· - 1) (Finset.sum_congr rfl fun a ha => mul_div_cancel₀ _ (mass_pos ha).ne')

private theorem ex_log_mass_div {μ ν : Law α} (h : μ.support ⊆ ν.support) :
    (μ.ex fun a => log (ν.mass a / μ.mass a)) = (μ.entropy - μ.ex fun a => -logb 2 (ν.mass a)) * log 2 := by
  rw [entropy, ← ex_sub, ← ex_mul_const]
  refine μ.ex_congr_support fun a ha => ?_
  rw [neg_sub_neg, ← logb_div (mass_pos (h ha)).ne' (mass_pos ha).ne', logb_mul_log one_lt_two]

/-- Gibbs' inequality: entropy is at most cross entropy. -/
theorem entropy_le_crossEntropy {μ ν : Law α} (h : μ.support ⊆ ν.support) :
    μ.entropy ≤ μ.ex fun a => -logb 2 (ν.mass a) := by
  have le := μ.ex_mono_support fun a ha => log_le_sub_one_of_pos (div_pos (mass_pos (h ha)) (mass_pos ha))
  rw [ex_mass_div, ex_log_mass_div h] at le
  by_contra lt
  linarith [mul_pos (sub_pos.2 (not_le.1 lt)) log_two_pos, ν.pr_le_one (· ∈ μ.support)]

/-- Equality in Gibbs' inequality. -/
theorem eq_of_crossEntropy_le {μ ν : Law α} (h : μ.support ⊆ ν.support)
    (le : (μ.ex fun a => -logb 2 (ν.mass a)) ≤ μ.entropy) : μ = ν := by
  have pos (a) (ha : a ∈ μ.support) := div_pos (mass_pos (h ha)) (mass_pos ha)
  have same (a) (ha : a ∈ μ.support) : ν.mass a = μ.mass a := by
    by_contra ne
    have lt := μ.ex_lt_ex (fun a ha => log_le_sub_one_of_pos (pos a ha))
      ⟨a, ha, log_lt_sub_one_of_pos (pos a ha) fun e => ne ((div_eq_one_iff_eq (mass_pos ha).ne').1 e)⟩
    rw [ex_mass_div, ex_log_mass_div h] at lt
    linarith [mul_nonneg (sub_nonneg.2 le) log_two_pos.le, ν.pr_le_one (· ∈ μ.support)]
  have sure : ν.pr (· ∈ μ.support) = 1 := by rw [pr_mem, Finset.sum_congr rfl same, sum_support_mass]
  refine ext_mass fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact (same a ha).symm
  · rw [mass_eq_zero ha, mass_eq_zero (mt (pr_eq_one_iff.1 sure a) ha)]

private theorem crossEntropy_unifOn (μ : Law α) {s : Finset α} (hs : s.Nonempty) (h : μ.support ⊆ s) :
    (μ.ex fun a => -logb 2 ((unifOn s hs).mass a)) = logb 2 s.card := by
  classical
  refine (μ.ex_congr_support fun a ha => ?_).trans (μ.ex_const _)
  rw [mass_unifOn, ite_eq_left (h ha), logb_one_div, neg_neg]

theorem entropy_unifOn (s : Finset α) (h : s.Nonempty) : (unifOn s h).entropy = logb 2 s.card :=
  crossEntropy_unifOn _ h (support_unifOn s h).subset
theorem entropy_unif (α : Type*) [Fintype α] [Nonempty α] : (unif α).entropy = logb 2 (Fintype.card α) := by
  rw [unif_eq_unifOn, entropy_unifOn, Finset.card_univ]
/-- A law on a set of `N` points has entropy at most `log N`. -/
theorem entropy_le_logb_card_of_subset (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) : μ.entropy ≤ logb 2 s.card :=
  have hs := μ.support_nonempty.mono h
  (entropy_le_crossEntropy (ν := unifOn s hs) (by rwa [support_unifOn])).trans_eq (crossEntropy_unifOn μ hs h)
theorem entropy_le_logb_card_support (μ : Law α) : μ.entropy ≤ logb 2 μ.support.card :=
  μ.entropy_le_logb_card_of_subset fun _ h => h
theorem entropy_le_logb_card [Fintype α] (μ : Law α) : μ.entropy ≤ logb 2 (Fintype.card α) :=
  μ.entropy_le_logb_card_of_subset (Finset.subset_univ _)
theorem two_rpow_entropy_le_card (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) : 2 ^ μ.entropy ≤ (s.card : ℝ) :=
  (le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.2 (Finset.card_pos.2 (μ.support_nonempty.mono h)))).1
    (μ.entropy_le_logb_card_of_subset h)
theorem entropy_le_of_card_le [Fintype α] (μ : Law α) {k : ℕ} (h : Fintype.card α ≤ 2 ^ k) : μ.entropy ≤ k :=
  have := μ.nonempty
  μ.entropy_le_logb_card.trans ((logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 Fintype.card_pos)).2 (by exact_mod_cast h))
/-- Only the uniform law has full entropy. -/
theorem entropy_eq_logb_card_iff [Fintype α] [Nonempty α] {μ : Law α} :
    μ.entropy = logb 2 (Fintype.card α) ↔ μ = unif α := by
  refine ⟨fun h => eq_of_crossEntropy_le (fun a _ => mem_support_unif a) ?_, fun h => h ▸ entropy_unif α⟩
  rw [unif_eq_unifOn, crossEntropy_unifOn μ _ (Finset.subset_univ _), h, Finset.card_univ]
theorem entropy_eq_zero_iff {μ : Law α} : μ.entropy = 0 ↔ ∃ a, μ = Law.pure a := by
  refine ⟨fun h => ?_, fun ⟨a, h⟩ => h ▸ entropy_pure a⟩
  obtain ⟨a, ha, le⟩ := μ.exists_mem_le_ex fun a => -logb 2 (μ.mass a)
  have one : μ.pr (· = a) = 1 :=
    le_antisymm (μ.pr_le_one _) ((logb_nonneg_iff one_lt_two (mass_pos ha)).1 (neg_nonpos.1 (le.trans_eq h)))
  exact ⟨a, (μ.map_congr_support (f := fun b => b) (pr_eq_one_iff.1 one)).trans (μ.map_const a)⟩

private theorem neg_logb_mass_prod {μ : Law α} {ν : Law β} {w : α × β} (h : w ∈ (μ.prod ν).support) :
    -logb 2 ((μ.prod ν).mass w) = -logb 2 (μ.mass w.1) + -logb 2 (ν.mass w.2) := by
  rw [mem_support_prod] at h
  rw [mass_prod, logb_mul (mass_pos h.1).ne' (mass_pos h.2).ne', neg_add]

theorem entropy_prod (μ : Law α) (ν : Law β) : (μ.prod ν).entropy = μ.entropy + ν.entropy := by
  rw [entropy, ex_congr_support _ fun _ => neg_logb_mass_prod]
  simp only [ex_prod, ex_add, ex_const, entropy]
theorem entropy_pi [Fintype ι] {A : ι → Type*} (μ : ∀ i, Law (A i)) : (Law.pi μ).entropy = ∑ i, (μ i).entropy := by
  refine (ex_congr_support _ fun x hx => ?_).trans (ex_pi_sum μ _ fun i a => -logb 2 ((μ i).mass a))
  rw [mass_pi, logb_prod _ _ fun i _ => (mass_pos (mem_support_pi.1 hx i)).ne', Finset.sum_neg_distrib]
theorem entropy_iid (μ : Law α) (ι : Type*) [Fintype ι] : (μ.iid ι).entropy = Fintype.card ι * μ.entropy := by
  simp [entropy_pi]
theorem entropy_coin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (coin p).entropy = binaryEntropy p := by
  rw [entropy, ex_coin h0 h1, mass_coin h0 h1, mass_coin h0 h1, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, binaryEntropy]
  ring

/-! ## The entropy of a random variable -/

theorem entropy_map_eq_ex (μ : Law Ω) (X : Ω → α) : (μ.map X).entropy = μ.ex fun ω => -logb 2 (μ.pr (X · = X ω)) := rfl

/-- If `Y` determines `X`, then `H(X) ≤ H(Y)`. -/
theorem entropy_map_mono (μ : Law Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, Y ω = Y ω' → X ω = X ω' := by grind) :
    (μ.map X).entropy ≤ (μ.map Y).entropy :=
  μ.ex_mono_support fun ω hω => neg_le_neg
    (logb_two_le_logb_two (pr_fiber_pos Y hω) (μ.pr_mono_support fun ω' hω' => h ω' hω' ω hω))

/-- Variables that determine each other have the same entropy. This reorders and regroups tuples. -/
theorem entropy_map_congr (μ : Law Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, X ω = X ω' ↔ Y ω = Y ω' := by grind) :
    (μ.map X).entropy = (μ.map Y).entropy :=
  le_antisymm (μ.entropy_map_mono X Y fun ω a ω' b => (h ω a ω' b).2) (μ.entropy_map_mono Y X fun ω a ω' b => (h ω a ω' b).1)

theorem entropy_map_le (μ : Law α) (f : α → β) : (μ.map f).entropy ≤ μ.entropy :=
  μ.entropy_map_mono f (fun a => a) fun _ _ _ _ => congrArg f
theorem entropy_comp_le (μ : Law Ω) (X : Ω → α) (f : α → β) : (μ.map fun ω => f (X ω)).entropy ≤ (μ.map X).entropy :=
  (μ.map X).entropy_map_le f
theorem entropy_map_of_injOn (μ : Law α) {f : α → β} (h : ∀ a ∈ μ.support, ∀ b ∈ μ.support, f a = f b → a = b) :
    (μ.map f).entropy = μ.entropy := le_antisymm (μ.entropy_map_le f) (μ.entropy_map_mono (fun a => a) f h)
theorem entropy_map_of_injective (μ : Law α) {f : α → β} (h : Function.Injective f) : (μ.map f).entropy = μ.entropy :=
  μ.entropy_map_of_injOn fun _ _ _ _ e => h e
theorem entropy_bernoulliBit {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (bernoulliBit p).entropy = binaryEntropy p :=
  (entropy_map_of_injective _ (by intro a b; revert a b; decide)).trans (entropy_coin h0 h1)
theorem entropy_bernoulli [Fintype ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliBits ι p).entropy = Fintype.card ι * binaryEntropy p := by rw [bernoulliBits, entropy_iid, entropy_bernoulliBit h0 h1]

theorem entropy_pair_comm (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    (μ.map fun ω => (X ω, Y ω)).entropy = (μ.map fun ω => (Y ω, X ω)).entropy := μ.entropy_map_congr _ _
theorem entropy_pair_assoc (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    (μ.map fun ω => ((X ω, Y ω), Z ω)).entropy = (μ.map fun ω => (X ω, Y ω, Z ω)).entropy := μ.entropy_map_congr _ _
theorem entropy_pair_left_comm (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    (μ.map fun ω => (X ω, Y ω, Z ω)).entropy = (μ.map fun ω => (Y ω, X ω, Z ω)).entropy := μ.entropy_map_congr _ _
theorem entropy_fst_le_pair (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    (μ.map X).entropy ≤ (μ.map fun ω => (X ω, Y ω)).entropy := μ.entropy_map_mono _ _
theorem entropy_snd_le_pair (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    (μ.map Y).entropy ≤ (μ.map fun ω => (X ω, Y ω)).entropy := μ.entropy_map_mono _ _

private theorem pair_mem_support {μ : Law Ω} (X : Ω → α) (Y : Ω → β) {ω : Ω} (h : ω ∈ μ.support) :
    (X ω, Y ω) ∈ ((μ.map X).prod (μ.map Y)).support :=
  mem_support_prod.2 ⟨mem_support_map.2 ⟨ω, h, rfl⟩, mem_support_map.2 ⟨ω, h, rfl⟩⟩

private theorem support_pair (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    (μ.map fun ω => (X ω, Y ω)).support ⊆ ((μ.map X).prod (μ.map Y)).support := fun w hw => by
  obtain ⟨ω, h, rfl⟩ := mem_support_map.1 hw
  exact pair_mem_support X Y h

private theorem crossEntropy_pair (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    ((μ.map fun ω => (X ω, Y ω)).ex fun w => -logb 2 (((μ.map X).prod (μ.map Y)).mass w)) =
      (μ.map X).entropy + (μ.map Y).entropy :=
  (μ.ex_congr_support fun _ h => neg_logb_mass_prod (pair_mem_support X Y h)).trans (μ.ex_add _ _)

/-- Subadditivity: `H(X, Y) ≤ H(X) + H(Y)`. -/
theorem entropy_pair_le (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    (μ.map fun ω => (X ω, Y ω)).entropy ≤ (μ.map X).entropy + (μ.map Y).entropy :=
  (entropy_le_crossEntropy (support_pair μ X Y)).trans_eq (crossEntropy_pair μ X Y)

/-- Entropies add exactly when the variables are independent. -/
theorem entropy_pair_eq_add_iff {μ : Law Ω} {X : Ω → α} {Y : Ω → β} :
    (μ.map fun ω => (X ω, Y ω)).entropy = (μ.map X).entropy + (μ.map Y).entropy ↔ μ.Indep X Y :=
  ⟨fun h => eq_of_crossEntropy_le (support_pair μ X Y) ((crossEntropy_pair μ X Y).trans h.symm).le,
    fun h => (congrArg entropy h).trans (entropy_prod _ _)⟩
theorem Indep.entropy_pair {μ : Law Ω} {X : Ω → α} {Y : Ω → β} (h : μ.Indep X Y) :
    (μ.map fun ω => (X ω, Y ω)).entropy = (μ.map X).entropy + (μ.map Y).entropy := entropy_pair_eq_add_iff.2 h

end Law
