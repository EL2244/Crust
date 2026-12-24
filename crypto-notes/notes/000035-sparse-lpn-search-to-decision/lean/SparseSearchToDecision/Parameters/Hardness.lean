import SparseSearchToDecision.Lpn
import SparseSearchToDecision.Parameters.Advantage
import SparseSearchToDecision.Predicates
import SparseSearchToDecision.Resilience

/-!
# If search is hard, then every small distinguisher is weak

This is the contrapositive of Theorems 6.1 and 7.1. It has the same form for sparse LPN and for Goldreich's function, so
from here on the two problems are treated together.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter

variable {C n m k t b L loss : ℕ} {σ γ η noise : ℝ}

/-! ## Parameters that the search problem can afford -/

/-- The parameters are in range, and the reduction needs at most `loss` times as many samples as the distinguisher. For
sparse LPN, `noise` is a bound on `1 / (1 - 2η)²`. -/
structure Affordable (C t n m b L : ℕ) (noise : ℝ) (loss : ℕ) : Prop where
  inRange : InRange C t n m b L
  samples : C * ((b + noise) * L ^ 3 * Nat.log 2 n) ≤ loss

theorem Affordable.enough_samples {C' m' : ℕ} {v : ℝ} (h : Affordable C t n m b L noise loss) (le : C' ≤ C)
    (many : n ≤ m) (supply : m * loss ≤ m') (nonneg : 0 ≤ v) (quiet : v ≤ noise) :
    C' * (b * L ^ 3 * m + L * n * v) * Nat.log 2 n ≤ (m' : ℝ) := by
  have cube : (L : ℝ) ≤ L ^ 3 := mod_cast Nat.le_self_pow three_ne_zero L
  calc C' * (b * L ^ 3 * m + L * n * v) * Nat.log 2 n
      ≤ C * (b * L ^ 3 * m + L ^ 3 * m * noise) * (Nat.log 2 n : ℝ) := by gcongr
    _ = m * (C * ((b + noise) * L ^ 3 * Nat.log 2 n)) := by ring
    _ ≤ m * loss := mul_le_mul_of_nonneg_left h.samples m.cast_nonneg
    _ ≤ m' := mod_cast supply

/-! ## At one length -/

/-- For all affordable parameters, every circuit that is smaller than `S` by a factor `n ^ O(L)` is weak. -/
def RulesOut (model : Positions) (P : Predicate k) (t C n m : ℕ) [NeZero n] (noise : ℝ) (loss S : ℕ) : Prop :=
  ∀ (b L s : ℕ) (D : Samples n m k → F2), Affordable C t n m b L noise loss → (s + 1) * n ^ (C * L) ≤ S → HasCirc D s →
    Weak model P t b L (deterministic D)

theorem one_div_le_fifth (large : 5 ≤ n) : 1 / (n : ℝ) ≤ 1 / 5 :=
  one_div_le_one_div_of_le (by norm_num) (mod_cast large)

theorem half_lt_success (large : 5 ≤ n) : 1 / 2 < 1 - 2 / (n : ℝ) := by
  rw [← mul_one_div 2]
  linarith [one_div_le_fifth large]

private theorem samples_le_budget {m' e : ℕ} (h : InRange C t n m b L) (pos : 0 < C) (few : m' ≤ m * n ^ e) :
    2 ≤ n ^ L ∧ n ≤ n ^ L ∧ m' ≤ (n ^ L) ^ (t + e) := by
  have n_le := Nat.le_self_pow h.L_pos.ne' n
  refine ⟨h.two_le.trans n_le, n_le, ?_⟩
  calc m' ≤ n ^ t * n ^ e := few.trans (Nat.mul_le_mul_right _ (h.m_le pos))
    _ ≤ (n ^ L) ^ (t + e) := by rw [← pow_add]; exact Nat.pow_le_pow_left n_le _

/-- A distinguisher for sparse LPN that is not weak would find the key, by Theorem 6.1. -/
theorem rulesOut_of_keyHidden (three : 3 ≤ k) (e : ℕ) : ∃ C : ℕ,
    ∀ {model : Positions} {n m m' loss S : ℕ} [NeZero n] {η noise : ℝ},
      KeyHidden (model.hypergraph n m' k) η S (1 / 2) → 5 ≤ n → n ≤ m → m * loss ≤ m' → m' ≤ m * n ^ e →
      0 ≤ η → η < 1 / 2 → ((1 - 2 * η) ^ 2)⁻¹ ≤ noise →
      RulesOut model (noisyXor η : Predicate k) k C n m noise loss S := by
  obtain ⟨C, reduction⟩ := exists_solver_circuit three
  refine ⟨(k + e + 1) * C + C + 1, ?_⟩
  intro model n m m' loss S _ η noise hidden large many supply few nonneg lt_half quiet b L s D affordable size circuit
  refine not_le.1 fun advantage => ?_
  obtain ⟨solver, small, succeeds⟩ := reduction model n m b L m' s η D (affordable.inRange.mono (by omega)) nonneg
    lt_half circuit advantage (affordable.enough_samples (by omega) many supply (by positivity) quiet)
  refine (half_lt_success large).not_ge (succeeds.trans (hidden solver (small.mono (le_trans ?_ size))))
  obtain ⟨two, -, m'_le⟩ := samples_le_budget affordable.inRange (by omega) few
  rw [pow_mul' n]
  generalize n ^ L = T at two m'_le
  exact Nat.mul_le_mul_left _ (by pow_bound)

/-- A distinguisher for Goldreich's function that is not weak gives an inverter on `6 n` bits. The inverter checks each
string in the list of Theorem 7.1. -/
theorem exists_inverter_circuit {P : Str k → F2} (three : 3 ≤ t) (resilient : Resilient (t - 1) P) (e : ℕ) : ∃ C : ℕ,
    ∀ {model : Positions} {n m m' b L s loss : ℕ} [NeZero n] {noise : ℝ} {D : Samples n m k → F2},
      ¬Weak model (deterministic P) t b L (deterministic D) → HasCirc D s → Affordable C t n m b L noise loss →
      n ≤ m → m * loss ≤ m' → m' ≤ m * n ^ e → 0 ≤ noise →
      ∃ inverter, HasCirc inverter ((s + 1) * n ^ (C * L)) ∧
        (1 - 1 / n : ℝ) ≤ inversionProb (model.hypergraph (6 * n) m' k) P inverter := by
  obtain ⟨C, reduction⟩ := predicate_reduction k t (deterministic P) three (by have := resilient.lt_arity; omega)
    resilient.nonconstant resilient.correlationImmune
  obtain ⟨C', invert⟩ := ListsKey.exists_inverter P
  refine ⟨(C + t + e + 7) * C' + C + 5, ?_⟩
  intro model n m m' b L s loss _ noise D strong circuit affordable many supply few nonneg
  have enough := affordable.enough_samples (C' := C) (by omega) many supply le_rfl nonneg
  rw [mul_zero, add_zero] at enough
  have list : ListsKey model (deterministic P) (6 * n) m' ((s + 1) * n ^ (C * L)) (n ^ (C * L)) (1 - 1 / n) :=
    reduction model n m b L s (6 * n) m' D (affordable.inRange.mono (by omega)) many circuit
      ((not_lt.1 strong).trans_eq (labelAdvantage_eq resilient.balanced _ _)) (.inl (by omega)) (mod_cast enough)
  obtain ⟨two, n_le, m'_le⟩ := samples_le_budget affordable.inRange (by omega) few
  rw [pow_mul' n] at list ⊢
  generalize n ^ L = T at two n_le m'_le list
  obtain ⟨inverter, small, succeeds⟩ := invert model (6 * n) m' _ _ (T ^ (C + t + e + 7)) _ list (by pow_bound)
    (by pow_bound) (by pow_bound) (by pow_bound)
  exact ⟨inverter, small.mono (by pow_bound), succeeds⟩

theorem rulesOut_of_oneWay {P : Str k → F2} (three : 3 ≤ t) (resilient : Resilient (t - 1) P) (e : ℕ) : ∃ C : ℕ,
    ∀ {model : Positions} {n m m' loss S : ℕ} [NeZero n] {noise : ℝ},
      OneWayFamily (model.hypergraph (6 * n) m' k) (localFunction P) S (1 / 2) →
      5 ≤ n → n ≤ m → m * loss ≤ m' → m' ≤ m * n ^ e → 0 ≤ noise →
      RulesOut model (deterministic P) t C n m noise loss S := by
  obtain ⟨C, reduction⟩ := exists_inverter_circuit three resilient e
  refine ⟨C, ?_⟩
  intro model n m m' loss S _ noise oneWay large many supply few nonneg b L s D affordable size circuit
  by_contra strong
  obtain ⟨inverter, small, succeeds⟩ := reduction strong circuit affordable many supply few nonneg
  linarith [succeeds.trans (oneWay inverter (small.mono size)), one_div_le_fifth large]

/-! ## For all large lengths -/

/-- What the two problems have in common. If search with `n ^ (σ + γ)` samples is `Hard` for size `S n`, then this rules
out distinguishers on `n ^ σ` samples, with a loss of `n ^ γ`. -/
def Reduces (model : Positions) (P : ℕ → Predicate k) (t : ℕ) (σ γ : ℝ) (Hard : (ℕ → ℕ) → Prop) : Prop :=
  ∃ C : ℕ, ∀ S : ℕ → ℕ, Monotone S → Hard S → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    RulesOut model (P n) t C n (power n σ) ((n : ℝ) ^ (2 * γ / 3)) (power n γ) (S n)

/-- Every constant noise rate below 1/2 is allowed. -/
theorem noiseRate_const (γ_pos : 0 < γ) (nonneg : 0 ≤ η) (lt_half : η < 1 / 2) : NoiseRate γ fun _ => η := by
  have bias : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-γ / 3) ≤ 1 - 2 * η := by growth
  exact bias.mono fun _ bias => ⟨nonneg, bias⟩

theorem noise_bounds (pos : 0 < n) (bias : (n : ℝ) ^ (-γ / 3) ≤ 1 - 2 * η) :
    η < 1 / 2 ∧ ((1 - 2 * η) ^ 2)⁻¹ ≤ (n : ℝ) ^ (2 * γ / 3) := by
  have bias_pos := Real.rpow_pos_of_pos (Nat.cast_pos.2 pos) (-γ / 3)
  refine ⟨by linarith, ?_⟩
  calc ((1 - 2 * η) ^ 2)⁻¹ ≤ (((n : ℝ) ^ (-γ / 3)) ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos bias_pos 2) (pow_le_pow_left₀ bias_pos.le bias 2)
    _ = (n : ℝ) ^ (2 * γ / 3) := by
        rw [← Real.rpow_mul_natCast n.cast_nonneg, ← Real.rpow_neg n.cast_nonneg]
        exact congrArg _ (by push_cast; ring)

private theorem exists_power_le_mul_pow (one_le : 1 ≤ σ) (γ_pos : 0 < γ) :
    ∃ e : ℕ, ∀ᶠ n in atTop, power (6 * n) (σ + γ) ≤ power n σ * n ^ e :=
  (exists_nat_gt γ).imp fun e lt => by growth

theorem reduces_sparseLpn (model : Positions) {η : ℕ → ℝ} (three : 3 ≤ k) (one_le : 1 ≤ σ) (γ_pos : 0 < γ)
    (rate : NoiseRate γ η) :
    Reduces (k := k) model (noisyXor ∘ η) k σ γ (SearchHardFor (hypergraphs k (σ + γ) model) η) := by
  obtain ⟨e, few⟩ := exists_power_le_mul_pow one_le γ_pos
  obtain ⟨C, rulesOut⟩ := rulesOut_of_keyHidden three e
  refine ⟨C, fun S _ hard => ?_⟩
  filter_upwards [hard, rate, few, eventually_ge_atTop 5] with n hidden ⟨nonneg, bias⟩ few large _
  obtain ⟨lt_half, quiet⟩ := noise_bounds (NeZero.pos n) bias
  exact rulesOut (model := model) hidden large (le_power one_le n) (power_mul_power_le (NeZero.pos n))
    ((power_mono (by linarith) (by omega)).trans few) nonneg lt_half quiet

theorem reduces_localFunction (model : Positions) {P : Str k → F2} (three : 3 ≤ t) (resilient : Resilient (t - 1) P)
    (one_le : 1 ≤ σ) (γ_pos : 0 < γ) :
    Reduces model (fun _ => deterministic P) t σ γ (OneWayFor (hypergraphs k (σ + γ) model) P) := by
  obtain ⟨e, few⟩ := exists_power_le_mul_pow one_le γ_pos
  obtain ⟨C, rulesOut⟩ := rulesOut_of_oneWay three resilient e
  refine ⟨C, fun S monotone hard => ?_⟩
  have six : Tendsto (fun n : ℕ => 6 * n) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  filter_upwards [six.eventually hard, few, eventually_ge_atTop 5] with n oneWay few large _
  have longer : n ≤ 6 * n := by omega
  exact rulesOut (model := model) (fun inverter small => oneWay inverter (small.mono (monotone longer))) large
    (le_power one_le n) ((power_mul_power_le (NeZero.pos n)).trans (power_mono (by linarith) longer)) few
    (Real.rpow_nonneg n.cast_nonneg _)

end SparseSearchToDecision
