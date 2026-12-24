import PlantedClique.TensorPca.HardNetwork.Copies
import PlantedClique.TensorPca.HardNetwork.Finish

/-!
# The solver for tensor PCA

It splits its instance into one copy for each node of an open network, and a last one. From the first copies it samples
a warm start, and with the last it finishes.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Complexity Filter Matrix OpenNetwork

variable {h m S Z : ℕ} {τ : ℝ} {v : Fin m → ℝ}

/-- The solver's random step: it makes a start from the copies on the nodes, and keeps the last copy as it is. -/
def startAndLast (start : Starter h m S) (z : Fin (2 * h + 2) × Triple m → Bool) : Law (LastInput m S) :=
  (start fun u c => z ((label h).symm (some u), c)).map fun tosses => (tosses, fun c => z ((label h).symm none, c))

/-- This takes only some more wiring. -/
theorem randomCirc_startAndLast {start : Starter h m S} (random : RandomCirc Z start) :
    RandomCirc (2 * Z + 2) (startAndLast start) :=
  ((random.call (localCirc_wires (by fun_prop))).map (localCirc_wires (by fun_prop))).mono (by omega)

/-- The solver misses the secret hardly more often than its start is cold. -/
theorem missChance_le [NeZero m] (start : Starter h m S) (wide : answerPlaces m S ≤ Z) (unit : l2Norm v = 1)
    (flat : ∀ c, |spike τ v c| ≤ 1) :
    missChance Z (startAndLast start) finalAnswer v (fun q => spike τ v q.2) ≤ coldChance start τ v + 0.01 := by
  have means : (fun q : Fin (2 * h + 2) × Triple m => spike τ v q.2) = adjoin (spike τ v) fun _ : Node h => spike τ v :=
    funext fun q => by unfold adjoin; cases label h q.1 <;> rfl
  -- The last copy is independent of the start, so we may fix the start.
  calc _ = ((onNodes h (spike τ v)).bind start).ex fun tosses =>
          (signs (spike τ v)).pr fun y => ¬WellAligned Z v (finalAnswer (tosses, y)) := by
        rw [missChance, means, signs_adjoin]
        simp only [startAndLast, Law.pr_bind, Law.ex_bind, Law.ex_map, adjoin, Equiv.apply_symm_apply, Option.elim]
        exact Law.ex_congr _ fun z => Law.ex_comm _ _ _
    _ ≤ 0.01 + coldChance start τ v := Law.ex_le_add_pr _ (by norm_num) (fun _ => Law.pr_le_one _ _)
        fun tosses warm => pr_finalAnswer_misses_le wide unit flat (not_not.1 warm)
    _ = _ := add_comm _ _

/-- So a small circuit that nearly always makes a warm start from the copies gives a solver. The exponent of the
solver's size does not depend on the number of nodes. -/
theorem pcaSolvable_of_warm_start : ∃ K : ℕ, ∀ h : ℕ, ∀ᶠ m : ℕ in atTop, ∀ (S Z : ℕ) (σ τ : ℝ) (start : Starter h m S),
    m ≤ Z → S ≤ Z → |σ| ≤ threshold m → |τ| ≤ threshold m → τ = signSlope * (σ / √(2 * h + 2 : ℕ)) →
    RandomCirc Z start → FlatMeanLE 0.01 (coldChance start τ) → PcaSolvable 3 m σ (Z ^ K) := by
  obtain ⟨K₁, easy⟩ := easyReal_finalAnswer
  obtain ⟨K₂, copies⟩ := pcaSolvable_of_copies
  obtain ⟨K, sizes⟩ : ∃ K, ∀ m S Z, 2 ≤ Z → m ≤ Z → S ≤ Z →
      m ^ 4 + (2 * Z + 2) + Z ^ K₁ + answerPlaces m S ≤ Z ^ K := by
    apply Exists.intro
    intro m S Z large side few
    unfold answerPlaces
    poly_size
  refine ⟨K * K₂, fun h => ?_⟩
  filter_upwards [copies (Fin (2 * h + 2)), eventually_ge_atTop 2]
    with m copies large S Z σ τ start side few weak weaker strength random cold
  have : NeZero m := ⟨by omega⟩
  have sizes := sizes m S Z (large.trans side) side few
  rw [pow_mul]
  refine copies _ σ _ (startAndLast start) finalAnswer (by omega) weak
    ((randomCirc_startAndLast random).mono (by omega))
    (fun i => (easy m S Z (large.trans side) side few i).mono (by omega)) ?_
  rw [Fintype.card_fin, ← strength]
  exact (cold.add_const (b := 0.01) (by norm_num)).mono
    (fun v flat => missChance_le start (by omega) flat.1 (flat.abs_spike_le_one weaker)) (by norm_num)

/-- If no network on `k` nodes is hard, then tensor PCA is easy at a fraction `ε` of the threshold. The number `k`
depends on `ε`, and the exponent of the solver's size does not. -/
theorem pcaSolvable_of_no_hard_network (odd : HardAtOddOrders) (C : ℕ) : ∃ C' : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ k ≥ 16, Even k ∧ ∀ᶠ m : ℕ in atTop,
      (∀ H : Network k, ¬H.HardOnSigns m (m ^ C)) → PcaSolvable 3 m (ε * threshold m) (m ^ C') := by
  obtain ⟨K, solver⟩ := pcaSolvable_of_warm_start
  refine ⟨(C + 8) * 2 * K, fun ε pos weak => ?_⟩
  -- Take so many nodes that the number of networks makes up for the ratio `γ` of each copy to the threshold.
  have slope := mul_pos signSlope_pos pos
  obtain ⟨h, many, nodes⟩ := ((eventually_many_networks slope 250000).and (eventually_ge_atTop 7)).exists
  set γ := signSlope * ε / √(2 * h + 2 : ℕ) with ratio
  have root : 1 ≤ √(2 * h + 2 : ℕ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (by omega))
  have γ₀ : 0 < γ := by positivity
  have γ₁ : γ ≤ 1 := (div_le_self slope.le root).trans (mul_le_one₀ signSlope_le_one pos.le weak)
  refine ⟨2 * h + 2, by omega, ⟨h + 1, by omega⟩, ?_⟩
  filter_upwards [exists_warm_start (h := h) odd C γ₀ γ₁ (by exact_mod_cast many), solver h, eventually_ge_atTop 2]
    with m warm solver large easy
  have : NeZero m := ⟨by omega⟩
  have fits {j : ℕ} (small : j < (C + 8) * 2) : m ^ j < (m ^ (C + 8)) ^ 2 :=
    (Nat.pow_lt_pow_right large small).trans_eq (pow_mul _ _ _)
  -- Then Steps 1 to 3 give a warm start, and Step 4 finds the secret.
  obtain ⟨start, sampler, cold⟩ := warm easy
  rw [pow_mul, pow_mul]
  exact solver _ _ _ _ start ((pow_one m).ge.trans (fits (by omega)).le) le_rfl (abs_mul_threshold_le pos weak)
    (abs_mul_threshold_le γ₀ γ₁) (by rw [ratio]; ring) (sampler.mono (fits (by omega))) cold

end PlantedClique.Pca.HardNetwork
