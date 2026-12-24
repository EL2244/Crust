import MaxCutOneWay.Background.Models
import MaxCutOneWay.Background.Turing
import MaxCutOneWay.Cliques.FixedSize
import MaxCutOneWay.Cliques.Function
import MaxCutOneWay.Statements

/-!
# A one-way function from cliques (Section 10)

For each `k` there is a function with a polynomial gap between computing and inverting, and the gap widens with `k`. We
compute all these functions side by side. An attacker of cost `n ^ c` then breaks every one of them, and so solves
Zero-Weight `k`-Clique at the cost `n ^ (γ' k + 2 c + O(1))` for every `k`. Here `γ'` is any exponent above the
threshold, so for large `k` this is less than `n ^ (γ k)`.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter

attribute [local instance] Scale.polynomial

theorem unambiguous_zeroWeightClique (k c₀ n : ℕ) : Unambiguous (zeroWeightClique k c₀ n) :=
  fun _ => ⟨trivial, fun _ _ h h' => Bool.eq_iff_iff.2 (Iff.trans h (Iff.symm h'))⟩

/-- Both parts of Theorem 10.1, for the function `cliqueFunction σ`. -/
theorem Balances.secure {σ : ℚ} {γ' γ c : ℝ} (h : Balances σ γ') (lt : γ' < γ) (nonneg : 0 ≤ c) :
    ∀ᶠ k : ℕ in atTop, ∀ c₀,
      (∀ᶠ n in atTop, ¬ (zeroWeightClique k c₀ n).SolvedWithoutCoins (power (γ * k) n) →
        ∀ A, InSize A (power c n) → inversion (cliqueFunction σ n) A < power (-c) n) ∧
      InvertersGiveSolvers id (cliqueFunction σ) (power c) (power (-c)) (zeroWeightClique k c₀) (power (γ * k)) := by
  let _ := circuitsAndPrograms
  have := Grows.length
  have := h.γ_pos
  -- Evaluating the function costs `n ^ d`, and removing the coins of a circuit costs `n ^ 8`. A large `k` absorbs both.
  obtain ⟨d, one, evaluate⟩ := fast_of_efficient (fun n => n) (efficient_cliqueFunction h.nonneg h.le_one) Grows.length
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2 * c + d + 14) / (γ - γ')))]
    with k wide c₀
  rw [div_le_iff₀ (sub_pos.2 lt)] at wide
  have lengths : KnownLength (fun n => Written.length (Weights k n (n ^ c₀) × Bool)) 2 := .written (by norm_num)
  refine secure_of_reduction (f := cliqueFunction σ) (e' := c + d + 1) (x' := c + 1)
    (t := 1 + γ' * (k + 3) + (c + 1) + (c + d + 1)) (unambiguous_zeroWeightClique k c₀) lengths.grows
    ⟨nonneg, by linarith⟩ ⟨nonneg, lt_add_one c⟩ ⟨by positivity, by linarith [h.lt_one]⟩ fun model larger => ?_
  have strings : Passable (fun n => Fin n → ZMod 2) (c + d + 1) := ⟨.infer (by linarith), .infer (by linarith)⟩
  refine ⟨strings, strings, fun good large broken => ?_⟩
  -- The attacker breaks the component for the next multiple of three above `k`, and that solves the problem.
  obtain ⟨i, enough, next⟩ : ∃ i, k ≤ 3 * (i + 1) ∧ 3 * (i + 1) ≤ k + 3 := ⟨k / 3, by omega⟩
  have : γ' * (3 * (i + 1)) ≤ γ' * (k + 3) := mul_le_mul_of_nonneg_left (by exact_mod_cast next) h.γ_pos.le
  have component := broken.of_cliqueFunction large h.nonneg h.short (by linarith) (evaluate.weaken larger).mono i
  exact h.solvable large (by linarith) (by linarith) component enough c₀ (by linarith)

/-- **Theorem 10.1.** -/
theorem one_way_from_cliques : OneWayFromCliques := by
  intro γ hard lt_one
  obtain ⟨γ', above, below⟩ := exists_between hard
  obtain ⟨σ, h⟩ := exists_balances above (below.trans lt_one)
  refine ⟨cliqueFunction σ, efficient_cliqueFunction h.nonneg h.le_one, fun c => ?_⟩
  -- A larger `c` only makes the claim stronger.
  filter_upwards [h.secure below (le_max_right c 0)] with k secure c₀
  obtain ⟨circuits, programs⟩ := secure c₀
  have cheaper := eventually_power_le (le_max_left c 0)
  have likelier := eventually_power_le (neg_le_neg (le_max_left c 0))
  refine ⟨?_, fun A fast => ?_⟩
  · filter_upwards [circuits, cheaper, likelier] with n secure cheaper likelier hard A small
    exact (secure hard A (small.of_le cheaper)).trans_le likelier
  · obtain ⟨solver, fast, solves⟩ := programs A (fast.of_le cheaper)
    refine ⟨solver, fast, ?_⟩
    filter_upwards [solves, likelier] with n solves likelier inverts using solves (likelier.trans inverts)

/-- Against each polynomial attacker, use a size of cliques that is both large enough and hard. -/
theorem standard_form_from_cliques : StandardFormFromCliques := by
  intro γ hard lt_one
  obtain ⟨F, polynomial, secure⟩ := one_way_from_cliques γ hard lt_one
  refine ⟨F, polynomial, secure, fun hard => polynomially_oneWay_of_power fun c => ?_,
    fun hard => uniformlyOneWay_of_power fun c A fast => ?_⟩
  · obtain ⟨k, ⟨c₀, hard⟩, secure⟩ := (hard.and_eventually (secure c)).exists
    filter_upwards [(secure c₀).1, hard] with n secure hard A small
    exact (secure hard A small).trans_eq (power_neg c n)
  · obtain ⟨k, ⟨c₀, hard⟩, secure⟩ := (hard.and_eventually (secure c)).exists
    obtain ⟨solver, fast, solves⟩ := (secure c₀).2 A fast
    filter_upwards [solves, hard solver fast] with n solves fails
    exact (not_le.1 (mt solves fails)).trans_eq (power_neg c n)

end MaxCutOneWay
