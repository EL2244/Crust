import PlantedClique.Protocol.Run
import PlantedClique.Protocol.Correctness.OneEdge

/-!
# Correctness (Proposition 9.6)

The first two messages put θ ⟨φ, ψ⟩ into the mean of the value, at a loss of a fixed power of `n`. Each round passes the
value on and loses a power of ν, which over all the rounds is at most one more factor `n`. So each edge loses a fixed
power of `n`, and `m` is a much higher power.

| Files | Step of the paper's proof |
|-|-|
| `OneRound` | 1. From a regular state, a round multiplies the mean of the value by about 2 / ν³. |
| `AllRounds` | 2. Irregular states are too rare to matter, if Bob's reply is independent of Alice's secret. |
| `Opening`, `OneEdge` | 3. Alice's sign for the edge `e` has a mean proportional to r b_e ⟨φ_e, ψ_e⟩. |

This file is Step 4. In the product over the edges, Bob's signs b_e cancel, the filter keeps the power rᵏ, and the inner
products of the two signals have a positive product on average.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Finset

variable (L : Params) (H : Pattern L.v) {φ ψ : H.edges → L.Cell → ℝ}

/-! ## The correlation, given the two signals -/

/-- The mean of `a b`, given the two signals. -/
def correlationGiven (φ ψ : H.edges → L.Cell → ℝ) : ℝ :=
  (unif (H.edges → Bool)).ex fun b => (filterLaw #H.edges L.ℓ (1 / L.n)).ex fun f =>
    sgn f.2 * ∏ e, sgn (b e) * L.edgeMean (φ e) (ψ e) (f.1 * sgn (b e))

/-- It has this form because the edges are independent, once the signals and Bob's other choices are fixed. -/
theorem ex_run_eq : ((L.run H true).ex fun o => sgn o.2.1 * sgn o.2.2)
    = (H.signal L.m L.s).ex fun ψ => (H.signal L.m L.s).ex fun φ => L.correlationGiven H φ ψ := by
  rw [Law.ex_comm]
  simp only [run, aliceSignal, ite_true, Law.ex_bind, Law.ex_map, sgn_beq, sgn_signProduct, Law.ex_mul_const,
    Law.ex_pi_prod _ fun _ (o : L.View × Bool) => sgn o.2]
  simp only [correlationGiven, edgeMean, prod_mul_distrib, mul_rotate' (∏ _, Law.ex _ _)]

theorem abs_correlationGiven_le (φ ψ : H.edges → L.Cell → ℝ) : |L.correlationGiven H φ ψ| ≤ 1 :=
  Law.abs_ex_le_const _ fun b => Law.abs_ex_le_const _ fun f => by
    simp only [abs_mul, abs_prod, abs_sgn, one_mul]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => L.abs_edgeMean_le _ _ _

/-- The factor Γᵏ E[τ rᵏ] between the product of the inner products ⟨φ_e, ψ_e⟩ and that mean. -/
def runGain : ℝ := L.edgeGain ^ #H.edges * filterGain #H.edges L.ℓ (1 / L.n)

theorem le_runGain : 1 / (L.n : ℝ) ^ (16 * #H.edges + 2) ≤ L.runGain H := by
  have filter := le_filterGain #H.edges L.ℓ (r₀ := 1 / L.n) (by positivity)
  rw [pow_mul', show (2 : ℝ) ^ L.ℓ = L.n by simp [n]] at filter
  have edges := pow_le_pow_left₀ (by positivity) L.le_edgeGain #H.edges
  calc _ = (1 / (L.n : ℝ) ^ 14) ^ #H.edges * ((1 / L.n) ^ #H.edges / L.n ^ (#H.edges + 2)) := by ring
    _ ≤ L.runGain H := mul_le_mul edges filter (by positivity) (le_trans (by positivity) edges)

theorem abs_runGain_le : |L.runGain H| ≤ 1 := by
  grw [runGain, abs_mul, abs_filterGain_le_one _ _ (by positivity) L.one_div_n_le_one, abs_pow, L.abs_edgeGain_le,
    ← L.one_le_ν]
  simp

variable {H}

/-- Bob's sign cancels on each edge, and in the product over the edges the errors of Equation (9.2) just add up. -/
theorem abs_prod_edgeMean_sub_le {r : ℝ} {b : H.edges → Bool} (typical : ∀ e, L.Typical (φ e) (ψ e) (r * sgn (b e))) :
    |∏ e, sgn (b e) * L.edgeMean (φ e) (ψ e) (r * sgn (b e)) - ∏ e, L.edgeGain * (r * φ e ⬝ᵥ ψ e)|
      ≤ 1 / (L.m : ℝ) ^ 40 := by
  have few : Fintype.card H.edges ≤ L.m ^ 1 := by
    simpa using le_trans (by have := L.card_edges_le H; omega) (L.p_le_ℓ.trans L.ℓ_le_m)
  have each (e) : |sgn (b e) * L.edgeMean (φ e) (ψ e) (r * sgn (b e)) - L.edgeGain * (r * φ e ⬝ᵥ ψ e)|
      ≤ 1 / (L.m : ℝ) ^ 46 := by
    refine le_of_eq_of_le ?_ (typical e).abs_edgeMean_sub_le
    cases b e
    · rw [← abs_neg]; exact congrArg _ (by rw [sgn_false]; ring)
    · rw [sgn_true, one_mul, mul_one]
  have bounded (e) : |L.edgeGain * (r * φ e ⬝ᵥ ψ e)| ≤ 1 :=
    calc _ = |L.edgeGain| * (|r * sgn (b e)| * |φ e ⬝ᵥ ψ e|) := by simp only [abs_mul, abs_sgn, mul_one]
      _ ≤ 1 / L.ν * (1 * L.ν) := by grw [L.abs_edgeGain_le, (typical e).strength, (typical e).overlap]
      _ = 1 := by simp [L.ν_pos.ne']
  refine (Real.abs_prod_sub_prod_le_sum _ (fun e _ => ?_) fun e _ => bounded e).trans (by crude [each])
  simpa only [abs_mul, abs_sgn, one_mul] using L.abs_edgeMean_le _ _ _

/-- So if the signals overlap little, the correlation is nearly proportional to the product of their inner products. -/
theorem abs_correlationGiven_sub_le (hφ : φ ∈ (H.signal L.m L.s).support) (hψ : ψ ∈ (H.signal L.m L.s).support)
    (overlap : ∀ e, |φ e ⬝ᵥ ψ e| ≤ L.ν) :
    |L.correlationGiven H φ ψ - L.runGain H * ∏ e, φ e ⬝ᵥ ψ e| ≤ 1 / (L.m : ℝ) ^ 40 := by
  have filtered : L.runGain H * ∏ e, φ e ⬝ᵥ ψ e
      = (filterLaw #H.edges L.ℓ (1 / L.n)).ex fun f => sgn f.2 * ∏ e, L.edgeGain * (f.1 * φ e ⬝ᵥ ψ e) := by
    rw [runGain, filterGain, ← Law.ex_const_mul, ← Law.ex_mul_const]
    simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe]
    exact Law.ex_congr _ fun f => by ring
  refine Law.abs_ex_sub_const_le _ fun b => ?_
  rw [filtered]
  refine (Law.abs_ex_sub_le _ fun _ => le_rfl).trans (Law.ex_le_const_support _ fun f hf => ?_)
  rw [← mul_sub, abs_mul, abs_sgn, one_mul]
  exact L.abs_prod_edgeMean_sub_le fun e => L.typical_of_overlap (real := true) hφ hψ hf (b e) (overlap e)

/-- For any two signals, the error is at most about the number of ways to choose a cell on each edge. -/
private theorem error_always_le (hφ : φ ∈ (H.signal L.m L.s).support) (hψ : ψ ∈ (H.signal L.m L.s).support) :
    |L.correlationGiven H φ ψ - L.runGain H * ∏ e, φ e ⬝ᵥ ψ e| ≤ 2 * (L.m : ℝ) ^ (2 * #H.edges) := by
  have inner (e) : |φ e ⬝ᵥ ψ e| ≤ (L.m : ℝ) ^ 2 :=
    calc _ ≤ ∑ c, |φ e c| * |ψ e c| := (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
      _ ≤ ∑ _c : L.Cell, (1 : ℝ) * 1 := by gcongr <;> exact Pattern.abs_signal_le ‹_› e _
      _ = _ := by simp [sq]
  calc _ ≤ |L.correlationGiven H φ ψ| + |L.runGain H| * ∏ e, |φ e ⬝ᵥ ψ e| := by
        rw [← abs_prod, ← abs_mul]; exact abs_sub _ _
    _ ≤ 1 + 1 * ∏ _e : H.edges, (L.m : ℝ) ^ 2 := by grw [abs_correlationGiven_le, abs_runGain_le, inner]
    _ ≤ _ := by
        rw [prod_const, card_univ, Fintype.card_coe, ← pow_mul]
        linarith [one_le_pow₀ (n := 2 * #H.edges) L.one_le_m]

/-! ## The correlation of a run -/

/-- A large overlap is too rare to matter, and Lemma 7.3(b) gives the mean product of the inner products. -/
theorem abs_ex_correlationGiven_sub_le (hψ : ψ ∈ (H.signal L.m L.s).support) :
    |((H.signal L.m L.s).ex fun φ => L.correlationGiven H φ ψ) - L.runGain H * ((L.s : ℝ) ^ 2 / L.m) ^ (L.v + 1)|
      ≤ 1 / L.m := by
  have rare : ((H.signal L.m L.s).pr fun φ => ¬∀ e, |φ e ⬝ᵥ ψ e| ≤ L.ν) ≤ L.p * (1 / L.m ^ (2 * #H.edges + 3)) := by
    simp only [not_forall, not_le]
    grw [L.pr_overlap_le hψ, L.tiny_le (e := 2 * #H.edges + 3) (by linarith [L.card_edges_le H, L.le_p])]
  rw [← Pattern.ex_signal_prod_signal L.nodes L.s_le_m hψ, ← Law.ex_const_mul]
  calc _ ≤ (H.signal L.m L.s).ex fun φ => |L.correlationGiven H φ ψ - L.runGain H * ∏ e, φ e ⬝ᵥ ψ e| :=
        Law.abs_ex_sub_le _ fun _ => le_rfl
    _ ≤ 1 / (L.m : ℝ) ^ 40 + 2 * (L.m : ℝ) ^ (2 * #H.edges) * (L.p * (1 / L.m ^ (2 * #H.edges + 3))) := by
        refine (ex_le_add_mul_pr (fun φ hφ => L.abs_correlationGiven_sub_le hφ hψ)
          fun φ hφ => (sub_le_self _ (by positivity)).trans (L.error_always_le hφ hψ)).trans ?_
        rw [Law.ex_const]
        gcongr
    _ = 1 / (L.m : ℝ) ^ 40 + 2 * L.p / (L.m : ℝ) ^ 3 := by rw [pow_add]; field_simp
    _ ≤ 1 / L.m := by crude

/-- The losses of all the edges together are well below the fourth root of `m`. -/
private theorem losses_le {k : ℕ} (few : 200 * k ≤ L.p) : 1 / √(√L.m) + 1 / L.m ≤ 1 / (L.n : ℝ) ^ (16 * k + 3) := by
  have room : (2 * L.n ^ (16 * k + 3)) ^ 4 ≤ L.m :=
    calc _ ≤ (L.n * L.n ^ (16 * k + 3)) ^ 4 := by gcongr; exact L.two_le_n
      _ = L.n ^ (64 * k + 16) := by ring
      _ ≤ L.m := by rw [m]; exact Nat.pow_le_pow_right L.n_pos (by have := L.le_p; omega)
  calc _ ≤ 1 / (2 * (L.n : ℝ) ^ (16 * k + 3)) + 1 / (2 * (L.n : ℝ) ^ (16 * k + 3)) := by
        gcongr
        · exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast room))
        · exact_mod_cast (Nat.le_self_pow four_ne_zero _).trans room
    _ = _ := by ring

variable (H)

/-- **Proposition 9.6.** A real run has E[a b] ≥ m^(-1/4). -/
theorem run_correlated : 1 / √(√L.m) ≤ (L.run H true).ex fun o => sgn o.2.1 * sgn o.2.2 := by
  rw [ex_run_eq]
  refine Law.const_le_ex_support _ fun ψ hψ => ?_
  calc 1 / √(√L.m) ≤ 1 / (L.n : ℝ) ^ (16 * #H.edges + 3) - 1 / L.m := by linarith [L.losses_le (L.card_edges_le H)]
    _ = 1 / (L.n : ℝ) ^ (16 * #H.edges + 2) * (1 / L.n) - 1 / L.m := by ring
    _ ≤ L.runGain H * ((L.s : ℝ) ^ 2 / L.m) ^ (L.v + 1) - 1 / L.m := by grw [L.le_mean_overlap, L.le_runGain]
    _ ≤ _ := by linarith [(abs_le.1 (L.abs_ex_correlationGiven_sub_le hψ)).1]

end PlantedClique.Params
