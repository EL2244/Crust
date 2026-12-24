import ShannonKEM.Quantum.Solver.Affording
import ShannonKEM.Quantum.Solver.Selections
/-!
# A test that reacts to syndromes gives a solver

If the test reacts to the syndromes of a family of vectors, on average, then the mean gain of a selection
is that reaction times the fraction `π` of all vectors that lie in the family. This is what the solver
needs, unless its walks linger on many selections that raise the rate by just less than its threshold.
But then a slightly lower threshold turns those selections into gains.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Function
set_option exponentiation.threshold 512
variable {ι ν Φ : Type} [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype Φ] {t : ℕ}

/-- Up to `x`, a rise is worth nearly its excess over the threshold. -/
theorem capped_le_gain {ρ τ x Δ : ℝ} (ρ0 : 0 ≤ ρ) (τ0 : 0 ≤ τ) (x0 : 0 ≤ x) :
    max (min Δ x - τ) 0 / (1 + ρ * x) ≤ gain ρ τ Δ :=
  (le_saturate ρ0 (le_max_right ..)
    (mul_le_mul_of_nonneg_left (max_le (by linarith [min_le_right Δ x]) x0) ρ0)).trans
  (saturate_mono ρ0 (le_max_right ..) (max_le_max (sub_le_sub_right (min_le_left ..) τ) le_rfl))

/-- With a lower threshold, each doubtful selection gains something. -/
theorem gain_of_lower {Sel : Type} (μ : Law Sel) (Δ : Sel → ℝ) {ρ τ y : ℝ} (ρ0 : 0 ≤ ρ) (y0 : 0 ≤ y)
    (below : y ≤ τ) (linear : ρ * y ≤ 1) :
    μ.ex (fun σ => gain ρ τ (Δ σ)) + y / 101 * μ.pr (fun σ => Doubtful τ (Δ σ)) ≤
      μ.ex fun σ => gain ρ (89 / 100 * τ) (Δ σ) := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
  refine μ.ex_mono fun σ => ?_
  split_ifs with h
  · have : y / 100 / (1 + 1 / 100) ≤ gain ρ (89 / 100 * τ) (Δ σ) :=
      (le_saturate ρ0 (by positivity) (by linarith)).trans
        (saturate_mono ρ0 (by positivity) (le_max_of_le_left (by linarith [h.1])))
    rw [gain_eq_zero h.2]
    exact le_of_eq_of_le (by ring) this
  · rw [mul_zero, add_zero]
    exact saturate_mono ρ0 (le_max_right ..) (max_le_max (by linarith) le_rfl)

/-- **A test that reacts to syndromes gives a solver**, which works for every set of errors.

The solver has `n = |ν|` columns, of which it selects `|ι|`. A selection shows the test a member of the
family `Φ` with probability `π`, and is complete with probability at most `πc`. The test's reaction counts
only between `τ` and `x`. Dropping a selection wastes up to `batch - 1` runs, which the solver trades
against the share `η` of its time that it spends on a selection that has already proved itself. Single
runs have `η = waste = 0` and `x = 1`. -/
theorem exists_solver [Nonempty Φ] {f : Φ → Sparse ι t} (hf : Injective f) {ideal : Bits ι → ℝ}
    (ideal_mem : ∀ e, 0 ≤ ideal e ∧ ideal e ≤ 1) {a π πc ε fail N u τ x η waste : ℝ} {batch : ℕ}
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (fits : Fintype.card ι ≤ Fintype.card ν)
    (columns : 2 ^ 17 ≤ Fintype.card ν ∧ Fintype.card ν ≤ 2 ^ 19)
    (hπ : π = Fintype.card Φ / (Fintype.card ν).choose t) (rarer : Fintype.card ν * π ≤ 1 / 2 ^ 12)
    (hπc : (Fintype.card ι).choose t / (Fintype.card ν).choose t ≤ πc) (rare : πc ≤ 1 / 2 ^ 8)
    (ε_large : (1 / 2) ^ 400 ≤ ε) (fail0 : 0 ≤ fail) (N0 : 0 < N)
    (size : (353 / 1000 + 7 / 2 * πc + 280 * (Fintype.card ν * π)) / N +
      (2 ^ 22 + 2 ^ 44 * πc) * (ε + fail) ≤ π * u)
    (τ0 : 0 < τ) (visible : u * (a * (1 - a) + 2 * (1 - a) * τ) ≤ τ ^ 2)
    (batch0 : 0 < batch) (η0 : 0 ≤ η) (waste0 : 0 ≤ waste) (trade : (batch - 1) * x ≤ η * waste)
    (reacts : u * (1 + η) * (a * (1 - a) / τ + 2 * (1 - a) + 2 * waste) <
      (unif Φ).ex fun φ => max (min (ideal (f φ).1 - a) x - τ) 0) :
    ∃ (T : Plan) (μ : Law (ι ↪ ν)), T.batch = batch ∧ T.Below (2 ^ 400) ∧ T.runs (Fintype.card ν) ≤ N ∧
      ∀ (e : Sparse ν t) {Ω : Type} [Finite Ω] [Nonempty Ω] {rate : (ι ↪ ν) → Ω → ℝ} {resampled},
        AccurateRates ε fail a (e.1 · = 1) (idealRate a ideal e.1) rate resampled → ∀ σ,
        1 / 2 ≤ (unif Ω).ex fun ω => T.outputs μ σ (rate · ω) (resampled · ω) (e.1 · = 1) := by
  classical
  obtain ⟨μ, mean⟩ := exists_selection (t := t) fits a ideal
  obtain ⟨e₀⟩ : Nonempty (Sparse ν t) := by
    have : 0 < Fintype.card (Sparse ι t) := Fintype.card_pos_iff.2 ⟨f (Classical.arbitrary Φ)⟩
    rw [card_sparse] at this
    exact Fintype.card_pos_iff.1 (by rw [card_sparse]; exact this.trans_le (Nat.choose_le_choose t fits))
  have all : (0 : ℝ) < (Fintype.card ν).choose t :=
    Nat.cast_pos.2 (by rw [← card_sparse]; exact Fintype.card_pos_iff.2 ⟨e₀⟩)
  have affords : Affords (Fintype.card ν) π πc ε fail N u :=
    ⟨columns, ⟨hπ ▸ div_pos (Nat.cast_pos.2 Fintype.card_pos) all, rarer⟩,
      ⟨le_trans (by positivity) hπc, rare⟩, ⟨ε_large, fail0⟩, N0, size⟩
  have u0 := affords.u_pos
  have π0 := affords.good.1
  clear size ε_large rarer
  -- The number `K` of runs that show a change by `τ`, and the number `ρ` of further walks.
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 ≤ K ∧ a * (1 - a) + 2 * (1 - a) * τ = K * τ ^ 2 :=
    have := sub_nonneg.2 a1
    ⟨(a * (1 - a) + 2 * (1 - a) * τ) / τ ^ 2, by positivity, by field_simp⟩
  rw [show a * (1 - a) / τ + 2 * (1 - a) = K * τ by field_simp; linarith only [hK]] at reacts
  have uK : u * K ≤ 1 :=
    le_of_mul_le_mul_right (by rw [hK] at visible; linarith only [visible]) (pow_pos τ0 2)
  have bound0 : 0 ≤ u * (1 + η) * (K * τ + 2 * waste) := by positivity
  have room : u * (1 + η) * (K * τ + 2 * waste) < min (1 - a) x - τ :=
    (lt_max_iff.1 (reacts.trans_le (Law.ex_le_const _ fun φ => max_le_max (sub_le_sub_right
      (min_le_min (sub_le_sub_right (ideal_mem _).2 a) le_rfl) τ) le_rfl))).resolve_right bound0.not_gt
  have le_one : a + τ ≤ 1 := by linarith only [room, bound0, min_le_left (1 - a) x]
  replace room : u * (1 + η) * (K * τ + 2 * waste) < x := by
    linarith only [room, τ0, min_le_right (1 - a) x]
  have x0 := bound0.trans_lt room
  obtain ⟨ρ, ρ0, rfl⟩ : ∃ ρ, 0 ≤ ρ ∧ η = ρ * x := ⟨η / x, by positivity, by field_simp⟩
  replace trade : batch - 1 ≤ ρ * waste := le_of_mul_le_mul_right (by linarith only [trade]) x0
  have step : 0 ≤ u * K * τ := by positivity
  have wasted := mul_nonneg u0.le waste0
  replace room : ρ * (u * K * τ) + 2 * (ρ * (u * waste)) ≤ 1 :=
    le_of_mul_le_mul_right (by linarith only [room, step, wasted]) x0
  have linear : ρ * (u * K * τ) ≤ 1 := by linarith only [room, mul_nonneg ρ0 wasted]
  have ubatch : u * batch ≤ 2 := by
    linarith only [room, mul_nonneg ρ0 step, mul_le_mul_of_nonneg_left trade u0.le, uK,
      mul_le_mul_of_nonneg_left (one_le_of_visible τ0 a0 le_one hK.le).2 u0.le]
  -- What a random selection brings, for any errors `e`.
  have mem (e : Bits ν) σ : 0 ≤ idealRate a ideal e σ ∧ idealRate a ideal e σ ≤ 1 := by
    unfold idealRate; split_ifs; exacts [ideal_mem _, ⟨a0, a1⟩]
  have few (e : Sparse ν t) : μ.pr (fun σ => 0 < idealRate a ideal e.1 σ - a) ≤ πc := by
    rw [Law.pr_eq, mean e (fun Δ => if 0 < Δ then 1 else 0) (ite_eq_right (lt_irrefl _))]
    refine le_trans (div_le_div_of_nonneg_right ?_ all.le) hπc
    refine (sum_le_sum (g := fun _ => 1) fun _ _ => by split_ifs <;> norm_num).trans_eq ?_
    rw [sum_const, card_univ, card_sparse, nsmul_eq_mul, mul_one]
  have gains (e : Sparse ν t) :
      π * (u * (K * τ + 2 * waste)) ≤ μ.ex fun σ => gain ρ τ (idealRate a ideal e.1 σ - a) :=
    calc _ ≤ π * (unif Φ).ex fun φ => gain ρ τ (ideal (f φ).1 - a) := by
          refine mul_le_mul_of_nonneg_left
            (le_trans ?_ (Law.ex_mono _ fun _ => capped_le_gain ρ0 τ0.le x0.le)) π0.le
          rw [Law.ex_div_const, le_div_iff₀ (by positivity)]
          linarith only [reacts]
      _ = (∑ g ∈ univ.map ⟨f, hf⟩, gain ρ τ (ideal g.1 - a)) / (Fintype.card ν).choose t := by
          rw [sum_map, sum_eq_card_mul_ex_unif, hπ, div_mul_eq_mul_div]
          rfl
      _ ≤ _ := by
          rw [mean e _ (gain_eq_zero τ0.le)]
          exact div_le_div_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => gain_nonneg ρ0 ..) all.le
  obtain ⟨F, doubtful⟩ : ∃ F, ∀ e : Sparse ν t,
      μ.pr (fun σ => Doubtful τ (idealRate a ideal e.1 σ - a)) = F :=
    ⟨_, fun e => (Law.pr_eq _ _).trans (mean e (fun Δ => if Doubtful τ Δ then 1 else 0)
      (ite_eq_right fun h => by linarith only [h.1, τ0]))⟩
  have unit := mul_nonneg π0.le step
  rcases le_total F (1 / 600000) with seldom | often
  · obtain ⟨T, size, short, runs, solves⟩ := affords.exists_plan a0 τ0 le_one hK.le ρ0 batch0
      ⟨by linarith only [uK], by linarith only [linear], ubatch⟩ waste0 trade
    refine ⟨T, μ, size, short, runs, fun e _ _ _ _ _ R => solves μ R (mem _) (few e) ?_⟩
    rw [doubtful]
    linarith only [gains e, mul_le_mul_of_nonneg_left seldom unit, unit]
  · obtain ⟨T, size, short, runs, solves⟩ := affords.exists_plan (τ := 89 / 100 * τ)
      (K := (100 / 89) ^ 2 * K) a0 (by positivity) (by linarith only [le_one, τ0])
      (by linarith only [hK, mul_nonneg (sub_nonneg.2 a1) τ0.le]) ρ0 batch0
      ⟨by linarith only [uK], by linarith only [linear], ubatch⟩ waste0 trade
    refine ⟨T, μ, size, short, runs, fun e _ _ _ _ _ R => solves μ R (mem _) (few e) ?_⟩
    have still : μ.pr (fun σ => Doubtful (89 / 100 * τ) (idealRate a ideal e.1 σ - a)) ≤ 1 / 2 ^ 8 :=
      (μ.pr_mono fun σ h => lt_trans (by positivity) h.1).trans ((few e).trans rare)
    linarith only [gains e, mul_le_mul_of_nonneg_left still unit, step,
      mul_le_mul_of_nonneg_left (often.trans (doubtful e).ge) step,
      mul_le_mul_of_nonneg_right affords.π_le step, gain_of_lower μ (idealRate a ideal e.1 · - a) ρ0 step
        (mul_le_of_le_one_left τ0.le uK) linear]

end ShannonKEM.KEM.Solver
