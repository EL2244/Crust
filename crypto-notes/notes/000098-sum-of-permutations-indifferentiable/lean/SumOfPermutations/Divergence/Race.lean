import SumOfPermutations.Divergence.Posterior

/-!
# An inverse query is a race (Section 12.1)

The simulator picks an input with probability `λ(F x) / ∑ λ(F x')`, and the denominator ties all the values of `F`
together. Written as the mean of `exp (τ - τ ∑ λ(F x'))` over the time `τ`, it becomes a product.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open Real (exp log)
variable {Γ : Graph} {P : Params Γ} {y : Γ.V}

namespace View
variable {s : View Γ}

theorem sum_candidates_inverse (s : View Γ) (y : Γ.V) (f : Entry Γ → ℝ) :
    ∑ e ∈ s.candidates (.inverse y), f e = ∑ x ∈ s.table.inputsᶜ, ∑ z, (f ⟨x, y, z⟩ + f ⟨x, Γ.mate y z, z⟩) := by
  rw [candidates, sum_filter, Entry.sum_eq, ← sum_subset (subset_univ s.table.inputsᶜ) fun x _ hx => by simp_all]
  refine sum_congr rfl fun x hx => sum_comm.trans (sum_congr rfl fun z _ => ?_)
  rw [← sum_filter, ← sum_pair (f := fun v => f ⟨x, v, z⟩) (Γ.mate_ne y z).symm]
  refine sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
  have mates : y = Γ.mate v z ↔ v = Γ.mate y z := by constructor <;> rintro rfl <;> simp
  simp [mem_compl.1 hx, mates, eq_comm (a := y) (b := v)]

/-- (12.2): given `F`, the density of the answer `e` at the time `τ`, relative to the clock. The factor `1/2` is for
the orientation. -/
def raceDensity (s : View Γ) (y : Γ.V) (F : Γ.X → Γ.Z) (e : Entry Γ) (τ : ℝ) : ℝ :=
  let rate := s.rate (.inr (.inverse y))
  (if e ∈ s.candidates (.inverse y) ∧ F e.input = e.color then 1 else 0) *
    (∏ x ∈ s.table.inputsᶜ.erase e.input, exp (-(τ * rate (F x)))) * (rate e.color / 2 * exp (τ - τ * rate e.color))

namespace Early
variable (hs : s.Early P)
include hs

theorem raceDensity_nonneg (y : Γ.V) (F : Γ.X → Γ.Z) (e : Entry Γ) (τ : ℝ) : 0 ≤ s.raceDensity y F e τ :=
  mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun _ _ => (Real.exp_pos _).le))
    (mul_nonneg (div_nonneg (hs.rate_nonneg _ _) zero_le_two) (Real.exp_pos _).le)

/-- The exact simulator chooses an input outside the table in proportion to its rate. -/
theorem chance_inverse (hy : y ∉ s.table.used) (F : Γ.X → Γ.Z) (e : Entry Γ) :
    s.table.chance F (.inverse y) e =
      (if e ∈ s.candidates (.inverse y) ∧ F e.input = e.color then s.rate (.inr (.inverse y)) e.color / 2 else 0) /
        ∑ x ∈ s.table.inputsᶜ, s.rate (.inr (.inverse y)) (F x) := by
  have L := Γ.L_pos
  have α : 0 < s.table.α y := by linarith [(hs.unused_ge hy).1]
  have β : 0 < s.β y := by linarith [(hs.unused_ge hy).2]
  have score (e : Entry Γ) : s.table.score F (.inverse y) e = 2 * Γ.L * s.table.α y / s.β y *
      if e ∈ s.candidates (.inverse y) ∧ F e.input = e.color then s.rate (.inr (.inverse y)) e.color / 2 else 0 := by
    simp only [Table.score, mem_candidates, and_assoc, rate]
    split_ifs with h
    · rw [show s.table.α e.vertex * s.table.α (Γ.mate e.vertex e.color) = s.table.α y * s.table.α (Γ.mate y e.color) by
        obtain rfl | rfl := Graph.mem_edge.1 h.1 <;> simp [mul_comm]]
      field_simp
    · rw [mul_zero]
  have new : ¬∃ old ∈ s.table, old.Answers (.inverse y) := mt Table.mem_used.2 hy
  rw [Table.chance, ite_eq_right new]
  simp only [score]
  rw [← mul_sum, mul_div_mul_left _ _ (by positivity)]
  congr 1
  simp only [ite_and]
  rw [sum_ite_mem, univ_inter, sum_candidates_inverse]
  exact sum_congr rfl fun x _ => by simp [sum_add_distrib]

/-- Averaged over the time, the race gives no answer more often than the exact simulator does. -/
theorem ex_raceDensity_le (hy : y ∉ s.table.used) (F : Γ.X → Γ.Z) (e : Entry Γ) :
    Γ.clock.ex (s.raceDensity y F e) ≤ s.table.chance F (.inverse y) e := by
  rw [hs.chance_inverse hy]
  unfold raceDensity
  have nonneg := hs.rate_nonneg (.inr (.inverse y))
  generalize s.rate (.inr (.inverse y)) = rate at *
  split_ifs with runs
  swap
  · simp
  rcases (nonneg e.color).eq_or_lt with zero | pos
  · simp [← zero]
  rw [← add_sum_erase _ _ (mem_compl.2 (mem_candidates.1 runs.1).2), runs.2]
  simp only [← Real.exp_sum, sum_neg_distrib, ← mul_sum]
  have rest_nonneg : 0 ≤ ∑ x ∈ s.table.inputsᶜ.erase e.input, rate (F x) := sum_nonneg fun _ _ => nonneg _
  generalize ∑ x ∈ s.table.inputsᶜ.erase e.input, rate (F x) = rest at *
  calc _ = Γ.clock.ex fun τ => rate e.color / 2 * exp (-((rate e.color + rest - 1) * τ)) := Law.ex_congr _ fun τ => by
        rw [one_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ rate e.color / 2 * (1 / (1 + (rate e.color + rest - 1))) := by
        rw [Law.ex_const_mul]
        exact mul_le_mul_of_nonneg_left (Γ.isClock.laplace _ (by linarith)) (by positivity)
    _ = _ := by rw [add_sub_cancel, mul_one_div]

end Early
end View

namespace Timed
variable {s : Timed Γ} {π : Matching Γ}

/-- The function `r(x, z) = w̃_x(z) λ(z)` of Proposition 12.4, for one orientation. -/
def inverseModel (s : Timed Γ) (y : Γ.V) (e : Entry Γ) : ℝ :=
  (s.beliefAt e.input).mass e.color * s.view.rate (.inr (.inverse y)) e.color / 2

/-- The logarithm of the factor by which the ideal density of `(e, τ)` differs from `r(e)`. -/
def timeFactor (s : Timed Γ) (y : Γ.V) (e : Entry Γ) (τ : ℝ) : ℝ :=
  τ - τ * s.view.rate (.inr (.inverse y)) e.color +
    ∑ x ∈ s.view.table.inputsᶜ.erase e.input, log (s.running (.inr (.inverse y)) τ x)

/-- The race, averaged over `F`. -/
theorem ex_raceDensity (fits : s.view.Fits π) (hy : y ∉ s.view.table.used) (τ : ℝ) (u : (Γ.X → Γ.Z) → ℝ) :
    (s.belief.ex fun F => s.view.raceDensity y F (π.answer (.inverse y)) τ * u F) =
      s.inverseModel y (π.answer (.inverse y)) * exp (s.timeFactor y (π.answer (.inverse y)) τ) *
        (s.after (.inr (.inverse y)) π τ).belief.ex u := by
  have posterior := belief_after (c := .inr (.inverse y)) fits τ (notMem_erase _ s.view.table.inputsᶜ)
    (erase_subset_erase _ fun x hx => mem_compl.2 (View.mem_fresh.1 hx).1)
  have color : π.color (π.answer (.inverse y)).input = (π.answer (.inverse y)).color :=
    congrArg Entry.color (Matching.answer_eq_iff.1 rfl).2
  simp only [Matching.subject, color] at posterior
  simp only [View.raceDensity, fits.answer_mem_candidates (a := .inverse y) (mt Table.mem_used.2 hy), true_and,
    mul_assoc (ite _ _ _ * _ : ℝ)]
  rw [posterior, Law.ex_const_mul, timeFactor, Real.exp_add, Real.exp_sum, inverseModel]
  simp only [Real.exp_log (s.running_pos _ _ _)]
  ring

/-- The mean of the time factor, in terms of the means and variances of the rates. -/
theorem Early.le_ex_timeFactor (hs : s.Early P) (y : Γ.V) {e : Entry Γ} (outside : e.input ∉ s.view.table.inputs) :
    let rate := s.view.rate (.inr (.inverse y))
    1 - (rate e.color - (s.beliefAt e.input).ex rate) +
        ∑ x ∈ s.view.table.inputsᶜ, ((s.beliefAt x).variance rate - (s.beliefAt x).ex rate) - 62 / Γ.L ^ 2 ≤
      Γ.clock.ex (s.timeFactor y e) := by
  intro rate
  have L := Γ.L_pos
  have range (x : Γ.X) (z : Γ.Z) : |rate z - (s.beliefAt x).ex rate| ≤ 1.07 / Γ.L := hs.view.abs_rate_sub_ex_le _ _ z
  have each := sum_le_sum fun x (_ : x ∈ s.view.table.inputsᶜ.erase e.input) =>
    Γ.isClock.le_ex_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) L.le)
      ((div_le_iff₀ L).2 (by linarith [Γ.L_ge P.n_ge])) (range x)
  rw [sum_sub_distrib, sum_erase_eq_sub (mem_compl.2 outside), sum_const, nsmul_eq_mul] at each
  have variance : (s.beliefAt e.input).variance rate ≤ (1.07 / Γ.L) ^ 2 :=
    Law.ex_le_const _ fun z => sq_le_sq.2 ((range _ z).trans (le_abs_self _))
  have runners : ((s.view.table.inputsᶜ.erase e.input).card : ℝ) * (49 * (1.07 / Γ.L) ^ 3) ≤ Γ.L * (49 * (1.07 / Γ.L) ^ 3) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (by positivity)
  have errors : (1.07 / Γ.L) ^ 2 + Γ.L * (49 * (1.07 / Γ.L) ^ 3) ≤ 62 / Γ.L ^ 2 := by
    rw [show (1.07 / Γ.L) ^ 2 + Γ.L * (49 * (1.07 / Γ.L) ^ 3) = (1.07 ^ 2 + 49 * 1.07 ^ 3) / Γ.L ^ 2 by field_simp]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  unfold timeFactor running
  rw [Law.ex_add, Law.ex_sub, Law.ex_mul_const, Γ.isClock.mean, Law.ex_sum]
  simp only [rate] at *
  linarith

end Timed

end SumOfPermutations
