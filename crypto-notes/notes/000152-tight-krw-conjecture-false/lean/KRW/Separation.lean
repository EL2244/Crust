import KRW.Statements
import KRW.Towers.Deep
import KRW.Inversion.Language
import KRW.Logarithmic.Implications

/-!
# Every form of the conjecture separates `P` from `NC¹` (Section 6)

The paper's problem in `P` is the evaluation of a tower. Here it is inversion itself, which each form has already been shown to
make deep.
-/

namespace KRW

open Complexity Filter

/-- If `P ⊆ NC¹`, then `Δ(u) = O(u)`. -/
theorem Δ_linear (h : P ⊆ NC 1) : ∃ C : ℕ, ∀ᶠ u : ℕ in atTop, Δ .depth u ≤ C * u := by
  obtain ⟨c, circuits⟩ := h inversion_mem_P
  have grows : Tendsto (fun u : ℕ => (2 ^ u + 1) * (2 ^ u + 1)) atTop atTop :=
    tendsto_atTop_mono (fun u => (Nat.le_succ_of_le u.lt_two_pow_self.le).trans (Nat.le_mul_self _)) tendsto_id
  refine ⟨8 * c, ?_⟩
  filter_upwards [grows.eventually circuits, eventually_ge_atTop 1] with u circuit one
  obtain ⟨F, -, depth, eval⟩ := circuit.inFormula
  have side : 2 ^ u + 1 ≤ 2 ^ (2 * u) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have log : ((2 ^ u + 1) * (2 ^ u + 1)).log2 ≤ 2 * u + 2 * u := by
    rw [Nat.log2_eq_log_two, ← Nat.log_pow one_lt_two (2 * u + 2 * u), pow_add]
    exact Nat.log_mono_right (Nat.mul_le_mul side side)
  have depth : F.depth ≤ 8 * c * u := by rw [pow_one] at depth; nlinarith [Nat.mul_le_mul_left c log]
  refine (Δ_le_inversion _ u).trans ?_
  rw [← eval]
  exact (Measure.of_le_cost F).trans ((Measure.cost_le_depth F).trans (by exact_mod_cast depth))

/-- The secure case implies `P ⊄ NC¹`. -/
theorem Secure.separates {M : Measure} {θ : ℝ} (secure : Secure M θ) (h0 : 0 < θ) (h1 : θ ≤ 1) : ¬ P ⊆ NC 1 := by
  intro h
  obtain ⟨C, linear⟩ := Δ_linear h
  have grows : Tendsto (fun m : ℕ => ⌈(m : ℝ) ^ θ⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop)
  obtain ⟨m, deep, shallow, one⟩ := ((secure.depth (C + 1)).and ((grows.eventually linear).and (eventually_ge_atTop 1))).exists
  have one : (1 : ℝ) ≤ m := by exact_mod_cast one
  have small : (⌈(m : ℝ) ^ θ⌉₊ : ℝ) ≤ m := Nat.cast_le.2 (Nat.ceil_le.2 (Real.rpow_le_self_of_one_le one h1))
  linarith [mul_le_mul_of_nonneg_left small C.cast_nonneg]

theorem open_forms_separate : OpenFormsSeparate := by
  refine ⟨fun weak => weak.secure.separates (by norm_num) (by norm_num), fun M a c conjecture => ?_⟩
  simp only [← Real.rpow_natCast] at conjecture
  obtain ⟨θ, h0, h1, secure⟩ := conjecture.doubling.secure one_lt_two
  exact secure.separates h0 h1.le

theorem SelfComposition.separates {M : Measure} (h : SelfComposition M .total) : ¬ P ⊆ NC 1 :=
  let ⟨_, h0, h1, secure⟩ := h.secure; secure.separates h0 h1.le

theorem EveryInner.separates {M : Measure} (h : EveryInner M .total) : ¬ P ⊆ NC 1 :=
  h.secure.separates (by norm_num) (by norm_num)

theorem weaker_hypotheses_separate : WeakerHypothesesSeparate := fun M => by
  simp only [List.forall_mem_cons]
  exact ⟨(·.separates), (·.selfComposition.separates), (·.separates), (·.minimum.selfComposition.separates),
    (·.everyInner.separates), nofun⟩

end KRW
