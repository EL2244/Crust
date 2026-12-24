import TweakableRounds.Patterns.Counting

/-!
# Collision patterns are unlikely (Section 8)

Here the inverse S-boxes are functions that do not depend on the layers, so each of the `r` collisions of a pattern contributes
its own factor. The sets `Λ` are counted a little more generously than in the paper, in the same way for all five types.
-/

noncomputable section
namespace TweakableRounds.Setting
open Finset Pattern

variable {τ : Setting} {layers : Law τ.Layers}

theorem finite_valid (τ : Setting) : {P : Pattern τ | P.Valid}.Finite :=
  (finite_toSet _).subset fun _ valid => Valid.mem_withRound valid

/-- All patterns, for all queries. -/
def patterns (τ : Setting) : Finset (Pattern τ) := τ.finite_valid.toFinset

theorem mem_patterns {P : Pattern τ} : P ∈ τ.patterns ↔ P.Valid := by simp [patterns]

/-- **Lemma 8.4.** The probability that a pattern is solved is at most the product of the bounds for its rounds. -/
theorem Admits.chance_le (admits : τ.Admits layers) {P : Pattern τ} (valid : P.Valid) :
    (layers.ex fun T => τ.sboxes.ex fun S => P.chance T S) ≤ P.bound := calc
  _ = τ.functions.ex fun f => τ.sboxes.ex fun S =>
        (layers.prod τ.restarts).pr fun z => P.Solution z.1 S (P.assignment z.1 f z.2) := by
    rw [layers.ex_comm, τ.functions.ex_comm]
    exact Law.ex_congr _ fun S => layers.ex_comm τ.functions _
  _ ≤ P.bound := Law.ex_le_const _ fun f => calc
    _ ≤ τ.sboxes.ex fun S =>
          (layers.prod τ.restarts).pr fun z => P.SolvedAbove S f P.c z ∧ P.Link z.1 S (P.assignment z.1 f z.2) :=
      Law.ex_mono _ fun _ => Law.pr_mono _ fun _ h =>
        ⟨⟨h.below, fun i hi => h.above i (mem_Ioc.1 hi).1 (mem_Ioc.1 hi).2⟩, h.link⟩
    _ ≤ τ.linkBound P.j P.e P.type * τ.sboxes.ex fun S => (layers.prod τ.restarts).pr (P.SolvedAbove S f P.c) :=
      pr_link_le f admits valid
    _ ≤ P.bound :=
      mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun S => pr_solvedAbove_le S f admits le_rfl valid.c_le) (linkBound_nonneg ..)

/-- **Proposition 8.5,** summed over `j`, `c` and `I`, and with a larger constant. -/
theorem Admits.sum_chance_le (admits : τ.Admits layers) :
    ∑ P ∈ τ.patterns, (layers.ex fun T => τ.sboxes.ex fun S => P.chance T S) ≤ 9 * τ.r * τ.q * (4 * τ.ε) ^ τ.r := by
  have geometric : ∑ c ∈ Icc 1 τ.r, (4 : ℝ) ^ (τ.r - c) = (4 ^ τ.r - 1) / (4 - 1) := by
    rw [← geom_sum_eq (by norm_num), ← Ico_add_one_right_eq_Icc, sum_Ico_reflect _ _ le_rfl]
    simp
  calc _ ≤ total τ.patterns := sum_le_sum fun P hP => admits.chance_le (mem_patterns.1 hP)
    _ ≤ total (univ.biUnion fun j : τ.ι => (Icc 1 τ.r).biUnion (withRound j)) :=
      sum_le_sum_of_subset_of_nonneg (fun P hP => (mem_patterns.1 hP).mem_withRound) fun P _ _ => P.bound_nonneg
    _ ≤ ∑ _j : τ.ι, ∑ c ∈ Icc 1 τ.r, 128 / 5 * τ.r * τ.ε ^ τ.r * 4 ^ (τ.r - c) :=
      total_biUnion_le fun j _ => total_biUnion_le fun _ => total_withRound_le j
    _ ≤ 9 * τ.r * τ.q * (4 * τ.ε) ^ τ.r := by
      have nonneg : 0 ≤ τ.r * τ.q * τ.ε ^ τ.r := mul_nonneg (by positivity) (pow_nonneg τ.ε_nonneg _)
      have : 0 ≤ τ.r * τ.q * τ.ε ^ τ.r * 4 ^ τ.r := mul_nonneg nonneg (by positivity)
      rw [sum_const, card_univ, ← q, nsmul_eq_mul, ← mul_sum, geometric, mul_pow]
      linarith

end TweakableRounds.Setting
