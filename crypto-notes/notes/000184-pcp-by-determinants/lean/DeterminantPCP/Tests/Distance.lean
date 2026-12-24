import DeterminantPCP.Directions.Mixing
import DeterminantPCP.Tests.Interpolation

/-!
# A nonzero function is seldom zero

Lemma 7.1. Let `S` be the set where `f` is nonzero. A line through a point of `S` contains at most `d` zeros, so a step from
`S` nearly always lands in `S`. The lines mix, and therefore `S` fills almost all of the space.
-/

noncomputable section

namespace DeterminantPCP

variable {F X Y : Type} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- A step from a point where `f` is nonzero nearly always leads to another such point. -/
theorem le_pr_step_ne_zero [Fintype F] {H : Law X} {d : ℕ} {f : X → Y} (hf : ∀ h ∈ H.support, DegreeAlong F f d h) {x : X}
    (hx : f x ≠ 0) : 1 - d / Fintype.card F ≤ ((unif F).prod H).pr fun p => f (x + p.1 • p.2) ≠ 0 := by
  rw [Law.pr_prod']
  refine H.const_le_ex_support fun h hh => ?_
  have roots := pr_root_le (degreeAlong_iff.1 (hf h hh) x) (τ := 0) (by simpa using hx)
  simp only [ne_eq, Law.pr_not]
  linarith

theorem errorsSpread : ErrorsSpread := by
  intro F X Y _ _ _ _ _ _ _ H d f hH half nonzero
  let H' := H.cond (DegreeAlong F f d)
  let σ := (unif X).pr (f · ≠ 0)
  have low (h : X) (hh : h ∈ H'.support) : DegreeAlong F f d h := ((Law.mem_support_cond (by linarith)).1 hh).2
  have pos : 0 < σ := pr_unif_pos (Function.ne_iff.1 nonzero)
  have : σ * (1 - d / Fintype.card F) ≤ σ * ((1 + σ) / 2) := calc
    _ ≤ ((unif X).prod ((unif F).prod H')).pr fun p => f p.1 ≠ 0 ∧ f (p.1 + p.2.1 • p.2.2) ≠ 0 := by
      classical
      rw [Law.pr_prod, show σ = _ from Law.pr_eq _ _, ← Law.ex_mul_const]
      refine Law.ex_mono _ fun x => ?_
      split_ifs with hx
      · simpa only [one_mul, and_iff_right hx] using le_pr_step_ne_zero low hx
      · exact (zero_mul _).trans_le (Law.pr_nonneg _ _)
    _ ≤ σ ^ 2 + 1 / 4 / (1 / 2) * (σ * (1 - σ)) :=
      evadingDirectionsMix F X H' _ (by norm_num) (Evading.cond (Z := id) hH one_half_pos half).linear {x | f x ≠ 0}
    _ = _ := by ring
  rw [mul_div_assoc]
  linarith [le_of_mul_le_mul_left this pos, show σ = _ from (unif X).pr_not (f · = 0)]

end DeterminantPCP
