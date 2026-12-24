import Foundations.Prob.Indist

/-! Error probabilities of tests, and predictors obtained from distinguishers. -/

noncomputable section

namespace Pke

variable {α Ω : Type} [Bits α] [Finite Ω] [Nonempty Ω] {s : ℕ} {δ : ℝ}

/-- For laws `δ`-indistinguishable at size `s`, a test of size `s` errs on the first with probability at most
`δ` more than on the second. -/
theorem Indist.pr_ne {μ ν : Law α} (h : μ ≈[s, δ] ν) {D : α → F2} (hD : HasCirc D s) (b : F2) :
    (μ.pr fun a => D a ≠ b) ≤ (ν.pr fun a => D a ≠ b) + δ := by
  simp only [ne_eq, Law.pr_not]
  linarith [(abs_le.1 (h.accept hD b)).1]

/-- From a bit whose law is close to `γ (x + e)`, where `e` is a random bit, one can predict `x`. -/
theorem exists_predict (γ : F2 → Law F2) : ∃ σ : F2, ∀ (x : F2) (B : F2 → Ω → F2) (δ : ℝ),
    (∀ e, law (B e) ≈[0, δ] γ (x + e)) → 1 / 2 + |(γ 1).pr (· = 1) - (γ 0).pr (· = 1)| / 2 - δ ≤
      (unif (F2 × Ω)).pr fun p => B p.1 p.2 + (p.1 + σ) = x := by
  have zero (μ : Law F2) : (μ.pr fun b => b ≠ 0) = μ.pr (· = 1) :=
    congrArg _ (funext fun b => propext (by revert b; decide))
  have solve : ∀ b e σ x : F2, b + (e + σ) = x ↔ b = x + e + σ := by decide
  have key (σ x : F2) (B : F2 → Ω → F2) (δ : ℝ) (h : ∀ e, law (B e) ≈[0, δ] γ (x + e)) :
      1 - ((γ 0).pr (· ≠ σ) + (γ 1).pr (· ≠ 1 + σ)) / 2 - δ ≤
        (unif (F2 × Ω)).pr fun p => B p.1 p.2 + (p.1 + σ) = x := by
    have one (e : F2) : 1 - (γ (x + e)).pr (· ≠ x + e + σ) - δ ≤ (unif Ω).pr fun ω => B e ω + (e + σ) = x := by
      have := (h e).pr_ne IsProj.id.hasCirc (x + e + σ)
      simp only [ne_eq, Law.pr_not, pr_law, solve] at this ⊢
      linarith
    rw [unif_prod, Law.pr_bind]
    refine le_trans (le_of_eq ?_) ((unif F2).ex_mono one)
    change _ = (law fun e => x + e).ex fun t => 1 - (γ t).pr (· ≠ t + σ) - δ
    rw [law_add_left, ex_unif_F2, zero_add]
    ring
  rcases le_total ((γ 0).pr (· = 1)) ((γ 1).pr (· = 1)) with h | h
  · refine ⟨0, fun x B δ hB => le_trans (le_of_eq ?_) (key 0 x B δ hB)⟩
    rw [abs_of_nonneg (sub_nonneg.2 h), zero, add_zero, Law.pr_not]
    ring
  · refine ⟨1, fun x B δ hB => le_trans (le_of_eq ?_) (key 1 x B δ hB)⟩
    rw [abs_of_nonpos (sub_nonpos.2 h), CharTwo.add_self_eq_zero, zero, Law.pr_not]
    ring

end Pke
