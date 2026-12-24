import LpnToLwe.Basic.Addition
import LpnToLwe.Basic.Indistinguishable

/-!
# Conditioning a pseudorandom distribution

A mixture can be pseudorandom although its parts are not, because their advantages may cancel. They cannot cancel if we
run the attacker on two independent samples from the same part and multiply the results, since this measures the
*square* of each advantage. So if two copies are pseudorandom together, one copy stays pseudorandom when we condition
on an event of noticeable probability.

The paper argues in this way in Lemma 18.6. We also do so where it passes through the search problem (Lemma 7.3).
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography

variable {X Θ : Type} {S : ℕ} {ε δ : ℝ} {ρ : Law Θ} {μ : Θ → Law X} {ν : Law X}

/-- The mean square of the advantage is a combination of the advantages of two tests on two copies. -/
theorem ex_advantage_sq_le [Bits X] (h : (ρ.bind fun θ => (μ θ).prod (μ θ)) ≈[2 * S + 1, ε] ν.prod ν) {D : X → F2}
    (hD : HasCirc D S) : (ρ.ex fun θ => ((μ θ).pr (D · = 1) - ν.pr (D · = 1)) ^ 2) ≤ 3 * ε := by
  have first : HasCirc (fun p : X × X => D p.1) S := hD.comp_proj (by fun_prop)
  have second : HasCirc (fun p : X × X => D p.2) S := hD.comp_proj (by fun_prop)
  have pr_first (π : Law X) : ((π.prod π).pr fun p => D p.1 = 1) = π.pr (D · = 1) :=
    congrArg (Law.pr · (D · = 1)) (Law.prod_map_fst π π)
  have pr_both (π : Law X) : ((π.prod π).pr fun p => D p.1 * D p.2 = 1) = π.pr (D · = 1) ^ 2 := by
    rw [sq, ← Law.pr_prod_and]
    exact Law.pr_congr _ fun p => (by decide : ∀ a b : F2, a * b = 1 ↔ a = 1 ∧ b = 1) _ _
  have one := (abs_le.1 (h _ (first.mono (by omega)))).1
  have both := (abs_le.1 (h _ ((first.mul second).mono (by omega)))).2
  simp only [Law.pr_bind, pr_first, pr_both] at one both
  simp only [sub_sq, Law.ex_add, Law.ex_sub, Law.ex_mul_const, Law.ex_const_mul, Law.ex_const]
  nlinarith [ν.pr_nonneg (D · = 1), ν.pr_le_one (D · = 1), h.nonneg]

/-- If two copies with the same hidden parameter `θ` look like two samples of `ν`, then one copy looks like `ν` even
when `θ` is conditioned on an event. -/
theorem AffIndist.cond [AddCommGroup X] (h : (ρ.bind fun θ => (μ θ).prod (μ θ)) ≋[2 * S + 1, ε] ν.prod ν)
    {E : Θ → Prop} (hE : 0 < ρ.pr E) (hδ : 0 ≤ δ) (likely : 3 * ε ≤ δ ^ 2 * ρ.pr E) :
    (ρ.cond E).bind μ ≋[S, δ] ν := by
  classical
  intro G _ _ add f hf D hD
  have two := h (G × G) (HasCirc.mono (AddsIn.prod add add) (by omega)) (fun p => (f p.1, f p.2))
    ((hf.comp Affine.id.fst).prodMk (hf.comp Affine.id.snd))
  let advantage (θ : Θ) := ((μ θ).map f).pr (D · = 1) - (ν.map f).pr (D · = 1)
  have small : (ρ.ex fun θ => advantage θ ^ 2) ≤ 3 * ε :=
    ex_advantage_sq_le (μ := fun θ => (μ θ).map f) (ν := ν.map f) two hD
  have : (ρ.cond E).ex advantage ^ 2 ≤ δ ^ 2 := by
    refine (Law.ex_sq_le _ _).trans ?_
    rw [Law.ex_cond hE, div_le_iff₀ hE]
    exact (ρ.ex_mono fun θ => by split_ifs; exacts [le_rfl, sq_nonneg _]).trans (small.trans likely)
  rw [Law.ex_sub, Law.ex_const] at this
  exact abs_le_of_sq_le_sq this hδ

end LpnToLwe
