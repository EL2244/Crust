import AffineExtractors.Sources
import Shared.Probability.Extractors.Basic

/-!
# A longer output

The transformation of Section 9.5. The output of an affine extractor is used as the seed of a linear seeded extractor on
the same source. For each value of the seed, fixing the linear output leaves an affine source on which the first
extractor still works. So the chance of that seed hardly depends on the linear output.
-/

namespace AffineExtractors

open Finset Module

variable {n m d k : ℕ} {ε δ : ℝ}

/-- The min-entropy of an affine source is its dimension. -/
theorem isSource_affineSource {U : Submodule 𝔽₂ (BitString n)} (x₀ : BitString n) (h : k ≤ finrank 𝔽₂ U) :
    (affineSource x₀ U).IsSource (fun x => x) k := Law.IsSource.mono (fun x => by
  classical
  rw [← Law.mass_def, mass_affineSource]
  split_ifs
  exacts [le_rfl, by positivity]) h

theorem IsAffineExtractor.lengthen {AExt : BitString n → BitString d} {LExt : BitString n → BitString d → BitString m}
    (h : IsAffineExtractor (k - m) ε AExt) (seeded : IsStrongExtractor LExt k δ)
    (linear : ∀ x x' y, LExt (x + x') y = LExt x y + LExt x' y) :
    IsAffineExtractor k (2 ^ d * ε + δ) fun x => LExt x (AExt x) := fun x₀ U hU => by
  classical
  set X := affineSource x₀ U with hX
  -- With an independent seed, the output is close to uniform.
  have fresh : Close δ ((X.prod (unif _)).map fun w => LExt w.1 w.2) (unif _) := by
    have := Close.map (seeded.uniformGiven (isSource_affineSource x₀ hU)) Prod.fst
    rwa [Law.map_map, Law.prod_map_fst] at this
  -- The chance of the seed `y` is about `2⁻ᵈ`, whatever the value of `LExt X y`.
  have one_seed (E : BitString m → Prop) (y) :
      (X.pr fun x => AExt x = y ∧ E (LExt x (AExt x))) ≤ (X.pr fun x => E (LExt x y)) / 2 ^ d + ε := by
    let A : BitString n →ₗ[𝔽₂] BitString m := (AddMonoidHom.mk' (LExt · y) (linear · · y)).toZModLinearMap 2
    have large : k - m ≤ finrank 𝔽₂ (U ⊓ LinearMap.ker A : Submodule 𝔽₂ _) :=
      Nat.sub_le_of_le_add (hU.trans (finrank_le_finrank_inf_ker_add A U))
    have fixed (x) (u : (U ⊓ LinearMap.ker A : Submodule 𝔽₂ _)) : LExt (x + u.val) y = LExt x y :=
      (linear ..).trans (add_eq_left.2 u.2.2)
    rw [Law.pr_eq X fun x => E (LExt x y), ← Law.ex_div_const, ← X.ex_const ε, ← Law.ex_add]
    conv_lhs => rw [hX, ← affineSource_bind (inf_le_left (b := LinearMap.ker A)), Law.pr_bind]
    refine X.ex_mono fun x => ?_
    split_ifs with hE
    · refine (Law.pr_mono _ fun _ => And.left).trans ?_
      simpa [pr_unif_eq] using (h x _ large).pr_le (· = y)
    · rw [affineSource, pr_law, Law.pr_eq_zero _ fun u ⟨seed, event⟩ => hE (by rwa [seed, fixed] at event)]
      simpa using (h x _ large).nonneg
  refine Close.trans (close_of_pr_le fun E => ?_) fresh
  calc (X.map fun x => LExt x (AExt x)).pr E
      = ∑ y, X.pr fun x => AExt x = y ∧ E (LExt x (AExt x)) := X.pr_eq_sum_fiber _ AExt
    _ ≤ ∑ y, ((X.pr fun x => E (LExt x y)) / 2 ^ d + ε) := sum_le_sum fun y _ => one_seed E y
    _ = ((X.prod (unif _)).map fun w => LExt w.1 w.2).pr E + 2 ^ d * ε := by
        simp [sum_add_distrib, Law.pr_prod', ex_unif, sum_div]

end AffineExtractors
