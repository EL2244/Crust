import AndGates.TwoInputs
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Basic

/-!
# The explicit function (Corollary 1.3)

A non-malleable extractor is a directional disperser, because a shift `x ↦ x + d` is an affine map without fixed points.
So Theorem 1.2 applies to the function of Li and Zhong.
-/

namespace AndGates

open Filter Real

/-- If a derivative of `f` is constant on a subspace, then `f (x + d)` determines `f x` there, which makes the error
at least one half. -/
theorem IsNonMalleableExtractor.isDirectionalDisperser {n k : ℕ} {κ ε : ℝ} {f : Vec n → 𝔽₂}
    (h : IsNonMalleableExtractor κ ε f) (hε : ε < 1 / 2) (hk : κ ≤ k) : IsDirectionalDisperser k f := by
  intro d hd F _ dim b
  by_contra! missed
  have close := h F (dim ▸ hk) (.id 𝔽₂ (Vec n) + .const 𝔽₂ _ d) (fun x => by simpa using hd) fun p => p.1 = p.2 - b
  have never : ((law fun x : F => (f x, f (x + d))).pr fun p => p.1 = p.2 - b) = 0 :=
    (unif F).pr_eq_zero fun x (eq : f x = f (x + d) - b) => missed x x.2 (by simp [fwdDiff, eq])
  have half (μ : Law 𝔽₂) : (((unif 𝔽₂).prod μ).pr fun p => p.1 = p.2 - b) = 1 / 2 := by
    rw [Law.pr_eq, Law.ex_prod, Law.ex_comm]
    simp [ex_unif]
  simp only [AffineMap.coe_add, Pi.add_apply, AffineMap.id_apply, AffineMap.const_apply, never, half] at close
  linarith [neg_le_of_abs_le close]

/-- **Corollary 1.3.** -/
theorem explicit_lower_bound : ExplicitLowerBound := by
  rintro ⟨f, c, ε, explicit, hε, extractor⟩
  obtain ⟨C, hC⟩ := exists_nat_ge c
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ logb 2 n ∧ C * logb 2 n + 1 ≤ n := by growth
  refine ⟨f, C + 1, explicit, ?_⟩
  filter_upwards [extractor, large] with n extractor ⟨log, small⟩
  have disperser : IsDirectionalDisperser ⌈C * logb 2 n⌉₊ (f n) :=
    extractor.isDirectionalDisperser hε (le_trans (by gcongr) (Nat.le_ceil _))
  have ceil := Nat.ceil_lt_add_one (a := C * logb 2 n) (by positivity)
  have gates : (3 * n : ℝ) ≤ 2 * (MC (f n) + ⌈C * logb 2 n⌉₊) := by
    exact_mod_cast disperser.gates (Nat.cast_le.1 (ceil.le.trans small))
  linarith

end AndGates
