import AaronsonAmbainis.Compatibility.Revealment
import AaronsonAmbainis.Statements.DisjointSupports

/-!
# A shallow tree that often finds zeros points to influential coordinates

The paper treats a distribution over polynomials as one function with vector values. Here the revealment lemma is applied
to each polynomial separately. The weights that it puts on the coordinates depend only on the tree, so the result can be
averaged afterwards, over any distribution.
-/

noncomputable section
namespace AaronsonAmbainis.Compatibility
open Finset Function

variable {Ω : ProductSpace} {β : Type} {d : ℕ} {D : ℝ}

/-! ## Real and imaginary parts -/

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by linarith [z.sq_norm_sub_sq_re]

theorem influence_eq_re_add_im (f : Ω → ℂ) (i : Ω.Coord) : influence f i =
    EfronStein.influence Ω.marginal (fun x => (f x).re) i + EfronStein.influence Ω.marginal (fun x => (f x).im) i := by
  have real (a : Ω → ℝ) : EfronStein.influence Ω.marginal a i =
      Ω.law.ex fun x => (a x - ∑ v, (Ω.marginal i).mass v * a (update x i v)) ^ 2 := by
    rw [ProductSpace.law, Law.ex_pi_update _ i]
    simp only [EfronStein.influence, Law.variance, update_idem, ← Law.ex_eq_sum_mass]
  simp [real, influence, norm_sq_eq, Law.ex_add]

/-! ## The weights -/

/-- Some weights on the coordinates, of sum at most `C`, give every function in `𝓕` a weighted influence of at least one.
Every distribution over `𝓕` then has an expected influence of at least `1 / C`. -/
def ShareInfluentialCoordinates (𝓕 : Set (Ω → ℂ)) (C : ℝ) : Prop :=
  ∃ w : Ω.Coord → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ C ∧ ∀ f ∈ 𝓕, 1 ≤ ∑ i, w i * influence f i

theorem sum_pr_queried_le {t : QueryTree Ω β} (depth : t.DepthAtMost D) (Z : Ω → Prop) :
    ∑ i, Ω.law.pr (fun x => Z x ∧ i ∈ t.queried x) ≤ Ω.law.pr Z * D := by
  classical
  simp only [Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_sum]
  refine Law.ex_mono _ fun x => ?_
  by_cases hx : Z x
  · simpa [hx] using (Nat.cast_le.2 (t.card_queried_le x)).trans (depth x)
  · simp [hx]

/-- Suppose that a tree of depth `D` outputs `b` at least half the time, and that all the polynomials in `𝓕` then vanish.
Such polynomials share influential coordinates. -/
theorem share_of_often_vanishing {𝓕 : Set (Ω → ℂ)} (unit : ∀ f ∈ 𝓕, IsUnitPolynomial d f) {t : QueryTree Ω β} {b : β}
    (depth : t.DepthAtMost D) (often : 1 / 2 ≤ Ω.law.pr (t.eval · = b))
    (vanish : ∀ f ∈ 𝓕, ∀ x, t.eval x = b → f x = 0) : ShareInfluentialCoordinates 𝓕 ((2 * d + 1) * D) := by
  have pos : 0 < Ω.law.pr (t.eval · = b) := by linarith
  refine ⟨fun i => (Ω.law.pr (fun x => t.eval x = b ∧ i ∈ t.queried x) + d * Ω.law.pr (i ∈ t.queried ·)) /
    Ω.law.pr (t.eval · = b), fun i => ?_, ?_, fun f hf => ?_⟩
  · exact div_nonneg (add_nonneg (Law.pr_nonneg _ _) (mul_nonneg d.cast_nonneg (Law.pr_nonneg _ _))) pos.le
  · obtain ⟨x⟩ := Ω.law.nonempty
    have nonneg : 0 ≤ d * D := mul_nonneg d.cast_nonneg ((Nat.cast_nonneg _).trans (depth x))
    have all : ∑ i, Ω.law.pr (i ∈ t.queried ·) ≤ D := by simpa using sum_pr_queried_le depth fun _ => True
    rw [← sum_div, div_le_iff₀ pos, sum_add_distrib, ← mul_sum]
    linarith [sum_pr_queried_le depth (t.eval · = b), mul_le_mul_of_nonneg_left all d.cast_nonneg,
      mul_le_mul_of_nonneg_left often nonneg]
  · have on_leaves (x) (hx : t.eval x = b) (z) (hz : z ∈ t.leaf x) : f z = 0 :=
      vanish f hf z ((QueryTree.eval_eq_of_mem_leaf hz).trans hx)
    have both := add_le_add
      (pr_vanishing_le ((unit f hf).degree.map _ Complex.add_re) fun x hx z hz => congrArg Complex.re (on_leaves x hx z hz))
      (pr_vanishing_le ((unit f hf).degree.map _ Complex.add_im) fun x hx z hz => congrArg Complex.im (on_leaves x hx z hz))
    simp only [← sum_add_distrib, ← mul_add, ← Law.ex_add, ← norm_sq_eq, ← influence_eq_re_add_im, (unit f hf).norm] at both
    simpa only [div_mul_eq_mul_div, ← sum_div, one_le_div pos, mul_one] using both

end AaronsonAmbainis.Compatibility
