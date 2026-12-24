import DegreeFalls.Curve.BinaryForms
import DegreeFalls.Curve.Budgets
import DegreeFalls.Curve.Interpolation
import DegreeFalls.Curve.Points
import DegreeFalls.Statements

/-!
# The examples from a curve (Section 6)

There are three *colours* of variables: `m` variables `x`, `n` variables `y`, and `w` auxiliary variables `z`, one for
each parity check. A point of the curve has a value in each colour, and so three linear forms `xₚ`, `yₚ` and `zₚ`.

1. `exists_goodPoints` chooses `N` conjugate points.
2. `exists_extension` solves the interpolation problem by the Horace method. This is where the inequalities (6.1), which
   we call the budgets, are spent.
3. By duality, the linear forms of each point are regular modulo the products of the others (`regular_formAt`).
4. So the `N` forms `xₚ yₚ + ζ zₚ` are regular (`exists_regular_products`).
5. Their span contains `N - w` binary forms in `x` and `y` alone (`regularUpTo_of_products`).
-/

namespace DegreeFalls
open Finset

namespace Curve
variable {K : Type} [Field K] [IsAlgClosed K] [Algebra 𝔽₂ K] [CharP K 2] [Algebra.Transcendental 𝔽₂ K]
  {size k : Colour → ℕ} {P Q : Finset K} {N M a b : ℕ} (hk : ∀ χ, Odd (k χ) ∧ 3 ≤ k χ)
include hk

/-- **Items 2 and 3.** If all degrees up to `(a, b)` are solvent, then the linear forms of each point are regular modulo
the products of any of the others. -/
theorem GoodPoints.regular_linear (points : GoodPoints k N P)
    (solvent : ∀ d ∈ colourDegreesUpTo a b, Solvent size k N d) {p : K} (hp : p ∈ P) (sub : Q ⊆ P) (notMem : p ∉ Q) :
    Regular (fun v => v.1.bidegree) Colour.bidegree (Set.Iic (a, b)) (pairIdeal (formAt size k) Q) (formAt size k p)
      univ := by
  have new (q) (hq : q ∈ Q) (χ) : phi k χ q ≠ phi k χ p :=
    (points.distinct χ).ne (sub hq) hp (ne_of_mem_of_not_mem hq notMem)
  have fewer : #Q < N := points.card ▸ card_lt_card ⟨sub, fun h => notMem (h hp)⟩
  refine regular_formAt new (fun d hd => (solvent d hd).lt_size (Nat.zero_lt_of_lt fewer)) fun d hd e he v₀ Ψ => ?_
  exact exists_extension hk (fun q hq => ⟨points.algebraic q (sub hq), points.nonzero q (sub hq)⟩)
    ((solvent d hd).budget fewer he) fun q hq => new q hq _

/-- **Items 4 and 5.** So `w + M` good points give `M` binary bilinear forms that are regular up to `(a, b)`. Here
`size` lists the numbers `m`, `n` and `w` of variables. -/
theorem GoodPoints.exists_regular (points : GoodPoints k (size .z + M) P)
    (solvent : ∀ d ∈ colourDegreesUpTo a b, Solvent size k (size .z + M) d) :
    ∃ f : Bilinears M (size .x) (size .y), f.RegularUpTo a b := by
  obtain ⟨ζ, products⟩ := exists_regular_products (ℓ := formAt size k) (P := P)
    (fun p χ => linearForm_mem_forms Colour.bidegree χ (phi k χ p)) (isLowerSet_Iic (a, b))
    fun _ hp _ => points.regular_linear hk solvent hp
  choose f expansion using fun m : Fin (size .x) × Fin (size .y) => points.expansion m.1 m.2
  exact ⟨_, regularUpTo_of_products (f := fun j m => f m j) points.card expansion products⟩

end Curve

open Curve in
/-- **Proposition 6.1.** Within the budgets, some `N - w` binary bilinear forms are regular up to `(a, b)`. -/
theorem examples_from_a_curve : ExamplesFromACurve := by
  intro m n a b kx ky w N ha hb oddx oddy hkx hky hw budgetx budgety budgetz
  have large := large_of_budget ha hb hkx hky hw budgetz
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hw.le
  have hk (χ) : (Odd (byColour kx ky (min kx ky) χ) ∧ 3 ≤ byColour kx ky (min kx ky) χ) ∧
      byColour kx ky (min kx ky) χ ≤ max kx ky := by
    rw [Nat.odd_iff] at oddx oddy ⊢
    cases χ <;> simp only [byColour] <;> omega
  -- The chosen points are algebraic, but the Horace method needs transcendental ones too.
  let K := AlgebraicClosure (RatFunc 𝔽₂)
  have : Algebra.Transcendental 𝔽₂ K :=
    ⟨_, (transcendental_algebraMap_iff (algebraMap (RatFunc 𝔽₂) K).injective).2 RatFunc.transcendental_X⟩
  obtain ⟨P, points⟩ := exists_goodPoints K (fun χ => ⟨Nat.le_of_succ_le (hk χ).1.2, (hk χ).2⟩) large
  rw [Nat.add_sub_cancel_left]
  exact points.exists_regular (size := byColour m n w) (fun χ => (hk χ).1)
    (solvent_of_budgets oddx.pos budgetx budgety budgetz)

end DegreeFalls
