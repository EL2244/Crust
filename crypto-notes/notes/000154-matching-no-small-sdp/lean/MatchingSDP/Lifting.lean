import MatchingSDP.Lifting.HighDegree
import MatchingSDP.Lifting.SumOfSquares

/-!
# From degree to psd rank (Section 5.6)

The paper runs its argument twice, once for the matching gadget and once for the index gadget. Here it is one theorem,
about any gadgets that hide their bits.

* `Lifting/Rescaling` turns the size of a factorization into a bound on norms. Nowhere else does the size enter.
* `Lifting/SquareRoots` and `Lifting/Alternation` alternate averages with square roots, one gadget at a time.
* `Lifting/SumOfSquares` reads off a sum of squares whose terms of high degree are small.
* `Lifting/HighDegree` shows that a pseudo-expectation is almost nonnegative on such a sum.
-/

namespace MatchingSDP

variable {V E Key Table : Type} [Fintype V] [Fintype E] [Finite Key] [Nonempty Key] [Finite Table] {d k : ℕ}
  {α γ Λ ρ μ η : ℝ} {pE : ((E → Bool) → ℝ) →ₗ[ℝ] ℝ}

/-- The tables that encode the assignment `z` under the keys `φ`. Independently for each node `u`, its gadget hides the
values of its variables `var u`. -/
noncomputable def encoding (g : V → Gadget Key Table d) (var : V → Fin d → E) (φ : V → Key) (z : E → Bool) :
    Law (V → Table) :=
  .pi fun u => (g u).encode (φ u) (z ∘ var u)

/-- **The lifting theorem.** The rows of `S` are tuples of tables and its columns are tuples of keys. Average a column
over the rows that encode `z`. If a pseudo-expectation believes that this function of `z` is negative, whatever the
column, then `S` has large psd rank. The gain `Λ^(k+1)` beats the loss `(4^d ρ)^v` if `k` is linear in `v` and `Λ` is a
large constant. -/
theorem lifting (g : V → Gadget Key Table d) (var : V → Fin d → E) (S : Matrix (V → Table) (V → Key) ℝ)
    (hides : ∀ u, (g u).Hides α γ) (hΛ : 1 ≤ Λ) (hρ : roundCost d α γ Λ ≤ ρ)
    (pseudo : IsPseudoExpectation pE (d * k)) (bounded : ∀ T, |pE (Cube.chi T)| ≤ 1)
    (hμ : 0 < μ) (entries : ∀ x φ, S x φ ≤ μ)
    (negative : ∀ φ, (pE fun z => (encoding g var φ z).ex (S · φ)) ≤ -η) :
    PsdRankAtLeast S (η * Λ ^ (k + 1) / ((4 ^ d * ρ) ^ Fintype.card V * μ)) := by
  classical
  intro r factors
  have Λ₀ : 0 < Λ := one_pos.trans_le hΛ
  have ρ₀ : 0 ≤ ρ := roundCost_nonneg.trans hρ
  obtain ⟨φ, H, psd, small, identity⟩ := exists_sum_of_squares Λ₀.ne' hρ g hides factors hμ entries
  have : η ≤ (4 ^ d) ^ Fintype.card V * (ρ ^ Fintype.card V * r * μ / Λ ^ (k + 1)) := by
    refine neg_le_neg_iff.1 ((pseudo.almost_nonneg bounded hΛ var psd small).trans ?_)
    simpa only [encoding, identity, term] using negative φ
  refine div_le_of_le_mul₀ (by positivity) r.cast_nonneg ((le_div_iff₀ (by positivity)).1 (this.trans_eq ?_))
  rw [mul_pow]
  ring

end MatchingSDP
