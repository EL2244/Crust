import Tanner.Statements
import Tanner.Twists.Code
import Tanner.Twists.Expansion
import Tanner.Twists.Order

/-!
# Products of Frobenius twists (Theorem A.1)

The second construction is independent of the first. Its coordinates are the elements of a `2`-group `G` of periodic
matrices, with a local code on every coset of three Heisenberg subgroups (`Twists/Group.lean`, `Twists/Code.lean`).

**The distance.** Each local code leaves some of the binary digits of its exponents unused (`Digits`), so a product
of twists has low degree on every coset (`LocalCodes`). Its support therefore nearly fills every coset that it meets,
and by Garland's method such a set nearly fills the group (`Expansion`).

**The rate.** A product of minors satisfies the local constraints (`Minors`). Yet its total degree is nearly the
largest possible, so it has a nonzero sum over a subgroup of constant index (`LeadingMonomial`, `NonzeroSum`). On a
`2`-group, the translates of such a function are linearly independent (`Translates`).
-/

namespace Tanner
open Fintype Twists

/-- **Theorem A.1.** -/
theorem products_of_twists : ProductsOfTwists := by
  classical
  intro r ε hε
  -- Runs of L unused digits make the local distance at least 1 - ε / 4.
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (48 * r / ε) (one_lt_two (α := ℝ))
  have small : 4 * (12 * r / 2 ^ L) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).1 hL]
  obtain ⟨e₀, partition⟩ := exists_sharesRuns r L
  refine ⟨e₀ + 8, fun e he F _ _ hF => ?_⟩
  have : NeZero e := ⟨by omega⟩
  have largeField : 2 ^ 8 ≤ card F := hF ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
  obtain ⟨J, hJ⟩ := partition e (by omega)
  obtain ⟨w, lowDensity⟩ := exists_isLowDensity_code F J
  refine ⟨w, fun ν hν => ?_⟩
  refine ⟨group F (3 * ν), inferInstance, code F (3 * ν) J, card_group ν, le_rate_code hF, lowDensity _, ?_⟩
  -- The support of a nonzero product is saturated, and so it is large.
  intro s f hf nonzero
  calc (1 - ε) * card (group F (3 * ν))
    _ ≤ (1 - 4 * (12 * r / 2 ^ L)) * card (group F (3 * ν)) := by gcongr
    _ ≤ {g | f g ≠ 0}.ncard := (saturated_support hF hJ hf).large (by omega) largeField (Function.ne_iff.1 nonzero)
    _ = hammingNorm f := by rw [hammingNorm_eq_ncard]

end Tanner
