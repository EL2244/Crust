import DegreeFalls.MinRank.Definitions
import DegreeFalls.Regularity.Grading

/-!
# From multidegrees to bidegrees
-/

namespace DegreeFalls.MinRank
open Finset

variable {K r κ : ℕ}

/-- The bidegree of a multidegree: the degree in `x`, and the total degree in the kernel vectors. -/
def toBidegree : Multidegree κ →+ ℕ × ℕ where
  toFun d := (d.1, ∑ j, d.2 j)
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

theorem toBidegree_apply (d : Multidegree κ) : toBidegree d = (d.1, ∑ j, d.2 j) := rfl

theorem toBidegree_mono : Monotone (toBidegree (κ := κ)) :=
  monotone_fst.prodMk (g := fun d : Multidegree κ => ∑ j, d.2 j) (Fintype.sum_mono.comp monotone_snd)

theorem toBidegree_unknown (v : Unknown K r κ) : toBidegree (Unknown.degree v) = bidegree v := by
  cases v <;> simp [toBidegree_apply, Unknown.degree, bidegree]

theorem toBidegree_degree (s : Finset (Unknown K r κ)) : toBidegree (degree Unknown.degree s) = degree bidegree s := by
  simp only [degree, map_sum, toBidegree_unknown]

end DegreeFalls.MinRank
