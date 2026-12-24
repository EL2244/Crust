import LubyRackoffSix.Rounds

/-!
# The quantities in Proposition 6.2

The four middle rounds must map `(a i, l i)` to `(r i, b i)` for every query `i`. Three numbers, the paper's `S`, `W` and
`C`, measure how unlucky the outer rounds have been.
-/

noncomputable section
namespace LubyRackoffSix
open Finset

variable {G H ι : Type} [Fintype ι]

/-- The size `nᵢ` of the `l`-class of the query `i`. -/
def classSize (l : ι → H) (i : ι) : ℝ := ∑ j, 𝟙[l i = l j]

/-- `S` is large if many queries are tied from the start by collisions at `l`. -/
def crowding (l : ι → H) : ℝ := ∑ i, (classSize l i ^ 2 - 1)

/-- `W` counts the collisions at `r`, weighted by the sizes of the two `l`-classes. -/
def relatedness (l : ι → H) (r : ι → G) : ℝ :=
  ∑ i, ∑ j, 𝟙[i ≠ j ∧ r i = r j] * (classSize l i ^ 2 * classSize l j ^ 2)

/-- `C` counts the ways in which one equation would force a collision: the pairs of `l`-collisions `(i, i')` and `(j, j')`
that have the same value `a i' · (a i)⁻¹ · r i` although `r i ≠ r j`. -/
def forcedCollisions [Group G] (a : ι → G) (l : ι → H) (r : ι → G) : ℝ :=
  ∑ i, ∑ i', ∑ j, ∑ j', 𝟙[l i = l i' ∧ l j = l j' ∧ a i' * (a i)⁻¹ * r i = a j' * (a j)⁻¹ * r j ∧ r i ≠ r j]

/-- The combination `8S + 5W + 1.5C` that enters the bound, once for each side. -/
def badLuck [Group G] (a : ι → G) (l : ι → H) (r : ι → G) : ℝ :=
  8 * crowding l + 5 * relatedness l r + 3 / 2 * forcedCollisions a l r

/-- `Π`: the probability that four random rounds map every `(a i, l i)` to `(r i, b i)`, relative to that for a random
function. -/
def middleRatio [Group G] [Group H] [Fintype G] [Fintype H] (a : ι → G) (l : ι → H) (r : ι → G) (b : ι → H) : ℝ :=
  (Fintype.card G * Fintype.card H) ^ Fintype.card ι * transcriptProb (Ψ₄ G H) (fun i => (a i, l i)) fun i => (r i, b i)

theorem one_le_classSize (l : ι → H) (i : ι) : 1 ≤ classSize l i :=
  (ind_pos rfl).ge.trans (single_le_sum (f := fun j => 𝟙[l i = l j]) (fun _ _ => ind_nonneg _) (mem_univ i))

theorem classSize_nonneg (l : ι → H) (i : ι) : 0 ≤ classSize l i := sum_ind_nonneg _

theorem crowding_nonneg (l : ι → H) : 0 ≤ crowding l :=
  sum_nonneg fun i _ => sub_nonneg.2 (one_le_pow₀ (one_le_classSize l i))

theorem relatedness_nonneg (l : ι → H) (r : ι → G) : 0 ≤ relatedness l r := by
  unfold relatedness
  positivity

theorem forcedCollisions_nonneg [Group G] (a : ι → G) (l : ι → H) (r : ι → G) : 0 ≤ forcedCollisions a l r := by
  unfold forcedCollisions
  positivity

theorem badLuck_nonneg [Group G] (a : ι → G) (l : ι → H) (r : ι → G) : 0 ≤ badLuck a l r := by
  unfold badLuck
  linarith [crowding_nonneg l, relatedness_nonneg l r, forcedCollisions_nonneg a l r]

theorem middleRatio_nonneg [Group G] [Group H] [Fintype G] [Fintype H] (a : ι → G) (l : ι → H) (r : ι → G) (b : ι → H) :
    0 ≤ middleRatio a l r b :=
  mul_nonneg (by positivity) (transcriptProb_nonneg _ _ _)

end LubyRackoffSix
