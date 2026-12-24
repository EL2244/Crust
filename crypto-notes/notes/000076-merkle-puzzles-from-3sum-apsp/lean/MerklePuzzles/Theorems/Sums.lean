import MerklePuzzles.Balance
import MerklePuzzles.Gap
import MerklePuzzles.Sums
import MerklePuzzles.Weakening

/-!
# The theorems for 3SUM and 3XOR (Section 11.3)

`Sums` solves the worst case by counting and listing, `Gap` turns this into the security of Merkle's protocol on tables
of the size of a piece, and `Balance` chooses that size.
-/

noncomputable section
namespace MerklePuzzles
open Filter Set

section
variable [Scale] (q : ℕ → ℕ) (σ : ℚ)

/-- The arrays of a table are indexed by the vectors of this dimension, so their length is about `n ^ σ`. -/
def dimension (N : ℕ) : ℕ := digitCount (q N) (approxPow (scale N) σ)

/-- Three arrays of this length. -/
abbrev arrays (N : ℕ) := triples (Fin (dimension q σ N) → ZMod (q N))

variable {σ} [∀ N, Fact (q N).Prime] [Small q] {τ μ E : ℝ} (field : ∀ _ : Model, Param q) (nonneg : 0 ≤ (σ : ℝ))
include field nonneg

/-- The dimension is small and computable, and gives the intended length. -/
theorem dimension_spec :
    Small (dimension q σ) ∧ Grows (fun N => q N ^ dimension q σ N) σ ∧ ∀ _ : Model, Param (dimension q σ) :=
  have size := grows_approxPow nonneg
  ⟨inferInstanceAs (Small fun N => digitCount (q N) (approxPow (scale N) σ)), size.round_up q, fun model =>
    have := field model
    have := param_approxPow nonneg
    param_digitCount q _ fun N => (Fact.out : (q N).Prime).two_le⟩

/-- A table has `n ^ σ` positions and `n ^ (2 σ)` triples. -/
theorem affordable_arrays : Affordable (arrays q σ) q σ (2 * σ) := by
  obtain ⟨_, _, _⟩ := dimension_spec q field nonneg
  exact ⟨.infer, .infer, le_rfl, inferInstance, fun _ => { isLocal := by constructor <;> locality }⟩

/-- **Equation (3.2).** If both the count and the listing are faster than the assumed hardness, then there is a gap.
The last hypothesis says that the problem is solved at this cost. -/
theorem gap_of_triples {problem : ℕ → ℕ → Problem} (cost : σ < μ) (one : 1 ≤ E)
    (counting : 1 + 3 * σ < τ) (listing : 2 * (1 - σ) + μ * E < τ)
    (reduction : ∀ [Model] {ν κ : ℕ → ℕ} {L t : ℝ} {good : Filter ℕ} [Param ν] [Small ν] [Param κ] [Small κ]
      [Grows (fun N => q N ^ ν N) σ] [Grows (fun N => q N ^ κ N) (2 * σ)],
      Lists (fun N => triples (Fin (ν N) → ZMod (q N))) q κ good L → 1 + 3 * σ ≤ t → 2 * (1 - σ) + L ≤ t →
      (∀ᶠ N in atTop, (scale N : ℝ) ^ (σ : ℝ) ≤ (q N ^ ν N : ℕ)) → ∀ c, Solvable good t (problem c)) :
    Gap (arrays q σ) q (range problem) τ μ E := by
  obtain ⟨t, both, faster⟩ := exists_between (max_lt counting listing)
  obtain ⟨counting, listing⟩ := max_lt_iff.1 both
  obtain ⟨_, _, _⟩ := dimension_spec q field nonneg
  have long (N : ℕ) : (scale N : ℝ) ^ (σ : ℝ) ≤ (q N ^ dimension q σ N : ℕ) :=
    (rpow_le_approxPow nonneg _).trans (Nat.cast_le.2 (lt_pow_digitCount (Fact.out : (q N).Prime).two_le _).le)
  refine (affordable_arrays q field nonneg).gap (L := t - 2 * (1 - σ)) ?_ cost one (by linarith) faster
  rintro model κ _ _ _ good lists _ ⟨c, rfl⟩
  exact reduction lists counting.le (by linarith) (.of_forall long) c

end

attribute [local instance] Scale.polynomial

section
variable {σ : ℚ} {τ μ E : ℝ} (nonneg : 0 ≤ (σ : ℝ)) (le : (σ : ℝ) ≤ 1) (cost : σ < μ) (one : 1 ≤ E)
  (counting : 1 + 3 * σ < τ) (listing : 2 * (1 - σ) + μ * E < τ)
include nonneg le cost one counting listing

theorem gap_of_threeSum : Gap (arrays (fieldSize 3) σ) (fieldSize 3) (range threeSum) τ μ E :=
  gap_of_triples (fieldSize 3) (fun _ => inferInstance) nonneg cost one counting listing
    fun lists counting listing long => lists.threeSum counting listing le long

theorem gap_of_threeXor : Gap (arrays (fun _ => 2) σ) (fun _ => 2) (range threeXor) τ μ E :=
  gap_of_triples (fun _ => 2) (fun _ => inferInstance) nonneg cost one counting listing
    fun lists counting listing long => lists.threeXor counting listing le long

end

/-! ## The statements -/

theorem from_threeSum : FromThreeSum := fun _ _ hard below one secure =>
  let ⟨_, nonneg, le, counting, _, cost, listing⟩ := balance_sums hard below one secure
  let gap := gap_of_threeSum nonneg le cost one counting listing
  ⟨gap.keyExchange, gap.oneWayFunction⟩

theorem from_threeXor : FromThreeXor := fun _ _ hard below one secure =>
  let ⟨_, nonneg, le, counting, _, cost, listing⟩ := balance_sums hard below one secure
  let gap := gap_of_threeXor nonneg le cost one counting listing
  ⟨gap.keyExchange, gap.oneWayFunction⟩

theorem merkle_from_sums : MerkleFromSums := fun σ _ _ _ pos lt cost one counting listing =>
  have nonneg : 0 ≤ (σ : ℝ) := by exact_mod_cast pos.le
  have le : (σ : ℝ) ≤ 1 := by exact_mod_cast lt.le
  ⟨(gap_of_threeXor nonneg le cost one counting listing).merkle,
    (gap_of_threeSum nonneg le cost one counting listing).merkle⟩

/-- The count takes `N ^ 1.891`, and the listing less than `N ^ 1.8992`. -/
theorem headline : Headline := by
  obtain ⟨-, protocol, implements, works, x, pos, secure⟩ := merkle_from_sums 0.297 1.9 0.2971 1.66
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨protocol, implements, works, x, pos, fun ⟨c, hard⟩ => (secure _ ⟨c, rfl⟩).at_all_large_lengths hard⟩

/-- Eve can try all the triples. -/
theorem triples_broken {σ : ℚ} {e : ℝ} (nonneg : 0 ≤ (σ : ℝ)) (lt : 2 * σ < e) :
    BrokenAt id (xorProtocol σ) (· ^ e) ∧ BrokenAt id (sumProtocol σ) (· ^ e) :=
  ⟨(affordable_arrays (fun _ => 2) (fun _ => inferInstance) nonneg).broken (by linarith) lt,
    (affordable_arrays (fieldSize 3) (fun _ => inferInstance) nonneg).broken (by linarith) lt⟩

end MerklePuzzles
