import ShallowCiphers.Imported.Formulas
import ShallowCiphers.LowRank.SumsOfProducts
import BlockCiphers.SumsOfProducts.Outline

/-! # The theorem of the paper on sums of products (note 000161)

It is proved in `BlockCiphers.SumsOfProducts`, which describes the groups by a map from the variables to their group. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

variable {μ T Λ : ℕ} {f : Table μ}

private theorem sum_prod_eq {N : ℕ} (g : Fin N → Fin T → F2) :
    @Eq F2 (ThreeXors.sum N fun j => ThreeXors.prod T (g j)) (∑ j, ∏ i, g j i) :=
  (ThreeXors.Split.sum_eq _ _).trans (Finset.sum_congr rfl fun _ _ => ThreeXors.Split.prod_eq _ _)

theorem isSumOfProducts_iff : IsSumOfProducts T Λ f ↔ ThreeXors.IsShortSumOfProducts T Λ f := by
  constructor
  · intro low groupOf
    obtain ⟨h, ignores, sum⟩ := low (fun i => Finset.univ.filter (groupOf · = some i)) fun i i' ne =>
      Finset.disjoint_filter.2 fun v _ here there => ne (Option.some.inj (here.symm.trans there))
    exact ⟨h, fun j i x y agree => ignores j i fun v outside => agree v (by simpa using outside),
      fun x => (sum x).trans (sum_prod_eq _).symm⟩
  · intro low group disjoint
    obtain ⟨h, ignores, sum⟩ := low fun v => if member : ∃ i, v ∈ group i then some member.choose else none
    refine ⟨h, fun j i x y agree => ignores j i x y fun v other => agree v fun here => other ?_,
      fun x => (sum x).trans (sum_prod_eq _)⟩
    have member : ∃ i, v ∈ group i := ⟨i, here⟩
    exact (dite_eq_left member).trans (congrArg some (disjoint.eq (Finset.not_disjoint_iff.2 ⟨v, member.choose_spec, here⟩)))

/-- A function of logarithmic depth has rank 2^(μ^α) with α < 1, for polylogarithmically many groups. -/
theorem shallow_functions_are_sums (d : ℕ) : ∃ p : ℕ, ∃ α < (1 : ℝ), ∀ᶠ μ : ℕ in atTop,
    ∀ f : Table μ, HasDepth f (d * μ.log2) → IsSumOfProducts (μ.log2 ^ p) ⌊(μ : ℝ) ^ α⌋₊ f := by
  obtain ⟨p, c, sums⟩ := BlockCiphers.SumsOfProducts.shallow_functions_are_sums d
  refine ⟨p, (c : ℝ) / (c + 1 : ℕ), (div_lt_one (by positivity)).2 (Nat.cast_lt.2 c.lt_succ_self), ?_⟩
  filter_upwards [eventually_atTop.2 sums, tendsto_log2.eventually_ge_atTop 1] with μ ⟨Λ, few, sums⟩ pos f shallow
  have low := isSumOfProducts_iff.2 (sums f (hasDepth_iff_formula.1 (shallow.mono (Nat.le_add_right ..))))
  exact low.more_terms (Nat.pow_pos pos) ((le_floor_rpow_iff c.succ_pos).2 few)

end ShallowCiphers
