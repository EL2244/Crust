import ReversibleCircuits.FirstBit
import Shared.Cryptography.Ideal.Permutations
import Shared.Cryptography.Ideal.Transcripts
/-!
# What pointwise closeness gives

Every event that depends on the images of at most `t` strings has nearly its ideal probability, however rare it is. Hence no
attacker with `t` queries has an advantage above `ε`.
-/
namespace ReversibleCircuits
open Equiv Function Finset Matrix Cryptography

variable {n t : ℕ} {μ : RandomPerm n} {ε : ℝ}

theorem transition_of_not_injective (μ : RandomPerm n) {x y : Tuple n t} (hx : Injective x) (hy : ¬Injective y) :
    transition μ t y x = 0 :=
  μ.pr_eq_zero fun π e => hy (e ▸ π.injective.comp hx)

theorem uniformIn_top : uniformIn ⊤ = unif (Perm (Str n)) := law_bijective Subgroup.topEquiv.bijective

/-- A uniform permutation removes every bias at once. -/
theorem IsBias.transition_unif {f : Tuple n t → ℝ} (hf : IsBias f) : transition (unif _) t *ᵥ f = 0 := by
  refine dotProduct_self_eq_zero.1 ((hf.step _).dotProduct_eq_zero fun {x y} hx hy => ?_)
  obtain ⟨π, takes⟩ := Perm.exists_extending_pair x y hx hy
  rw [← uniformIn_top, ← (funext takes : π • x = y)]
  exact average_apply_smul (Subgroup.mem_top π) f x

theorem PointwiseClose.abs_sub_le (close : PointwiseClose μ t ε) {x : Tuple n t} (hx : Injective x) (y : Tuple n t) :
    |transition μ t y x - transition (unif _) t y x| ≤ ε * transition (unif _) t y x := by
  by_cases hy : Injective y
  · exact close x y hx hy
  · simp [transition_of_not_injective _ hx hy]

/-- An event that depends only on the images of `t` strings has its ideal probability, up to a factor `1 ± ε`. -/
theorem PointwiseClose.event (close : PointwiseClose μ t ε) (ht : t ≤ 2 ^ n) {S : Finset (Str n)} (few : #S ≤ t)
    {E : Perm (Str n) → Prop} (depends : ∀ π σ, E π → (∀ a ∈ S, σ a = π a) → E σ) :
    |μ.pr E - (unif _).pr E| ≤ ε * (unif _).pr E := by
  classical
  obtain ⟨T, sub, card⟩ := exists_superset_card_eq few (card_str n ▸ ht)
  let e := (T.equivFinOfCardEq card).symm
  let x : Tuple n t := fun j => e j
  let images : Finset (Tuple n t) := {y | ∃ π, E π ∧ π • x = y}
  have as_sum (ν : RandomPerm n) : ν.pr E = ∑ y ∈ images, transition ν t y x := by
    refine (ν.pr_congr fun σ => ?_).trans ((ν.map (· • x)).pr_mem images)
    simp only [images, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨σ, h, rfl⟩, fun ⟨π, h, same⟩ => depends π σ h fun a ha => ?_⟩
    simpa [x] using congrFun same.symm (e.symm ⟨a, sub ha⟩)
  rw [as_sum, as_sum, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => close.abs_sub_le (Subtype.val_injective.comp e.injective) y)

/-- The H-coefficient technique: that a permutation agrees with a given transcript of `t` queries is such an event. -/
theorem PointwiseClose.queryIndist (close : PointwiseClose μ t ε) (ht : t ≤ 2 ^ n) (nonneg : 0 ≤ ε) :
    QueryIndist t ε (μ.map bothWays) (idealPermutation (Str n)) := by
  refine .of_agrees nonneg fun τ short _ _ _ => ?_
  have := close.event ht (S := (knownPairs τ).image Prod.fst) (card_image_le.trans ((card_knownPairs_le τ).trans short))
    (E := fun π => Agrees (bothWays π) τ) fun π σ h same =>
      agrees_bothWays.2 fun p hp => (same _ (mem_image_of_mem _ hp)).trans (agrees_bothWays.1 h p hp)
  rw [idealPermutation, pr_law, Law.pr_map]
  linarith [(abs_le.1 this).1]

end ReversibleCircuits
