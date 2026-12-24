import PartitionRank.Background.FieldSize
import PartitionRank.Background.Sampling
import Shared.Probability.Entropy.Mixtures
import Shared.LinearAlgebra.Rank

/-!
# Entropy, counted in field elements

In base `Q`, where the field `K` has `Q` elements, a uniform point of a subspace has the dimension as its entropy.
-/

noncomputable section

namespace PartitionRank

open Function Module Matrix

variable (K : Type) [Field K] [Fintype K]

private theorem bits_pos : 0 < Real.logb 2 (Fintype.card K) := Real.logb_pos one_lt_two (one_lt_card K)

omit [Field K] in
private theorem div_bits (x : ℝ) : Real.logb 2 x / Real.logb 2 (Fintype.card K) = Real.logb (Fintype.card K) x :=
  div_div_div_cancel_right₀ (Real.log_pos one_lt_two).ne' _ _

variable {Ω α β γ : Type} (μ : Law Ω)

/-- `H(X)` in base `Q`. -/
def entropy (X : Ω → α) : ℝ := (μ.map X).entropy / Real.logb 2 (Fintype.card K)

/-- `H(X | Y)` in base `Q`. -/
def condEntropy (X : Ω → α) (Y : Ω → β) : ℝ := μ.condEntropy X Y / Real.logb 2 (Fintype.card K)

omit [Field K] in
theorem entropy_congr (X : Ω → α) (Y : Ω → β) (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') :
    entropy K μ X = entropy K μ Y :=
  congrArg (· / _) (μ.entropy_map_congr X Y fun ω _ ω' _ => h ω ω')

omit [Field K] in
/-- The chain rule, for a variable `Z` that carries the same information as the pair `(X, Y)`. -/
theorem entropy_chain (Z : Ω → γ) (X : Ω → α) (Y : Ω → β) (h : ∀ ω ω', Z ω = Z ω' ↔ X ω = X ω' ∧ Y ω = Y ω') :
    entropy K μ Z = entropy K μ Y + condEntropy K μ X Y := by
  rw [entropy_congr K μ Z (fun ω => (X ω, Y ω)) (by simpa using h), entropy, Law.entropy_pair', add_div]
  rfl

omit [Field K] in
/-- The chain rule for a tuple that is revealed from last to first. -/
theorem entropy_chain_tuple {d : ℕ} [Zero α] (U : Ω → β) (X : Ω → Fin d → α) :
    (entropy K μ fun ω => (U ω, X ω)) =
      entropy K μ U + ∑ i : Fin d, condEntropy K μ (X · i) fun ω => (U ω, tailFrom (i + 1) (X ω)) := by
  let h (i : ℕ) := entropy K μ fun ω => (U ω, tailFrom i (X ω))
  have step (i : Fin d) : (condEntropy K μ (X · i) fun ω => (U ω, tailFrom (i + 1) (X ω))) = h i - h (i + 1) :=
    eq_sub_of_add_eq' (entropy_chain K μ _ _ _ fun _ _ => by simp only [Prod.mk.injEq, tailFrom_eq_iff]; grind).symm
  have first : h 0 = entropy K μ fun ω => (U ω, X ω) := rfl
  have last : h d = entropy K μ U :=
    entropy_congr K μ _ _ fun _ _ => by simp only [Prod.mk.injEq, tailFrom_eq_iff]; grind
  simp only [step, Fin.sum_univ_eq_sum_range (fun i => h i - h (i + 1)), Finset.sum_range_sub', first, last]
  ring

omit [Field K] in
theorem condEntropy_map (f : Ω → γ) (X : γ → α) (Y : γ → β) :
    condEntropy K (μ.map f) X Y = condEntropy K μ (fun ω => X (f ω)) fun ω => Y (f ω) := rfl

/-- Entropy can only decrease under conditioning. -/
theorem condEntropy_le_of_determines (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (h : ∀ ω ω', Y ω = Y ω' → Z ω = Z ω') :
    condEntropy K μ X Y ≤ condEntropy K μ X Z :=
  div_le_div_of_nonneg_right (μ.condEntropy_mono X Y X Z fun ω _ ω' _ e => ⟨h ω ω' e, id⟩) (bits_pos K).le

theorem entropy_le_finrank [AddCommGroup α] [Module K α] [Fintype α] (X : Ω → α) : entropy K μ X ≤ finrank K α := by
  rw [← logb_card, ← div_bits, Nat.card_eq_fintype_card]
  exact div_le_div_of_nonneg_right (Law.entropy_le_logb_card _) (bits_pos K).le

/-- Entropy is at most the logarithm of the number of possible values. -/
theorem condEntropy_le_ex_logb_card [Finite α] (X : Ω → α) (Y : Ω → β) (S : β → Set α)
    (h : ∀ ω ∈ μ.support, X ω ∈ S (Y ω)) :
    condEntropy K μ X Y ≤ μ.ex fun ω => Real.logb (Fintype.card K) (Nat.card (S (Y ω))) := by
  simp only [← div_bits K, Law.ex_div_const]
  refine div_le_div_of_nonneg_right ?_ (bits_pos K).le
  refine (μ.condEntropy_le_ex_logb_card X Y (fun y => (S y).toFinite.toFinset) (by simpa using h)).trans_eq ?_
  simp only [← Nat.card_eq_card_finite_toFinset]

/-- A vector that is confined to the kernel of a known matrix falls short of full entropy by the rank. -/
theorem condEntropy_le_of_mulVec_eq_zero {σ τ : Type} [Fintype σ] (X : Ω → σ → K) (Y : Ω → β) (L : Ω → Matrix τ σ K)
    (known : ∀ ω ω', Y ω = Y ω' → L ω = L ω') (h : ∀ ω ∈ μ.support, L ω *ᵥ X ω = 0) :
    condEntropy K μ X Y ≤ Fintype.card σ - μ.ex fun ω => (L ω).rank := by
  refine (condEntropy_le_of_determines K μ X Y L known).trans <|
    (condEntropy_le_ex_logb_card K μ X L (fun L => LinearMap.ker L.mulVecLin) h).trans_eq ?_
  rw [← μ.ex_const (Fintype.card σ), ← Law.ex_sub]
  exact Law.ex_congr _ fun ω => (logb_card K (LinearMap.ker (L ω).mulVecLin)).trans
    (eq_sub_of_add_eq' (mod_cast rank_add_finrank_ker (L ω)))

omit [Field K] in
theorem entropy_unif [Finite Ω] [Nonempty Ω] {X : Ω → α} (h : Injective X) :
    entropy K (unif Ω) X = Real.logb (Fintype.card K) (Nat.card Ω) := by
  have := Fintype.ofFinite Ω
  rw [entropy, Law.entropy_map_of_injective _ h, Law.entropy_unif, div_bits, Nat.card_eq_fintype_card]

variable {K μ} {M A : Type} [AddCommGroup M] [Module K M] [AddCommGroup A] [Module K A] [Finite A]

/-- A linear image of a uniform point of `N` is uniform in the image of `N`. -/
theorem entropy_unif_map (N : Submodule K M) [Finite N] (l : M →ₗ[K] A) :
    (entropy K (unif N) fun v => l v) = finrank K (N.map l) := by
  rw [← logb_card, ← entropy_unif K (Ω := N.map l) Subtype.val_injective,
    ← law_of_surjective (l.submoduleMap N).toAddMonoidHom fun ⟨_, v, hv, e⟩ => ⟨⟨v, hv⟩, Subtype.ext e⟩]
  rfl

/-- The same, when the subspace and the linear map are determined by what we condition on. -/
theorem HasCondLaw.condEntropy_eq {X : Ω → M} {Y : Ω → β} {N : β → Submodule K M} [∀ y, Finite (N y)]
    (h : HasCondLaw μ X Y fun y => law (Subtype.val : N y → M)) (l : β → M →ₗ[K] A) :
    condEntropy K μ (fun ω => l (Y ω) (X ω)) Y = μ.ex fun ω => finrank K ((N (Y ω)).map (l (Y ω))) := by
  have := congrArg (·.condEntropy (fun w => l w.1 w.2) Prod.fst) h.joint_eq
  simp only [Law.condEntropy_map, Law.condEntropy_bind_fst] at this
  rw [condEntropy, this, ← Law.ex_div_const]
  exact Law.ex_congr μ fun ω => entropy_unif_map _ _

end PartitionRank
