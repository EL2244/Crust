import ReversibleCircuits.Definitions
import ReversibleCircuits.Background.Projections
import Shared.Probability.Basic
/-!
# Averaging over a group

The opening of Section 2. Applying a uniform element of a group `X` of permutations is the orthogonal projection `average X`
onto the functions that `X` fixes, which the paper calls `P_X`. The length of the piece that it removes from `f` is `loss X f`,
the paper's `|h_X f|`. A permutation acts on a tuple by `π • x`, which is another name for `π ∘ x`.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Matrix Subgroup

variable {n t : ℕ} {X Y Z : Subgroup (Perm (Str n))} {f g : Tuple n t → ℝ} {σ : Perm (Str n)}

/-! ## Transition operators -/

theorem transition_apply (μ : RandomPerm n) (y x : Tuple n t) : transition μ t y x = μ.pr (· • x = y) := rfl

theorem transition_mulVec (μ : RandomPerm n) (f : Tuple n t → ℝ) (y : Tuple n t) :
    (transition μ t *ᵥ f) y = μ.ex fun π => f (π⁻¹ • y) := by
  simp only [mulVec, dotProduct, transition_apply, Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_sum, ← eq_inv_smul_iff]
  simp

/-- The transition operator of a sequence of independent steps is the product of theirs. -/
theorem transition_inSequence (L : List (RandomPerm n)) :
    transition (inSequence L) t = (L.reverse.map (transition · t)).prod := by
  induction L with
  | nil => exact mulVec_injective (funext₂ fun f y => by simp [inSequence, transition_mulVec])
  | cons μ L ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ← ih, List.map_singleton, List.prod_singleton]
    refine mulVec_injective (funext₂ fun f y => ?_)
    simp only [← mulVec_mulVec, transition_mulVec, inSequence, Law.ex_bind, Law.ex_map, _root_.mul_inv_rev, mul_smul]
    exact Law.ex_comm ..

theorem transition_circuit (μ : RandomPerm n) (r : ℕ) : transition (circuit μ r) t = transition μ t ^ r := by
  simp [circuit, transition_inSequence]

theorem injective_smul_iff (π : Perm (Str n)) (x : Tuple n t) : Injective (π • x) ↔ Injective x := π.comp_injective x

theorem sum_smul_tuple (π : Perm (Str n)) (f : Tuple n t → ℝ) : ∑ x, f (π • x) = ∑ x, f x :=
  Equiv.sum_comp (MulAction.toPerm π) f

theorem l2Norm_smul_tuple (π : Perm (Str n)) (f : Tuple n t → ℝ) : (l2Norm fun x => f (π • x)) = l2Norm f :=
  l2Norm_comp_equiv f (MulAction.toPerm π)

theorem IsBias.smul_tuple (hf : IsBias f) (π : Perm (Str n)) : IsBias fun x => f (π • x) where
  supported x hx := hf.supported _ (by rwa [injective_smul_iff])
  sum_eq_zero := by rw [sum_smul_tuple, hf.sum_eq_zero]

theorem IsBias.step (hf : IsBias f) (μ : RandomPerm n) : IsBias (transition μ t *ᵥ f) where
  supported x hx := by simp only [transition_mulVec, (hf.smul_tuple _).supported x hx, Law.ex_const]
  sum_eq_zero := by simp only [transition_mulVec, ← Law.ex_sum, (hf.smul_tuple _).sum_eq_zero, Law.ex_const]

/-- A bias is orthogonal to every function that is constant on the tuples of distinct strings. -/
theorem IsBias.dotProduct_eq_zero (hf : IsBias f) (constant : ∀ {x y}, Injective x → Injective y → g y = g x) : g ⬝ᵥ f = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ y, Injective y → g y = c := by
    by_cases h : ∃ x : Tuple n t, Injective x
    exacts [h.elim fun x hx => ⟨g x, fun _ => constant hx⟩, ⟨0, fun y hy => absurd ⟨y, hy⟩ h⟩]
  have term (y) : g y * f y = c * f y := by by_cases h : Injective y <;> simp [h, hc, hf.supported]
  simp only [dotProduct, term, ← Finset.mul_sum, hf.sum_eq_zero, mul_zero]

/-! ## The average is a projection -/

/-- A uniform element of the group `X`. -/
def uniformIn (X : Subgroup (Perm (Str n))) : RandomPerm n := law (Subtype.val : X → Perm (Str n))

/-- The paper's `P_X`. -/
def average (X : Subgroup (Perm (Str n))) (t : ℕ) : Matrix (Tuple n t) (Tuple n t) ℝ := transition (uniformIn X) t

/-- The permutations that fix the function `f`. -/
def symmetries (f : Tuple n t → ℝ) : Subgroup (Perm (Str n)) := @MulAction.stabilizer _ _ _ arrowAction f

theorem mem_symmetries : σ ∈ symmetries f ↔ ∀ x, f (σ • x) = f x := (symmetries f).inv_mem_iff.symm.trans funext_iff

/-- A homomorphism takes a uniform element to a uniform element of its range. -/
theorem law_hom {G : Type} [Group G] [Finite G] (ρ : G →* Perm (Str n)) : law ρ = uniformIn ρ.range := by
  have onto : law ρ.rangeRestrict = unif ρ.range :=
    law_of_surjective (MonoidHom.toAdditive ρ.rangeRestrict) ρ.rangeRestrict_surjective
  exact law_comp onto Subtype.val

theorem average_mulVec (X : Subgroup (Perm (Str n))) (f : Tuple n t → ℝ) (x : Tuple n t) :
    (average X t *ᵥ f) x = (uniformIn X).ex fun π => f (π • x) :=
  (transition_mulVec ..).trans (ex_unif_comp law_inv fun π : X => f (π.1 • x))

theorem average_apply_smul (hσ : σ ∈ X) (f : Tuple n t → ℝ) (x : Tuple n t) :
    (average X t *ᵥ f) (σ • x) = (average X t *ᵥ f) x := by
  rw [average_mulVec, average_mulVec]
  exact ex_unif_comp (law_mul_right (⟨σ, hσ⟩ : X)) fun π : X => f (π.1 • x)

theorem le_symmetries_average (X : Subgroup (Perm (Str n))) (f : Tuple n t → ℝ) : X ≤ symmetries (average X t *ᵥ f) :=
  fun _ hσ => mem_symmetries.2 (average_apply_smul hσ f)

theorem average_eq_self_iff : average X t *ᵥ f = f ↔ X ≤ symmetries f := by
  refine ⟨fun h => h ▸ le_symmetries_average X f, fun h => funext fun x => ?_⟩
  rw [average_mulVec, uniformIn, ex_law, Law.ex_congr _ fun π : X => mem_symmetries.1 (h π.2) x, Law.ex_const]

theorem isStarProjection_average (X : Subgroup (Perm (Str n))) (t : ℕ) : IsStarProjection (average X t) where
  isIdempotentElem := ext_iff_mulVec.2 fun f => by rw [← mulVec_mulVec, average_eq_self_iff.2 (le_symmetries_average X f)]
  isSelfAdjoint := Matrix.ext fun y x => by
    change (unif X).pr (·.1 • y = x) = (unif X).pr (·.1 • x = y)
    rw [← pr_unif_comp law_inv]
    exact Law.pr_congr _ fun π => inv_smul_eq_iff.trans eq_comm

theorem average_comm (h : X ≤ centralizer Y) : Commute (average X t) (average Y t) := by
  refine mulVec_injective (funext₂ fun f x => ?_)
  simp only [← mulVec_mulVec, average_mulVec, uniformIn, ex_law, ← mul_smul]
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun σ => Law.ex_congr _ fun π => by rw [h π.2 σ σ.2]

/-! ## The piece that a group removes -/

/-- The paper's `|h_X f|`: the length of the piece of `f` that averaging over `X` removes. -/
def loss (X : Subgroup (Perm (Str n))) (f : Tuple n t → ℝ) : ℝ := l2Norm ((1 - average X t) *ᵥ f)

theorem loss_eq (X : Subgroup (Perm (Str n))) (f : Tuple n t → ℝ) : loss X f = l2Norm (f - average X t *ᵥ f) := by
  rw [loss, sub_mulVec, one_mulVec]

theorem loss_nonneg (X : Subgroup (Perm (Str n))) (f : Tuple n t → ℝ) : 0 ≤ loss X f := l2Norm_nonneg _

theorem sq_loss (X : Subgroup (Perm (Str n))) (f : Tuple n t → ℝ) : loss X f ^ 2 = f ⬝ᵥ (1 - average X t) *ᵥ f :=
  (isStarProjection_average X t).one_sub.l2Norm_mulVec_sq f

theorem loss_eq_zero_iff : loss X f = 0 ↔ X ≤ symmetries f := by
  rw [loss_eq, l2Norm_eq_zero, sub_eq_zero, eq_comm, average_eq_self_iff]

theorem loss_le_add (X : Subgroup (Perm (Str n))) (f g : Tuple n t → ℝ) : loss X f ≤ loss X g + l2Norm (f - g) := by
  have := (isStarProjection_average X t).one_sub.l2Norm_mulVec_le (f - g)
  rw [mulVec_sub] at this
  exact sub_le_iff_le_add'.1 ((l2Norm_sub_l2Norm_le _ _).trans this)

/-- The loss is the distance to the nearest function that `X` fixes. -/
theorem loss_le (h : X ≤ symmetries g) : loss X f ≤ l2Norm (f - g) := by
  simpa [loss_eq_zero_iff.2 h] using loss_le_add X f g

/-- A larger group removes more. -/
theorem sq_loss_mono (h : X ≤ Y) : loss X f ^ 2 ≤ loss Y f ^ 2 :=
  pow_le_pow_left₀ (loss_nonneg X f) ((loss_le (h.trans (le_symmetries_average Y f))).trans_eq (loss_eq Y f).symm) 2

theorem sq_loss_sup_le (h : X ≤ centralizer Y) : loss (X ⊔ Y) f ^ 2 ≤ loss X f ^ 2 + loss Y f ^ 2 := by
  have P := isStarProjection_average X t
  have fixed : X ⊔ Y ≤ symmetries (average X t *ᵥ average Y t *ᵥ f) := by
    refine sup_le (le_symmetries_average ..) ?_
    rw [mulVec_mulVec, (average_comm h).eq, ← mulVec_mulVec]
    exact le_symmetries_average ..
  calc loss (X ⊔ Y) f ^ 2 ≤ l2Norm (f - average X t *ᵥ average Y t *ᵥ f) ^ 2 :=
        pow_le_pow_left₀ (loss_nonneg ..) (loss_le fixed) 2
    _ = loss X f ^ 2 + l2Norm (average X t *ᵥ (f - average Y t *ᵥ f)) ^ 2 := by
        rw [← P.l2Norm_sq_add_l2Norm_sq, mulVec_sub, mulVec_sub, P.mulVec_mulVec_self, sub_sub_sub_cancel_right, loss_eq,
          add_comm]
    _ ≤ _ := by rw [loss_eq Y]; gcongr; exact P.l2Norm_mulVec_le _

/-- Commuting groups together remove no more than they do separately. -/
theorem sq_loss_le_sum {ι : Type} {Γ : ι → Subgroup (Perm (Str n))} {s : Finset ι}
    (comm : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Γ i ≤ centralizer (Γ j)) : loss (s.sup Γ) f ^ 2 ≤ ∑ i ∈ s, loss (Γ i) f ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp [loss_eq_zero_iff]
  | cons i s new ih =>
    rw [Finset.sup_cons, Finset.sum_cons]
    exact (sq_loss_sup_le (le_centralizer_iff.1 (Finset.sup_le fun j hj =>
      comm j (by simp [hj]) i (by simp) (ne_of_mem_of_not_mem hj new)))).trans
      (add_le_add le_rfl (ih fun i hi j hj => comm i (by simp [hi]) j (by simp [hj])))

/-- If `σ` conjugates `X` into `Y`, then `X` removes from `f ∘ σ` no more than `Y` removes from `f`. -/
theorem loss_smul_le (conj : ∀ π ∈ X, σ * π * σ⁻¹ ∈ Y) : (loss X fun x => f (σ • x)) ≤ loss Y f := by
  refine (loss_le (g := fun x => (average Y t *ᵥ f) (σ • x)) fun π hπ => mem_symmetries.2 fun x => ?_).trans_eq ?_
  · simpa only [mul_smul, inv_smul_smul] using average_apply_smul (conj π hπ) f (σ • x)
  · rw [loss_eq, ← l2Norm_smul_tuple σ (f - _)]
    rfl

/-- An element of `Z` moves `f` by at most twice what `Z` removes. So conjugating by it changes a loss by no more than that. -/
theorem loss_le_of_conj (hσ : σ ∈ Z) (conj : ∀ π ∈ X, σ * π * σ⁻¹ ∈ Y) : loss X f ≤ loss Y f + 2 * loss Z f := by
  have back : l2Norm (average Z t *ᵥ f - fun x => f (σ • x)) = loss Z f := by
    rw [loss_eq, l2Norm_sub_comm f, ← l2Norm_smul_tuple σ (_ - f)]
    exact congrArg _ (funext fun x => congrArg (· - f (σ • x)) (average_apply_smul hσ f x).symm)
  linarith [loss_le_add X f fun x => f (σ • x), loss_smul_le (f := f) conj, loss_eq Z f,
    l2Norm_sub_le_add_sub f (average Z t *ᵥ f) fun x => f (σ • x)]

end ReversibleCircuits
