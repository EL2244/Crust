import Shared.Algebra.Counting.Independent
import TestableCodes.Heavy.Blocks

/-!
# Lemma 5.1, Case 2: a random hash finds the first violated degree

Let `l` be the least degree of a check that a word violates. The value of the word on a product of `l` forms is then a
nonzero alternating multilinear function of the forms. So it is nonzero at random forms with probability more than
`1 / 4`, and in this case all the `2 ^ l` buckets are odd.
-/

noncomputable section

namespace TestableCodes
open Finset

variable {n l : ℕ} {R : Submodule F₂ (Fin n → F₂)} {w : Word n}

/-- The word passes all checks of degree less than `l`. -/
def PassesBelow (R : Submodule F₂ (Fin n → F₂)) (l : ℕ) (w : Word n) : Prop :=
  ∀ k < l, ∀ p ∈ reedMuller R k, p ⬝ᵥ w = 0

theorem exists_first_violated {K : ℕ} (violated : w ∉ (reedMuller R K).dual) :
    ∃ l ≤ K, w ∉ (reedMuller R l).dual ∧ PassesBelow R l w := by
  classical
  have h : ∃ l, w ∉ (reedMuller R l).dual := ⟨K, violated⟩
  exact ⟨Nat.find h, Nat.find_min' h violated, Nat.find_spec h, fun k hk => not_not.1 (Nat.find_min h hk)⟩

/-- The value of the word on the product of the forms `ψ i`. -/
def onProduct (w : Word n) (ψ : Fin l → R) : F₂ := (fun z => ∏ i, (ψ i).1 ⬝ᵥ z) ⬝ᵥ w

theorem onProduct_cons (a : R) (ψ : Fin l → R) :
    onProduct w (Fin.cons a ψ) = onProduct (fun z => a.1 ⬝ᵥ z * w z) ψ :=
  sum_congr rfl fun z _ => by simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

namespace PassesBelow

theorem prod_eq_zero (passes : PassesBelow R l w) {ι : Type} {s : Finset ι} (few : #s < l) (ψ : ι → R) :
    (fun z => ∏ i ∈ s, (ψ i).1 ⬝ᵥ z) ⬝ᵥ w = 0 :=
  passes _ (by simpa using few) _ (HasDegreeLEIn.prod fun i _ => form_mem_reedMuller (ψ i))

/-- The indicators of the buckets differ only in lower degrees, so all buckets have the same parity. -/
theorem push_hash_eq (passes : PassesBelow R l w) (ψ : Fin l → R) (y : Fin l → F₂) :
    push (hash ψ) w y = onProduct w ψ := by
  have expand : (fun z => ∏ i, ((ψ i).1 ⬝ᵥ z + (y i + 1))) =
      ∑ s : Finset (Fin l), (∏ i ∈ sᶜ, (y i + 1)) • fun z => ∏ i ∈ s, (ψ i).1 ⬝ᵥ z := funext fun z => by
    rw [Fintype.prod_add, Finset.sum_apply]
    exact sum_congr rfl fun _ _ => mul_comm ..
  rw [push_hash, expand, sum_dotProduct, Fintype.sum_eq_single univ fun s proper => ?_]
  · simp [onProduct]
  · rw [smul_dotProduct, passes.prod_eq_zero (by simpa using (card_lt_iff_ne_univ s).2 proper), smul_zero]

/-- Fixing the first form multiplies the word by it, and lowers the degree by one. -/
theorem mul_form (passes : PassesBelow R (l + 1) w) (a : R) : PassesBelow R l fun z => a.1 ⬝ᵥ z * w z :=
  fun k hk p hp => Eq.trans (sum_congr rfl fun _ _ => (mul_assoc ..).symm)
    (passes (k + 1) (by omega) _ (HasDegreeLEIn.mul hp (form_mem_reedMuller a)))

/-- A uniform first argument rarely makes the alternating function zero in the other arguments. -/
theorem pr_first_le (passes : PassesBelow R (l + 1) w) {v : Fin (l + 1) → R} (nonzero : onProduct w v ≠ 0) :
    ((unif R).pr fun a => ∀ ψ : Fin l → R, onProduct w (Fin.cons a ψ) = 0) ≤ 1 / 2 ^ (l + 1) := by
  -- Put `a` in the place of each `v i` in turn. The `l + 1` values are uniform, because `a = v k` gives a unit vector.
  let inPlaceOf : R →ₗ[F₂] Fin (l + 1) → F₂ :=
    { toFun a i := ∑ z, (∏ j, (v (i.succAbove j)).1 ⬝ᵥ z) * (a.1 ⬝ᵥ z * w z)
      map_add' a b := by ext i; simp [add_mul, mul_add, sum_add_distrib]
      map_smul' c a := by ext i; simp [mul_sum, mul_assoc, mul_left_comm] }
  have dual (k) : inPlaceOf (v k) = Pi.single k 1 := funext fun i => by
    obtain rfl | ne := eq_or_ne k i
    · rw [Pi.single_eq_same, ← F₂.ne_zero_iff.1 nonzero]
      exact sum_congr rfl fun z _ => by simp only [Fin.prod_univ_succAbove _ k]; ring
    · -- The form `v k` occurs twice, and `x² = x`.
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ne
      have absorb : ∀ x p c : F₂, x * p * (x * c) = x * p * c := by decide
      rw [Pi.single_eq_of_ne' ne, ← passes.prod_eq_zero (s := univ) (by simp) fun j => v (i.succAbove j)]
      exact sum_congr rfl fun z _ => by simp only [← mul_prod_erase _ _ (mem_univ j), hj, absorb]
  have uniform : law inPlaceOf = unif (Fin (l + 1) → F₂) :=
    law_of_surjective inPlaceOf.toAddMonoidHom fun y => ⟨∑ k, y k • v k, by ext i; simp [dual, Pi.single_apply]⟩
  calc _ ≤ (unif R).pr (inPlaceOf · = 0) :=
        Law.pr_mono _ fun a zero => funext fun i => (onProduct_cons a fun j => v (i.succAbove j)).symm.trans (zero _)
    _ = _ := by rw [pr_unif_comp uniform (· = 0), pr_unif_eq]; simp

/-- So the function is nonzero with probability at least `∏ (1 - 2 ^ -j)`, where `j` runs from `1` to `l`. -/
theorem le_pr_onProduct (passes : PassesBelow R l w) {v : Fin l → R} (nonzero : onProduct w v ≠ 0) :
    independentFraction 2 l l ≤ (unif (Fin l → R)).pr (onProduct w · ≠ 0) := by
  induction l generalizing w with
  | zero =>
    rw [Law.pr_eq_one _ fun ψ => Subsingleton.elim v ψ ▸ nonzero]
    exact independentFraction_le_one le_rfl
  | succ l ih =>
    have often := sub_le_sub_left (passes.pr_first_le nonzero) 1
    rw [← Law.pr_not] at often
    rw [independentFraction_succ_succ two_ne_zero, mul_comm, ← law_id, law_finCons, Law.pr_bind]
    refine mul_le_ex often (independentFraction_nonneg le_rfl) (fun _ => Law.pr_nonneg ..) fun a good => ?_
    obtain ⟨ψ, hψ⟩ := not_forall.1 good
    simp only [pr_law, onProduct_cons] at hψ ⊢
    exact ih (passes.mul_form a) hψ

/-- If the word violates a check of degree `l`, then a random hash of `l` forms often makes every bucket odd. -/
theorem pr_all_odd (passes : PassesBelow R l w) (violates : w ∉ (reedMuller R l).dual) :
    1 / 4 ≤ (unif (Fin l → R)).pr fun ψ => ∀ y, push (hash ψ) w y ≠ 0 := by
  obtain ⟨v, nonzero⟩ : ∃ v : Fin l → R, onProduct w v ≠ 0 := by
    by_contra! zero
    refine violates (sub_zero w ▸ explains_iff.1 (explains_of_push_hash_eq fun ψ => funext fun y => ?_))
    rw [passes.push_hash_eq, zero, push_hash, dotProduct_zero]
  refine (quarter_lt_independentFraction le_rfl le_rfl).le.trans ((passes.le_pr_onProduct nonzero).trans ?_)
  exact Law.pr_mono _ fun ψ h y => by rwa [passes.push_hash_eq]

end PassesBelow

end TestableCodes
