import PermutedCodes.Puzzles.Rows
import Shared.Probability.Basic
import Shared.LinearAlgebra.Estimates

/-!
# Learning which labels belong together (step 1 of Corollary 10.2)

Two labels of the same position never occur in the same sample. Two labels of different positions do so with probability
at least `1 / (N q) ^ 2`, if the symbols of the word are pairwise uniform. So `N (N q) ^ 2` samples reveal the classes.
-/

noncomputable section

namespace PermutedCodes.Puzzles

open Finset Equiv

variable {K : Type} {N w Q : ℕ}

/-- The sample `s` contains both labels. -/
def Together (α α' : Fin N × K) (s : Fin w → Fin N × K) : Prop := (∃ u, s u = α) ∧ ∃ u, s u = α'

/-- A sample shows at most one label of each position. -/
theorem eq_of_together {π : Perm (Fin N × K)} {μ : Law (Fin N → K)} [NeZero N] {s : Fin w → Fin N × K}
    (hs : s ∈ (μ.bind (reveal π w)).support) {i : Fin N} {a a' : K} (h : Together (π (i, a)) (π (i, a')) s) : a = a' := by
  obtain ⟨c, -, hs⟩ := Law.mem_support_bind.1 hs
  obtain ⟨I, -, rfl⟩ := Law.mem_support_map.1 hs
  obtain ⟨⟨u, hu⟩, u', hu'⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (π.injective hu)
  obtain ⟨same, rfl⟩ := Prod.mk.inj (π.injective hu')
  rw [same]

variable [Fintype K]

/-- Any two symbols of the word are independent and uniform. -/
def PairwiseUniform (μ : Law (Fin N → K)) : Prop :=
  ∀ i i', i ≠ i' → ∀ a a', μ.pr (fun c => c i = a ∧ c i' = a') = 1 / Fintype.card K ^ 2

variable [NeZero N] {μ : Law (Fin N → K)}

/-- Labels of different positions may be the first two of a sample. -/
theorem le_pr_together (hμ : PairwiseUniform μ) (hw : 2 ≤ w) (π : Perm (Fin N × K)) {i i' : Fin N} (ne : i ≠ i') (a a' : K) :
    (1 / (N * Fintype.card K) ^ 2 : ℝ) ≤ (μ.bind (reveal π w)).pr (Together (π (i, a)) (π (i', a'))) := by
  obtain ⟨u, u', hu⟩ : ∃ u u' : Fin w, u ≠ u' := ⟨⟨0, by omega⟩, ⟨1, hw⟩, by simp⟩
  have positions : (unif (Fin w → Fin N)).pr (fun I => I u = i ∧ I u' = i') = 1 / N * (1 / N) := by
    simpa [unif_fun, prod_pair hu, hu.symm, pr_unif_eq] using
      Law.pr_pi_forall_mem (fun _ => unif (Fin N)) {u, u'} fun v x => x = if v = u then i else i'
  calc _ = (μ.prod (unif (Fin w → Fin N))).pr fun x => (x.1 i = a ∧ x.1 i' = a') ∧ x.2 u = i ∧ x.2 u' = i' := by
        rw [μ.pr_prod_and _ (fun c => c i = a ∧ c i' = a') fun I : Fin w → Fin N => I u = i ∧ I u' = i',
          hμ i i' ne, positions]
        ring
    _ ≤ (μ.prod (unif (Fin w → Fin N))).pr fun x => Together (π (i, a)) (π (i', a')) fun v => π (x.2 v, x.1 (x.2 v)) :=
        Law.pr_mono _ fun x h => ⟨⟨u, by simp [h]⟩, u', by simp [h]⟩

open Classical in
/-- The class of `α` is guessed to consist of `α` and the labels that never occur with it. -/
def learnedClasses (Y : Fin Q → Fin w → Fin N × K) : Classes K N := fun α => {α' | α' = α ∨ ∀ t, ¬ Together α α' (Y t)}

/-- **The classes are learned,** except with probability `(N q) ^ 2 e ^ -N`. -/
theorem pr_learnedClasses_ne_le (hμ : PairwiseUniform μ) (hw : 2 ≤ w) (hQ : N * (N * Fintype.card K) ^ 2 ≤ Q)
    (π : Perm (Fin N × K)) : ((μ.bind (reveal π w)).iid (Fin Q)).pr (learnedClasses · ≠ trueClasses π) ≤
      (N * Fintype.card K) ^ 2 * Real.exp (-N) := by
  let Missed (x : (Fin N × K) × Fin N × K) (Y : Fin Q → Fin w → Fin N × K) :=
    x.1.1 ≠ x.2.1 ∧ ∀ t, ¬ Together (π x.1) (π x.2) (Y t)
  have rare (x) : ((μ.bind (reveal π w)).iid (Fin Q)).pr (Missed x) ≤ Real.exp (-N) := by
    by_cases same : x.1.1 = x.2.1
    · simpa [Missed, same] using (Real.exp_pos _).le
    have pos : 0 < (N * Fintype.card K) ^ 2 := Nat.pow_pos (Nat.mul_pos x.1.1.pos (Fintype.card_pos_iff.2 ⟨x.1.2⟩))
    refine (Law.pr_mono _ fun _ h => h.2).trans ?_
    rw [Law.pr_iid_forall _ (¬ Together (π x.1) (π x.2) ·), Law.pr_not, Fintype.card_fin]
    refine (Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one ..) _).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_pr_together hμ hw π same x.1.2 x.2.2) Q.cast_nonneg)
    rw [mul_one_div, le_div_iff₀ (mod_cast pos)]
    exact_mod_cast hQ
  refine (Law.pr_mono_support _ fun Y hY wrong => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ rare).trans_eq (by simp [sq]))
  -- If no pair of labels is missed, the guess is right.
  by_contra none
  refine wrong (funext <| π.surjective.forall.2 fun (i, a) => Finset.ext <| π.surjective.forall.2 fun (i', a') => ?_)
  simp only [learnedClasses, trueClasses, mem_filter, mem_univ, true_and, symm_apply_apply, π.injective.eq_iff]
  constructor
  · rintro (h | h)
    exacts [congrArg Prod.fst h, by_contra fun ne => none ⟨((i, a), i', a'), Ne.symm ne, h⟩]
  · rintro rfl
    exact or_iff_not_imp_left.2 fun ne t h => ne (by rw [eq_of_together (Law.mem_support_pi.1 hY t) h])

end PermutedCodes.Puzzles
