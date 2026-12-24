import AnyHardCode.Advice.Derivation.Kernels
import AnyHardCode.Advice.Groups.Series

/-! # Commutators along a chain

This is the paper's Step 3 (Lemma 11.11). The premises show that `M` covers the labels, and so does the kernel of each of its
actions. By intersecting, we go down the normal series of `M` to the trivial group, and that covers a label `t` only if `t R`
contains a symmetry. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise

variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] [Finite X] [Coded X]
  {s : Scale V} {H R M : Subgroup (Perm V)} {Λ : Finset (Perm V)}

section
variable {N : Subgroup (Perm V)} (action : LocalAction s M)
omit [Coded V]

theorem isMeet_kernel (normal : M ≤ .normalizer N) (acts : N ≤ action.group) :
    IsMeet M action.kernel N (kernelOn N {action}) where
  le := fixing_le.trans action.isLocal.le
  le' := acts.trans action.isLocal.le
  normal := fixing_le.trans (action.isLocal.le.trans normal)
  normal' := le_normalizer_fixing acts (action.invariant.mono acts)
  eq := by simp [LocalAction.kernel, kernelOn, fixing_inf, filter_singleton, acts]

theorem isMeet_kernelOn (le : N ≤ M) (T : Finset (LocalAction s M)) :
    IsMeet M (kernelOn N {action}) (kernelOn N T) (kernelOn N (insert action T)) where
  le := fixing_le.trans le
  le' := fixing_le.trans le
  normal := le_normalizer_fixing fixing_le (invariant_points.mono fixing_le)
  normal' := le_normalizer_fixing fixing_le (invariant_points.mono fixing_le)
  eq := by simp only [kernelOn, insert_eq, filter_union, union_biUnion, fixing_union]

end

namespace Covers

open Classical in
/-- A normal subgroup and the kernel of an action normalize each other, if the subgroup takes part in the action. -/
@[efficient] def cutOnce (x : X) (labels : AreLabels s H R M Λ) (N : Subgroup (Perm V)) (normal : M ≤ .normalizer N)
    (action : LocalAction s M) : covers x R Λ action.kernel ⋏ covers x R Λ N ⊢ covers x R Λ (kernelOn N {action}) :=
  if acts : N ≤ action.group then intersect x labels _ _ _ (isMeet_kernel action normal acts)
  else right.cast rfl (by simp [kernelOn, filter_singleton, acts])

/-- One step down the series. The kernels of `N` on single actions are normal in `N`, so we can intersect them one by one. -/
@[efficient] def cutAll (x : X) (labels : AreLabels s H R M Λ) (N : Subgroup (Perm V)) (le : N ≤ M)
    (normal : M ≤ .normalizer N) : (⋀ action : LocalAction s M, covers x R Λ action.kernel) ⋏ covers x R Λ N ⊢
      covers x R Λ (kernelOn N (univ : Finset (LocalAction s M))) :=
  let soFar (T : Finset (LocalAction s M)) :=
    (⋀ action : LocalAction s M, covers x R Λ (kernelOn N {action})) ⋏ covers x R Λ (kernelOn N T)
  let start : (⋀ action : LocalAction s M, covers x R Λ action.kernel) ⋏ covers x R Λ N ⊢ soFar ∅ := derive kernels & whole =>
    (.all fun action => cutOnce x labels N normal action ⟮kernels.at action, whole⟯) & whole.cast (by simp [kernelOn])
  let step (T : Finset (LocalAction s M)) (action : LocalAction s M) : soFar T ⊢ soFar (insert action T) :=
    derive singles & earlier => singles & intersect x labels _ _ _ (isMeet_kernelOn action le T) ⟮singles.at action, earlier⟯
  start ≫ .induct soFar univ (fun T action _ => step T action.1) ≫ right

end Covers

/-- **The claim of a label follows from claims about cosets of small index.** -/
def deriveLabel (maroti : Maroti) (s : Scale V) (x : X) (H R M : Subgroup (Perm V)) (Λ : Finset (Perm V))
    (labels : AreLabels s H R M Λ) (t : Perm V) (label : t ∈ Λ) :
    claims x (premises s H M) ⊢ claim x (t • (R : Set (Perm V))) :=
  both (each fun action => Covers.ofAction x labels action)
    (Covers.ofCosets x R M fun t : Λ => Claim.ofMem x _ _ (coset_mem_premises (labels.mem t t.2))) ≫
  .iterate (fun k => (⋀ action : LocalAction s M, covers x R Λ action.kernel) ⋏ covers x R Λ (series s M k))
    (Fintype.card V ^ 2) (fun k => both left (Covers.cutAll x labels (series s M k) (series_le k) (normal_series k))) ≫
  right ≫ (conjunct _ ⟨t, label⟩).cast rfl (by rw [series_eq_bot maroti, sup_bot_eq])

efficient deriveLabel by
  have := ptime_premises hs hH hM labels
  by_parts

end AnyHardCode.Advice
