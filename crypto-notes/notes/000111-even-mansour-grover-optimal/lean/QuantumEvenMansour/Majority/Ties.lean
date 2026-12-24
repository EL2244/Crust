import QuantumEvenMansour.Majority.Query
import QuantumEvenMansour.Majority.Laplacian

/-! # A query matters only in a tie

A query interferes with one of the 2s + 1 votes of a pair. The rounds in which a branch has not seen the pair all vote the
same way, so the query changes nothing unless the branch has seen the pair in `s` other swap rounds. This is the second
half of Lemma 7.3 (c), together with Steps 1 and 2 of Lemma 8.3. We argue on the commutator itself, and do not need the
projector onto ties. -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset
open scoped BigOperators
variable {X : Type} [DecidableEq X] [AddCommGroup X] {ℓ s : ℕ} {R : Finset (Fin ℓ)} {μ : Finset (X × X)} {e : X × X}
  {U : Finset X} (k : ℕ → X) (x : Point (Fin ℓ) X) (φ : X → ℝ)

/-- A query outside the swap rounds disturbs no vote. -/
theorem commutator_majority_of_notMem (outside : x.1 ∉ R) (f : Layers ℓ X → ℝ) :
    commutatorWith (majority R e) (phase k x φ) f = 0 :=
  sub_eq_zero.2 <| Eq.symm <| vote_comm (LinearMap.mulLeft ℝ (phase k x φ)) R.toList (fun c hc g => funext fun H => by
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Function.comp_apply, phase,
      answer_twist_of_ne k x (c := c) fun h => outside (h ▸ mem_toList.1 hc)]) 0 f

/-- The error of a pair lives where `x` lies on its paths. -/
theorem onPaths_mul_commutator (sub : members e ⊆ U) (f : Layers ℓ X → ℝ) (H : Layers ℓ X) :
    onPaths k x U H * commutatorWith (majority R e) (phase k x φ) f H = commutatorWith (majority R e) (phase k x φ) f H := by
  rw [onPaths]
  split_ifs with on
  · exact one_mul _
  · rw [commutator_majority_eq_zero k x φ f fun h => on (sub h), mul_zero]

theorem majority_onPaths (closed : e.1 ∈ U ↔ e.2 ∈ U) (f : Layers ℓ X → ℝ) :
    majority R e (fun H => onPaths k x U H * f H) = fun H => onPaths k x U H * majority R e f H :=
  majority_mul (fun c => onPaths_twist k x c (swap_mem_iff closed)) f

/-- The votes of other pairs pass through the error of a pair. -/
theorem commutator_majority_majorities (h : DisjointPairs (insert e μ)) (new : e ∉ μ) (f : Layers ℓ X → ℝ) :
    commutatorWith (majority R e) (phase k x φ) (majorities R μ f) =
      majorities R μ (commutatorWith (majority R e) (phase k x φ) f) := by
  have near (g : Layers ℓ X → ℝ) : commutatorWith (majority R e) (phase k x φ) g =
      commutatorWith (majority R e) (fun H => onPaths k x (members e) H * phase k x φ H) g := funext fun H => by
    rw [← onPaths_mul_commutator k x φ (subset_refl _)]
    simp only [commutatorWith_apply, mul_assoc, mul_sub,
      majority_onPaths k x (e := e) (U := members e) (by simp [mem_members])]
  have unseen := majorities_mul (R := R) (h.mono (subset_insert e μ))
    (u := fun H => onPaths k x (members e) H * phase k x φ H) fun _ he' => onPaths_mul_phase_twist k x φ h new he'
  have comm (g : Layers ℓ X → ℝ) : majorities R μ (majority R e g) = majority R e (majorities R μ g) := by
    rw [← majorities_insert h new, majorities_insert' h new]
  rw [near, near]
  simp only [commutatorWith, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, Pi.mul_def, map_sub, unseen,
    comm]

variable [Fintype X]

/-- The unseen rounds outvote the query. Here the pairs `μ` vote first and then the pair `e`, all among the paths `U`. -/
theorem commutator_eq_zero_of_unseen (odd : #R = 2 * s + 1) (h : DisjointPairs μ) (inside : ∀ e' ∈ μ, members e' ⊆ U)
    (sub : members e ⊆ U) (g : Layers ℓ X → ℝ) (seen : Finset (Fin ℓ)) (few : #seen < s)
    (unseen : ∀ c ∈ R.erase x.1, c ∉ seen → laplacian U c g = 0) :
    commutatorWith (majority R e) (phase k x φ) (majorities R μ g) = 0 := by
  have most : #R < 2 * #(R.erase x.1 \ seen) := by
    have := le_card_sdiff seen (R.erase x.1)
    have := pred_card_le_card_erase (s := R) (a := x.1)
    omega
  have voters : R.erase x.1 \ seen ⊆ R := sdiff_subset.trans (erase_subset _ _)
  have fixed {e : X × X} (sub : members e ⊆ U) (c) (hc : c ∈ R.erase x.1 \ seen) (H) : g (twist c (swap e.1 e.2) H) = g H :=
    twist_of_laplacian_eq_zero (unseen c (mem_sdiff.1 hc).1 (mem_sdiff.1 hc).2)
      (swap_mem_permsOfFinset (sub (mem_members.2 (.inl rfl))) (sub (mem_members.2 (.inr rfl)))) H
  have before : majority R e g = g := majority_eq_self voters most (fixed sub)
  have after : majority R e (fun H => phase k x φ H * g H) = fun H => phase k x φ H * g H :=
    majority_eq_self voters most fun c hc H => by
      simp only [fixed sub c hc, phase, answer_twist_of_ne k x (ne_of_mem_erase (mem_sdiff.1 hc).1)]
  funext H
  rw [majorities_eq_self h fun e' he' => majority_eq_self voters most (fixed (inside e' he')), commutatorWith_apply,
    before, after]
  exact sub_self _

/-- The error of the pair `e`, after the pairs `μ` have voted, is bounded by the influence of any set of paths `U` that
contains `e` and separates no pair of `μ`. -/
theorem expect_commutator_majority_sq_le (odd : #R = 2 * s + 1) (hφ : ∀ y, |φ y| ≤ 1) (h : DisjointPairs μ) (ne : e.1 ≠ e.2)
    (closed : ∀ e' ∈ μ, e'.1 ∈ U ↔ e'.2 ∈ U) (sub : members e ⊆ U) (f : (Fin ℓ → Perm X) → ℝ) :
    𝔼 H : Layers ℓ X, commutatorWith (majority R e) (phase k x φ) (majorities R μ fun H => f (rounds k H)) H ^ 2 ≤
      4 * ∑ A ∈ (R.erase x.1).powersetCard s, influence k f x A U := by
  -- The pairs outside `U` can be moved past the commutator.
  obtain ⟨far, near, rfl, outside, inside⟩ : ∃ far near, μ = far ∪ near ∧
      (∀ e' ∈ far, ∀ a ∈ members e', a ∉ U) ∧ ∀ e' ∈ near, members e' ⊆ U := by
    refine ⟨{e' ∈ μ | e'.1 ∉ U}, {e' ∈ μ | e'.1 ∈ U}, by ext; simp only [mem_union, mem_filter]; tauto,
      fun e' he' a ha => ?_, fun e' he' a ha => ?_⟩ <;>
    · rw [mem_filter] at he'
      have := closed e' he'.1
      obtain rfl | rfl := mem_members.1 ha <;> tauto
  have first (e : X × X) : e.1 ∈ members e := mem_members.2 (.inl rfl)
  have hfar := h.mono subset_union_left
  have hnear := h.mono subset_union_right
  have together : DisjointPairs (insert e far) := by
    refine ⟨fun e' he' => (mem_insert.1 he').elim (· ▸ ne) (hfar.ne e'), fun e₁ h₁ e₂ h₂ a a₁ a₂ => ?_⟩
    obtain rfl | far₁ := mem_insert.1 h₁ <;> obtain rfl | far₂ := mem_insert.1 h₂
    exacts [rfl, (outside _ far₂ a a₂ (sub a₁)).elim, (outside _ far₁ a a₁ (sub a₂)).elim, hfar.eq _ far₁ _ far₂ a a₁ a₂]
  rw [majorities_union h (disjoint_left.2 fun e' h₁ h₂ => outside e' h₁ _ (first e') (inside e' h₂ (first e'))),
    commutator_majority_majorities k x φ together fun he => outside e he _ (first e) (sub (first e)),
    expect_majorities_sq (by omega)]
  -- Only the part in which `x` lies on the paths `U` contributes.
  have restrict (g : Layers ℓ X → ℝ) : commutatorWith (majority R e) (phase k x φ) (majorities R near g) =
      (commutatorWith (majority R e) (phase k x φ) * majorities R near) fun H => onPaths k x U H * g H := by
    funext H
    rw [← onPaths_mul_commutator k x φ sub, Module.End.mul_apply,
      majorities_mul hnear fun e' he' c => onPaths_twist k x c (swap_mem_iff (closed e' (mem_union_right _ he')))]
    simp only [commutatorWith_apply, mul_left_comm (phase k x φ _) (onPaths k x U _), mul_sub,
      majority_onPaths k x (iff_of_true (sub (first e)) (sub (mem_members.2 (.inr rfl))))]
  -- And of that, only the branches that have seen these paths in `s` other rounds.
  obtain ⟨seenPart, same, small⟩ := exists_seen_part (U := U) (R.erase x.1) s
    (commutatorWith (majority R e) (phase k x φ) * majorities R near)
    (commutator_eq_zero_of_unseen k x φ odd hnear inside sub) fun H => onPaths k x U H * f (rounds k H)
  rw [restrict, same, Module.End.mul_apply]
  refine (expect_commutatorWith_sq_le (expect_majority_sq (by omega) e) (fun _ => hφ _) _).trans ?_
  rw [expect_majorities_sq (by omega)]
  refine mul_le_mul_of_nonneg_left (small.trans_eq (sum_congr rfl fun A _ => expect_congr rfl fun H _ => ?_)) (by norm_num)
  rw [laplacians_mul fun c σ hσ => onPaths_twist k x c (apply_mem_of_mem_permsOfFinset hσ)]
  simp only [exists_passes_iff, onPaths]
  split_ifs <;> simp

end QuantumEvenMansour.Majority
