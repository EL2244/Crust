import SubgroupMembership.Definitions
import Shared.Algebra.Groups.FreeGroup
import Shared.Complexity.Computability.Partrec

/-!
# General facts about membership problems

A homomorphism into a finitely generated group is computed by substituting words for letters. So the choice of
generators does not matter, and an undecidable subgroup stays undecidable in every larger finitely generated group.
-/

namespace SubgroupMembership

open Complexity Function
open FreeGroup (evalWord)
open Group (Generators)

variable {G G' : Type} [Group G] [Group G'] {m n : ℕ} {S : Set G}

/-! ## Finite generation -/

theorem fg_closure (h : S.Finite) : (Subgroup.closure S).FG := (Subgroup.fg_iff _).2 ⟨S, rfl, h⟩

theorem fg_map {H : Subgroup G} (h : H.FG) (f : G →* G') : (H.map f).FG := by
  obtain ⟨T, rfl⟩ := h
  exact f.map_closure _ ▸ fg_closure (T.finite_toSet.image f)

instance {α : Type} [Finite α] (rels : Set (FreeGroup α)) : Group.FG (PresentedGroup rels) :=
  Group.fg_of_surjective (PresentedGroup.mk_surjective rels)

/-! ## Changing the generators -/

theorem exists_word (y : Generators G (Fin n)) (g : G) : ∃ w, evalWord y.val w = g :=
  FreeGroup.mk_surjective.exists.1 (y.lift_surjective g)

/-- Words in any finitely many elements can be rewritten in the generators. -/
theorem exists_translation (x : Fin m → G) (y : Generators G (Fin n)) :
    ∃ τ : Word m → Word n, Primrec τ ∧ ∀ w, evalWord y.val (τ w) = evalWord x w := by
  choose u hu using fun l : Fin m × Bool => exists_word y (cond l.2 (x l.1) (x l.1)⁻¹)
  refine ⟨List.flatMap u, .list_flatMap .id ((Primrec.dom_finite u).comp₂ .right), fun w => ?_⟩
  induction w with
  | nil => rfl
  | cons l w ih => simp [hu, ih]

theorem membershipProblem_reduces (x : Fin m → G) (y : Generators G (Fin n)) (S : Set G) :
    MembershipProblem x S ≤₀ MembershipProblem y.val S := by
  obtain ⟨τ, hτ, eq⟩ := exists_translation x y
  exact ⟨τ, hτ.to_comp, fun w => by simp [MembershipProblem, eq]⟩

theorem subgroupMembershipProblem_reduces (x : Fin m → G) (y : Generators G (Fin n)) :
    SubgroupMembershipProblem x ≤₀ SubgroupMembershipProblem y.val := by
  obtain ⟨τ, hτ, eq⟩ := exists_translation x y
  refine ⟨fun p => (τ p.1, p.2.map τ), ((hτ.comp .fst).pair (.list_map .snd (hτ.comp₂ .right))).to_comp, fun p => ?_⟩
  have : evalWord y.val '' {h | h ∈ p.2.map τ} = evalWord x '' {h | h ∈ p.2} := by ext; simp [eq]
  simp only [SubgroupMembershipProblem, eq, this]

/-! ## Undecidable subgroups -/

/-- The problem is undecidable if it is so for the words in any finitely many elements. -/
theorem HasUndecidableMembership.of_words [h : Group.FG G] (x : Fin m → G)
    (hard : ¬ComputablePred (MembershipProblem x S)) : HasUndecidableMembership S :=
  let ⟨n, ⟨y⟩⟩ := Group.fg_iff_nonempty_finite_generators.1 h
  ⟨n, y, fun easy => hard (.computable_of_manyOneReducible (membershipProblem_reduces x y S) easy)⟩

/-- Undecidability by reduction. The reduction and the undecidable set are given in terms of Turing machines, which the
shared library proves equivalent to Mathlib's recursive functions. -/
theorem HasUndecidableMembership.of_reduction [Group.FG G] {A : Set ℕ} (hard : ¬IsDecidable A) (x : Fin m → G)
    (word : ℕ → Word m) (computed : TuringComputable word) (iff : ∀ k, k ∈ A ↔ evalWord x (word k) ∈ S) :
    HasUndecidableMembership S :=
  .of_words x (computablePred_iff_isDecidable.not.2 (not_isDecidable_of_reduction hard word computed iff))

/-- A finitely generated group that contains a group with an undecidable subgroup has one too. -/
theorem HasUndecidableSubgroup.of_injective [Group.FG G'] (h : HasUndecidableSubgroup G) (f : G →* G')
    (hf : Injective f) : HasUndecidableSubgroup G' := by
  obtain ⟨H, fg, m, x, hard⟩ := h
  refine ⟨H.map f, fg_map fg f, .of_words (fun i => f (x.val i)) fun easy => hard (easy.of_eq fun w => ?_)⟩
  simp [MembershipProblem, ← FreeGroup.map_evalWord, hf.eq_iff]

/-- An algorithm for all subgroups is an algorithm for each. -/
theorem HasUndecidableSubgroup.not_decidable (h : HasUndecidableSubgroup G) : ¬HasDecidableSubgroupMembership G := by
  obtain ⟨_, ⟨T, rfl⟩, m, x, hard⟩ := h
  rintro ⟨n, y, easy⟩
  refine hard (.computable_of_manyOneReducible ((membershipProblem_reduces x.val y _).trans ?_) easy)
  choose word eq using exists_word y
  obtain ⟨l, hl⟩ : ∃ l : List (Word n), evalWord y.val '' {h | h ∈ l} = T := ⟨T.toList.map word, by ext; simp [eq]⟩
  exact ⟨fun w => (w, l), .pair .id (.const l), fun w => by rw [SubgroupMembershipProblem, hl]; rfl⟩

@[simp] theorem evalWord_replicate {α : Type} (x : α → G) (k : ℕ) (l : α × Bool) :
    evalWord x (List.replicate k l) = cond l.2 (x l.1) (x l.1)⁻¹ ^ k := by simp [evalWord]

end SubgroupMembership
