import BraidConjugacy.Tubes.Orbits

/-!
# The contents of a tube

Each product of the `fᵢ` that returns a tube to its place leaves a braid inside that tube. Schreier's generators for
these products give a tuple on fewer strands, the contents of the tube. Comparing the contents of two tubes is a smaller
conjugacy problem. This is Section 18.3 of the paper.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset Complexity

variable {I : Problem} {T : Frame} {A A' B : Finset ℕ} {γ δ : Braid × Braid} {β φ : Braid} {f : Word × Word}

/-- The pairs of braids that return `A` and `A'` to their places, and whose braids inside them `β` conjugates. -/
def intertwined (A A' : Finset ℕ) (β : Braid) : Subgroup (Braid × Braid) where
  carrier := {γ | γ.1 • A = A ∧ γ.2 • A' = A' ∧ SemiconjBy β (delete A γ.1) (delete A' γ.2)}
  one_mem' := by simp
  mul_mem' := fun ⟨a, a', h⟩ ⟨b, b', h'⟩ => by simpa [mul_smul, delete_mul, a, a', b, b'] using h.mul_right h'
  inv_mem' := fun ⟨a, a', h⟩ => by
    simpa [delete_inv, inv_smul_eq_iff.2 a.symm, inv_smul_eq_iff.2 a'.symm] using h

/-- A conjugator `β` between the tubes `A` and `A'`, moved along a pair of braids to the images of these tubes. -/
def moveConjugator (A A' : Finset ℕ) (β : Braid) (γ : Braid × Braid) : Braid := delete A' γ.2 * β * (delete A γ.1)⁻¹

/-- The moved conjugator does not depend on the path that is taken. -/
theorem moveConjugator_mul (h : δ ∈ intertwined A A' β) : moveConjugator A A' β (γ * δ) = moveConjugator A A' β γ := by
  obtain ⟨a, a', h⟩ := h
  simp [moveConjugator, delete_mul, a, a', eq_mul_inv_iff_mul_eq.2 h.eq.symm, mul_assoc]

namespace Problem

/-- The Schreier generator that goes from `A` to `B`, along `f`, and back to `A`. -/
def roundTrip (I : Problem) (A B : Finset ℕ) (f : Word × Word) : Word × Word :=
  (invRev (I.path A (braid f.1 • B)).1 ++ f.1 ++ (I.path A B).1,
    invRev (I.path A (braid f.1 • B)).2 ++ f.2 ++ (I.path A B).2)

/-- The problem of conjugating the contents of the first tuple's tube `A` to those of the second tuple's tube `A'`. -/
def contents (I : Problem) (A A' : Finset ℕ) : Problem :=
  (#A, (sorted (I.orbit A)).flatMap fun B => I.2.map fun f =>
    (deleteWord A (I.roundTrip A B f).1, deleteWord A' (I.roundTrip A B f).2))

theorem forall_mem_contents {p : Word × Word → Prop} : (∀ g ∈ (I.contents A A').2, p g) ↔
    ∀ B ∈ I.orbit A, ∀ f ∈ I.2, p (deleteWord A (I.roundTrip A B f).1, deleteWord A' (I.roundTrip A B f).2) := by
  simp only [contents, List.forall_mem_flatMap, List.forall_mem_map, mem_sorted]

theorem valid_contents (h : #A' = #A) : (I.contents A A').Valid :=
  forall_mem_contents.2 fun _ _ _ _ => ⟨onStrands_deleteWord _ _, (onStrands_deleteWord _ _).mono le_rfl h.le⟩

theorem braids_roundTrip :
    braids (I.roundTrip A B f) = (braids (I.path A (braid f.1 • B)))⁻¹ * braids f * braids (I.path A B) := by
  simp [roundTrip, braids, mul_assoc]

theorem roundTrip_mem (hf : f ∈ I.2) : braids (I.roundTrip A B f) ∈ I.pairs := by
  rw [braids_roundTrip]
  exact mul_mem (mul_mem (inv_mem (path_mem _ _ _)) (braids_mem hf)) (path_mem _ _ _)

namespace Permutes

variable (h : I.Permutes T) (hA : A ∈ T.tubes)
include h hA

theorem roundTrip_smul (hB : B ∈ I.orbit A) (hf : f ∈ I.2) : (braids (I.roundTrip A B f)).1 • A = A := by
  simp only [roundTrip, braids, braid_append, braid_invRev, mul_smul, path_smul hB]
  rw [inv_smul_eq_iff, path_smul ((h.smul_mem_orbit hA (braid_mem hf)).2 hB)]

/-- **Schreier's lemma**: the round trips generate the stabilizer of the tube. -/
theorem mem_of_roundTrip_mem {K : Subgroup (Braid × Braid)}
    (trips : ∀ B ∈ I.orbit A, ∀ f ∈ I.2, braids (I.roundTrip A B f) ∈ K) (hγ : γ ∈ I.pairs) (fix : γ.1 • A = A) :
    γ ∈ K := by
  have key {γ} (hγ : γ ∈ I.pairs) : ∀ B ∈ I.orbit A, (braids (I.path A (γ.1 • B)))⁻¹ * γ * braids (I.path A B) ∈ K := by
    induction hγ using Subgroup.closure_induction with
    | mem _ hf => obtain ⟨f, hf, rfl⟩ := hf; exact fun B hB => braids_roundTrip ▸ trips B hB f hf
    | one => simp [one_mem]
    | mul γ δ _ hδ a b =>
      intro B hB
      simpa [mul_smul, mul_assoc] using mul_mem (a _ ((h.smul_mem_orbit hA (fst_mem hδ)).2 hB)) (b B hB)
    | inv γ hγ a =>
      intro B hB
      simpa [mul_assoc] using inv_mem (a _ ((h.smul_mem_orbit hA (inv_mem (fst_mem hγ))).2 hB))
  have stay : (braids (I.path A A)).1 • A = A := path_smul (self_mem_orbit I A)
  simpa [mul_smul, inv_smul_eq_iff.2 stay.symm, fix, stay, mul_assoc] using
    key (mul_mem (mul_mem (path_mem I A A) hγ) (inv_mem (path_mem I A A))) A (self_mem_orbit I A)

/-- What it means to conjugate the contents of two tubes, when whatever returns the first also returns the second. -/
theorem conjugator_contents_iff (returns : ∀ γ ∈ I.pairs, γ.1 • A = A → γ.2 • A' = A') :
    (I.contents A A').Conjugator β ↔ β ∈ Br 0 #A ∧ ∀ γ ∈ I.pairs, γ.1 • A = A → γ ∈ intertwined A A' β := by
  refine ⟨fun hβ => ⟨hβ.mem, fun γ => h.mem_of_roundTrip_mem hA fun B hB f hf => ?_⟩,
    fun ⟨mem, all⟩ => ⟨mem, forall_mem_contents.2 fun B hB f hf => ?_⟩⟩
  · have fix := h.roundTrip_smul hA hB hf
    exact ⟨fix, returns _ (roundTrip_mem hf) fix,
      by simpa [SemiconjBy, braids] using forall_mem_contents.1 hβ.conj B hB f hf⟩
  · simpa [braids] using (all _ (roundTrip_mem hf) (h.roundTrip_smul hA hB hf)).2.2.eq

/-- A conjugator of the tuples conjugates the contents of each tube to those of its image. -/
theorem conjugator_contents (hφ : I.Conjugator φ) : (I.contents A (φ • A)).Conjugator (delete A φ) := by
  have returns (γ) (hγ : γ ∈ I.pairs) (fix : γ.1 • A = A) : γ.2 • φ • A = φ • A := by
    rw [← mul_smul, ← hφ.pair hγ, mul_smul, fix]
  refine (h.conjugator_contents_iff hA returns).2 ⟨delete_mem _ _, fun γ hγ fix => ⟨fix, returns γ hγ fix, ?_⟩⟩
  simpa only [SemiconjBy, delete_mul, fix] using congrArg (delete A) (hφ.pair hγ)

/-- The braids that the contents of a tube generate come from braids that the tuple generates. -/
theorem exists_of_mem_group_contents (hβ : β ∈ (I.contents A A').group) :
    ∃ g ∈ I.group, g • A = A ∧ delete A g = β := by
  induction hβ using Subgroup.closure_induction with
  | mem _ hf =>
    obtain ⟨g, hg, rfl⟩ := hf
    revert g
    exact forall_mem_contents.2 fun B hB f hf =>
      ⟨_, fst_mem (roundTrip_mem hf), h.roundTrip_smul hA hB hf, (braid_deleteWord ..).symm⟩
  | one => exact ⟨1, one_mem _, by simp⟩
  | mul _ _ _ _ a b =>
    obtain ⟨g, hg, a, rfl⟩ := a
    obtain ⟨g', hg', b, rfl⟩ := b
    exact ⟨g * g', mul_mem hg hg', by simp [mul_smul, delete_mul, a, b]⟩
  | inv _ _ a =>
    obtain ⟨g, hg, a, rfl⟩ := a
    exact ⟨g⁻¹, inv_mem hg, by simp [delete_inv, inv_smul_eq_iff.2 a.symm]⟩

end Permutes

end Problem

end BraidConjugacy
