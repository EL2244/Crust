import GraphIsomorphism.Halving.LargeFormula

/-!
# Finding all the large alternating groups at once (Lemma 12.2)

The group theory is in `LargeBlocks` and `LargeMerge`, and `LargeFormula` gives a formula for the outcome. It only
remains to see that this formula can be evaluated in polynomial time.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups Pointwise

/-- A giant representation on subsets of `D`, possibly with no parts, whose parts have more than `t` members and whose
kernel has thickness at most `t`. -/
structure LargeGroups {V : Type} [Fintype V] [DecidableEq V] (t : ℕ) (G : Subgroup (Perm V)) (D : Finset V)
    (parts : Finset (Finset (Finset V))) : Prop where
  giant : IsGiantOn G parts
  large : ∀ Δ ∈ parts, t < Δ.card
  card_le : (ground parts).card ≤ Fintype.card V
  subset : ∀ X ∈ ground parts, X ⊆ D
  thin : thickness (induced (fixing G (ground parts)) D) ≤ t

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {G : ∀ a, Subgroup (Perm (V a))} {D : ∀ a, Finset (V a)} {t : α → ℕ} {p : ∀ a, V a}

theorem ptime_largeBlock (hV : Listed e V) (hG : PTime e G) (hD : PTime e D) (ht : PTime e t) (hp : PTime e p) :
    PTime e fun a => largeBlock (G a) (D a) (t a) (p a) := by polytime

theorem ptime_largeBlocks (hV : Listed e V) (hG : PTime e G) (hD : PTime e D) (ht : PTime e t) (hp : PTime e p) :
    PTime e fun a => largeBlocks (G a) (D a) (t a) (p a) := by polytime [ptime_largeBlock]

theorem ptime_largePart (hV : Listed e V) (hG : PTime e G) (hD : PTime e D) (ht : PTime e t) (hp : PTime e p)
    (inv : ∀ a, Invariant (G a) (D a)) : PTime e fun a => largePart (G a) (D a) (t a) (p a) := by
  polytime [ptime_largeBlock, ptime_largeBlocks, pdec_rotates, PDec.bex]
  exact fun _ => invariant_largeBlocks (inv _)

theorem ptime_largeParts (hV : Listed e V) (hG : PTime e G) (hD : PTime e D) (ht : PTime e t)
    (inv : ∀ a, Invariant (G a) (D a)) : PTime e fun a => largeParts (G a) (D a) (t a) := by
  polytime [ptime_largeBlocks, ptime_largePart, pdec_rotates]
  all_goals first | exact fun _ => inv _ | exact fun _ => invariant_largeBlocks (inv _)

/-- **Lemma 12.2.** If there are no parts, this says that the whole group has thickness at most `t` on `D`. -/
theorem exists_largeGroups (hG : PTime e G) (hD : PTime e D) (ht : PTime e t) (inv : ∀ a, Invariant (G a) (D a))
    (threshold : ∀ a, Threshold (Fintype.card (V a)) (t a)) :
    ∃ parts : ∀ a, Finset (Finset (Finset (V a))), PTime e parts ∧ ∀ a, LargeGroups (t a) (G a) (D a) (parts a) := by
  refine ⟨_, ptime_largeParts hG.coeSubgroup.points hG hD ht inv, fun a => ?_⟩
  obtain ⟨parts, h⟩ := (threshold a).exists_coversThick (inv a) (D a).card_le_univ
  rw [h.largeParts_eq (inv a)]
  exact ⟨h.giant, h.large, h.blocks.card_le.trans (Finset.card_le_univ _),
    fun β hβ p hp => h.subset (mem_ground.2 ⟨β, hβ, hp⟩), h.thickness_kernel_le⟩

end GraphIsomorphism
