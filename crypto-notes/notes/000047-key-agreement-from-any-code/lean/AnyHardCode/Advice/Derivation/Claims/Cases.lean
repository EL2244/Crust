import AnyHardCode.Advice.Derivation.Claims.Products
import AnyHardCode.Advice.Derivation.Loops

/-! # Cases on a claim

If a coset contains a symmetry, then so does one of its parts. The parts are the cosets of a smaller group `K`. -/

noncomputable section
namespace AnyHardCode.Advice.Claim
open Complexity Equiv Finset PermGroups
open scoped Pointwise

variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] [Finite X] [Coded X]

section
variable {E : Set (Perm V)} {K : Subgroup (Perm V)} {T : Finset (Set (Perm V))} {g h : Perm V}

/-- The set `T` lists the left cosets of `K` that meet `E`. -/
def AreParts (E : Set (Perm V)) (K : Subgroup (Perm V)) (T : Finset (Set (Perm V))) : Prop :=
  ∀ C, C ∈ T ↔ ∃ g ∈ E, g • (K : Set (Perm V)) = C

omit [Fintype V] [DecidableEq V] [Coded V] in
theorem AreParts.part (parts : AreParts E K T) (C : T) : C.1.Nonempty ∧ groupOf C.1 = K := by
  obtain ⟨g, -, eq⟩ := (parts C).1 C.2
  simp [← eq]

theorem AreParts.near (parts : AreParts E K T) (C : T) (mem : g ∈ C.1) : (pick C.1)⁻¹ * g ∈ K :=
  (parts.part C).2 ▸ inv_mul_mem_groupOf (pick_mem ⟨g, mem⟩) mem

/-- A mask of the whole coset permutes its parts. -/
theorem AreParts.smul_mem (parts : AreParts E K T) (coset : IsCoset E) (mask : h ∈ groupOf E) :
    ∀ C ∈ T, (pick E * h * (pick E)⁻¹) • C ∈ T := fun C mem => by
  obtain ⟨g, hg, rfl⟩ := (parts C).1 mem
  exact (parts _).2 ⟨_, coset (coset.mul_mem (pick_mem ⟨g, hg⟩) mask) (pick_mem ⟨g, hg⟩) hg, mul_smul ..⟩

end

open Classical in
/-- **Refine.** Alice makes one alphabet from Bob's letter for each part. If he sent letter 0, then the part that contains his
mask gives a hiding alphabet. If he sent letter 1, then his mask only permutes the parts. -/
@[efficient] def intoParts (x : X) (E : Set (Perm V)) (coset : IsCoset E) (nonempty : E.Nonempty) (K : Subgroup (Perm V))
    (T : Finset (Set (Perm V))) (parts : AreParts E K T) : claim x E ⊢ ⋁ C : T, claim x C.1 :=
  .cast (refine (groupOf E) x ((pick E)⁻¹ • x) K (fun _ => .any F2 T) (fun _ _ => x) (fun y C => (pick C.1)⁻¹ • pick E • y)
      (.any F2 T) (fun _ => K) (fun _ => x) (fun C => (pick C.1)⁻¹ • x)
      (π := fun h C => restrictTo T (pick E * h * (pick E)⁻¹) C) (back := fun _ => 1)
      (privacy := fun h mask => by
        let C : T := ⟨_, (parts _).2 ⟨_, coset.mul_mem (pick_mem nonempty) mask, rfl⟩⟩
        refine ⟨Pi.single C 1, by simp [-univ_eq_attach], fun C' used => ?_⟩
        obtain rfl : C' = C := by_contra fun other => used (Pi.single_eq_of_ne other _)
        exact ⟨⟨_, parts.near C (mem_own_leftCoset K.toSubmonoid _)⟩, by simp [mul_smul]⟩)
      (shares := fun h _ s c sum => Gate.shares_any.2 ((Equiv.sum_comp _ c).trans (Gate.shares_any.1 sum)))
      (letters := fun h mask C k hk => by
        have moved := parts.near (restrictTo T (pick E * h * (pick E)⁻¹) C) <|
          restrictTo_apply (parts.smul_mem coset mask) C ▸ Set.smul_mem_smul_set (pick_mem (parts.part C).1)
        exact ⟨⟨⟨k, hk⟩, by simp⟩, ⟨_, K.mul_mem hk moved⟩, by simp [mul_smul]⟩))
    (line_inverses x nonempty) (congrArg Line.any (funext fun C => by rw [claim_eq x (parts.part C).1, (parts.part C).2]))

open Classical in
/-- **Cases.** The coset `E` is the union of the sets `E' i`, each of which is empty or a left coset of `K`. -/
@[efficient] def cases {ι : Type} [Fintype ι] [Coded ι] (x : X) (E : Set (Perm V)) (coset : IsCoset E) (K : Subgroup (Perm V))
    (E' : ι → Set (Perm V)) (parts : ∀ i, ∀ g ∈ E' i, E' i = g • (K : Set (Perm V))) (union : ∀ g, g ∈ E ↔ ∃ i, g ∈ E' i) :
    claim x E ⊢ ⋁ i, claim x (E' i) :=
  if nonempty : E.Nonempty then
    intoParts x E coset nonempty K ((univ.image fun i => E' i).filter fun C => C.Nonempty)
      (fun C => by simp only [mem_filter, mem_image, Set.Nonempty, union]; grind) ≫
    byCases fun C =>
      let i := search (fun i => C.1 = E' i) (by grind)
      (disjunct (fun i => claim x (E' i)) i.1).cast (congrArg (claim x) i.2.symm) rfl
  else ofEmpty x E _ nonempty

end AnyHardCode.Advice.Claim
