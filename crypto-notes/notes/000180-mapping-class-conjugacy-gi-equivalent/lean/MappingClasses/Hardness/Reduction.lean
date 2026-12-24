import Shared.Complexity.PolyTime.Calculus.Coded
import MappingClasses.Hardness.Classes
import MappingClasses.Hardness.Graphs
import MappingClasses.Hardness.Matrix
import MappingClasses.Hardness.Reorder
import MappingClasses.Hardness.Twists
import MappingClasses.Hardness.Words

/-!
# The mapping class of a graph

The surface depends only on a bound for the numbers of vertices. It has a tube for each entry of a square matrix, and a
graph says how often to twist each tube.

* If two graphs are isomorphic, then the tubes can be slid into the corresponding order (`Reorder`).
* If the multitwists are conjugate, then they have equivalent forms on homology (`Homology`). The form determines the
  matrix of twists (`Matrix`), and the matrix determines the graph (`Graphs`).
-/

noncomputable section

namespace MappingClasses.Hardness

open Complexity

variable (n : ℕ) (G H : GraphCode)

/-- The entries of a matrix with `n + 2` rows. With that many tubes the genus is at least two. -/
abbrev Tube : Type := Fin (n + 2) × Fin (n + 2)

/-- The necks and the holes. -/
abbrev Curve : Type := (Fin (n + 2) ⊕ Fin (n + 2)) ⊕ Tube n ⊕ Tube n

/-- The loop around the puncture. -/
def boundary : List ((Tube n ⊕ Tube n) × Bool) := rimWord rowOrColumn (allOf _) (allOf _)

theorem isBoundaryWord_boundary : IsBoundaryWord (boundary n) :=
  isBoundaryWord_rimWord _ nodup_allOf mem_allOf nodup_allOf mem_allOf

theorem le_length_boundary : 8 ≤ (boundary n).length := by
  have h := isBoundaryWord_boundary n
  have : 2 * 2 ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
  rw [← List.toFinset_card_of_nodup h.nodup, Finset.eq_univ_of_forall fun l => List.mem_toFinset.2 (h.mem l)]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

/-- The surface with a tube for each entry of the matrix. -/
abbrev tubes : Marking (boundary n) := (isBoundaryWord_boundary n).marking

private theorem surjective_rowOrColumn : Function.Surjective (rowOrColumn (ι := Fin (n + 2))) :=
  Sum.rec (fun i => ⟨.inl (i, i), rfl⟩) fun j => ⟨.inr (j, j), rfl⟩

/-- The necks and the holes are simple curves of this surface. -/
theorem isCurve_curve (k : Curve n) : (tubes n).T.IsCurve ((tubes n).iso (curve rowOrColumn (allOf _) k)).1 :=
  (induces_twistAlong _ nodup_allOf mem_allOf (surjective_rowOrColumn n) (fun _ => Sum.inl_ne_inr)
    (isBoundaryWord_boundary n) (mk_rimWord ..) k).1

/-- The product of Dehn twists that belongs to a graph. -/
def graphTwist : Equiv.Perm Cusp :=
  ((allOf (Curve n)).map fun k =>
    twistAlong (tubes n) (curve rowOrColumn (allOf _) k) ^ twists (graphMatrix G (n + 2)) k).prod

theorem induces_graphTwist :
    (tubes n).Induces (graphTwist n G) (multitwist rowOrColumn (allOf _) (twists (graphMatrix G (n + 2)))) :=
  induces_prod_twistAlong _ nodup_allOf mem_allOf (surjective_rowOrColumn n) (fun _ => Sum.inl_ne_inr)
    (isBoundaryWord_boundary n) (mk_rimWord ..) _ nodup_allOf mem_allOf

/-- The mapping class of a graph, on the closed or on the punctured surface. -/
def graphClass (closed : Bool) : MappingClass :=
  ⟨surface (tubes n) (le_length_boundary n) closed, graphTwist n G, (induces_graphTwist n G).isLift⟩

/-- **Two graphs are isomorphic if and only if their classes are conjugate.** -/
theorem isomorphic_iff_conjugate (hG : G.1 ≤ n + 2) (hH : H.1 ≤ n + 2) (closed : Bool) :
    Isomorphic G H ↔ Conjugate (graphClass n G closed) (graphClass n H closed) := by
  constructor
  · intro iso
    obtain ⟨σ, same⟩ := exists_perm_of_isomorphic hG hH iso
    obtain ⟨ψ, fixed, conj⟩ := similar_of_symmetry rowOrColumn (twists (graphMatrix G (n + 2)))
      nodup_allOf mem_allOf nodup_allOf mem_allOf (σ.prodCongr σ) (σ.sumCongr σ) (twists (graphMatrix H (n + 2)))
      (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl) (Sum.rec (fun e => same e.1 e.2) fun _ => rfl)
    rw [← mk_rimWord] at fixed
    exact conjugate_of_comp_eq _ _ (induces_graphTwist n G) (induces_graphTwist n H) fixed conj
  · intro conjugate
    obtain ⟨ψ, fixed, conj⟩ :=
      exists_hom_of_conjugate _ _ (induces_graphTwist n G) (induces_graphTwist n H) (isBoundaryWord_boundary n)
        conjugate
    rw [boundary, mk_rimWord] at fixed
    obtain ⟨p, isometry⟩ := exists_isometry _ _ nodup_allOf mem_allOf nodup_allOf mem_allOf _ ψ fixed conj
    obtain ⟨σ, τ, same⟩ :=
      exists_perm_of_isometry (fun e => (graphMatrix_bounds e).1) (fun e => (graphMatrix_bounds e).2) isometry
    exact isomorphic_of_perm hG hH same

end MappingClasses.Hardness
