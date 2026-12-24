import MappingClasses.Compute.Lifts
import MappingClasses.Curves.Defs

/-!
# A class in pieces

A *dissection* holds the data of Section 7.3. It records what is left of a class when the surface has been cut along an
invariant curve system: the maps between the pieces, the pairs of ends that were joined, and the screw numbers. It does
not mention the original surface, so it serves for closed and punctured ones alike.

This file has only definitions. `Cutting` computes dissections, and `Gluing` proves Lemma 7.7: two classes are conjugate
exactly when their dissections along the canonical reduction systems match.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- The pieces and the ends of a class, both numbered. -/
structure Dissection where
  /-- The number of pieces. -/
  count : ℕ
  /-- The number of ends. -/
  ends : ℕ
  piece : Fin count → Triangulation
  /-- The class takes the piece `i` to the piece `next i`, by `map i`. -/
  next : Perm (Fin count)
  map : Fin count → Lift
  /-- The end `x` is the puncture of the piece `pieceOf x` that lies under `cusp x`. -/
  pieceOf : Fin ends → Fin count
  cusp : Fin ends → Cusp
  /-- The permutation of the ends by the class. -/
  act : Perm (Fin ends)
  /-- The other side of the curve. A puncture of the surface is its own opposite. -/
  opp : Fin ends → Fin ends
  /-- The screw number of the curve, or `0` at a puncture of the surface. -/
  screw : Fin ends → Binary ℚ

instance : Coded Dissection :=
  .comap (fun D => (⟨D.count, D.ends, D.piece, D.next, D.map, D.pieceOf, D.cusp, D.act, D.opp, D.screw⟩ :
    Σ n k, (Fin n → Triangulation) × Perm (Fin n) × (Fin n → Lift) × (Fin k → Fin n) × (Fin k → Cusp) × Perm (Fin k) ×
      (Fin k → Fin k) × (Fin k → Binary ℚ)))
    fun ⟨_, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _⟩ h => by cases h; rfl

namespace Dissection

variable (D D' : Dissection)

/-- The name of the end `x` among the punctures of its piece. -/
def puncture (x : Fin D.ends) : ℕ := (D.piece (D.pieceOf x)).puncture (D.cusp x)

/-- The restriction of the `n`-th power of the class to the piece `i`. -/
def iterate (i : Fin D.count) : ℕ → Lift
  | 0 => 1
  | n + 1 => D.map ((D.next ^ n) i) * iterate i n

/-- The number of steps after which a piece first returns. -/
def period (i : Fin D.count) : ℕ := Function.minimalPeriod D.next i

/-- The first-return map of a piece. -/
def firstReturn (i : Fin D.count) : Lift := D.iterate i (D.period i)

/-- The parts of the record agree with each other, and the pieces hang together. -/
structure Valid : Prop where
  isLift : ∀ i, IsLift (D.piece i) (D.piece (D.next i)) (D.map i).1
  existsUnique_end : ∀ i p, ∃! x, D.pieceOf x = i ∧ D.puncture x = (D.piece i).puncture p
  pieceOf_act : ∀ x, D.pieceOf (D.act x) = D.next (D.pieceOf x)
  puncture_act : ∀ x, D.puncture (D.act x) =
    (D.piece (D.next (D.pieceOf x))).puncture ((D.map (D.pieceOf x)).1 (D.cusp x))
  opp_opp : ∀ x, D.opp (D.opp x) = x
  opp_act : ∀ x, D.opp (D.act x) = D.act (D.opp x)
  screw_opp : ∀ x, D.screw (D.opp x) = D.screw x
  screw_act : ∀ x, D.screw (D.act x) = D.screw x
  screw_eq_zero : ∀ x, D.opp x = x → (D.screw x).val = 0
  count_pos : 0 < D.count
  connected : ∀ i j, Relation.ReflTransGen (fun i j => ∃ x, D.pieceOf x = i ∧ D.pieceOf (D.opp x) = j) i j

/-- The dissection is of the kind that the canonical reduction system gives in genus `g`. The last condition says that
the dual graph has first Betti number at most `g`. -/
structure IsCanonical (g : ℕ) : Prop extends D.Valid where
  types : ∀ i, (D.piece i).IsPeriodic (D.firstReturn i).1 ∨ (D.piece i).IsPseudoAnosov (D.firstReturn i).1
  betti : (Finset.univ.filter fun x => D.opp x ≠ x).card + 2 ≤ 2 * (D.count + g)

/-- On the ends of the piece `i`, the map `η` is induced by a class that conjugates its first-return map to that of the
piece `j`. In the paper's words, the restriction of `η` lies in `Iso(Y, Z)`. -/
def Iso (i : Fin D.count) (j : Fin D'.count) (η : Fin D.ends → Fin D'.ends) : Prop :=
  ∃ ψ, Conjugates (D.piece i) (D'.piece j) ψ (D.firstReturn i).1 (D'.firstReturn j).1 ∧
    ∀ x, D.pieceOf x = i → D'.pieceOf (η x) = j ∧ D'.puncture (η x) = (D'.piece j).puncture (ψ (D.cusp x))

/-- Conditions (i) to (iii) of Lemma 7.7. -/
structure IsMatching (η : Fin D.ends ≃ Fin D'.ends) : Prop where
  act : ∀ x, η (D.act x) = D'.act (η x)
  opp : ∀ x, η (D.opp x) = D'.opp (η x)
  screw : ∀ x, D'.screw (η x) = D.screw x
  iso : ∀ i, ∃ j, D.Iso D' i j η

/-- The ends of the two dissections can be matched. -/
def Matches : Prop := ∃ η, D.IsMatching D' η

end Dissection

end MappingClasses
