import MappingClasses.Groups.Marking
import MappingClasses.Compute.Lifts

/-!
# The surface of a boundary word can be computed

Its triangulation and its generators are given by explicit formulas, so they can be found in polynomial time. The
reduction from graph isomorphism builds its surfaces in this way. `PTime e f` says that `f a` can be computed in
polynomial time from the code `e a`.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

variable {A : Type} {e : A → Tree} {α : A → Type} [∀ a, Coded (α a)] {W : ∀ a, List (α a × Bool)} {k : A → ℕ}

@[local ptime] theorem Fan.ptime_cusp (hk : PTime e k) : PTime e fun a => Fan.cusp (k a) :=
  .congr (f := fun a => if k a = 0 then ⊤ else modularPow (carry (⊤, 0) (⊤, 1)) (k a - 1 : ℕ) 0)
    (by polytime) fun a => by
    have edge : Farey ⊤ 1 := fareyTriangle_base.rotate.rotate.farey.symm
    rw [carry_eq (ofEdge_mem ⊤ 1) farey_base.ne edge.ofEdge_top edge.ofEdge_zero, modularPow_eq (ofEdge_mem ⊤ 1),
      zpow_natCast, Fan.cusp]

@[local ptime] theorem Fan.ptime_vertex (hk : PTime e k) : PTime e fun a => Fan.vertex (k a) := by polytime

@[local ptime] theorem Fan.ptime_next (hk : PTime e k) : PTime e fun a => Fan.next (k a) := by polytime

namespace IsBoundaryWord

variable {h : ∀ a, IsBoundaryWord (W a)}

@[local ptime] theorem ptime_partner (hW : PTime e W) (hk : PTime e k) : PTime e fun a => partner (W a) (k a) := by
  polytime

@[local ptime] theorem ptime_met (hW : PTime e W) (hk : PTime e k) : PTime e fun a => (h a).polygon.met (k a) :=
  .iterate_of_invariant (f := fun a => (h a).polygon.glued) (z := fun _ => 0)
    (.le (n := fun a => (W a).length) (by polytime))
    (fun a i _ => ((h a).polygon.met_lt i).le) (by simp only [Fan.glued]; polytime) hk (.const 0)

@[local ptime] theorem ptime_time (hW : PTime e W) (hk : PTime e k) : PTime e fun a => (h a).polygon.time (k a) := by
  simp only [Fan.time]
  polytime

@[local ptime] theorem ptime_side (hW : PTime e W) (hk : PTime e k) :
    PTime e fun a => (h a).oneVertex.dual.side (k a) := by
  simp only [Fan.side]
  polytime

@[local ptime] theorem ptime_rev (hW : PTime e W) (hk : PTime e k) :
    PTime e fun a => (h a).oneVertex.dual.rev (k a) := by
  simp only [Fan.rev]
  polytime

end IsBoundaryWord

open IsBoundaryWord

attribute [local ptime] ptime_met ptime_time ptime_side ptime_rev

unseal IsBoundaryWord.marking

/-- The triangulation can be computed in polynomial time. -/
theorem ptime_marking_T (hW : PTime e W) (h : ∀ a, IsBoundaryWord (W a)) : PTime e fun a => (h a).marking.T := by
  show PTime e fun a => (h a).oneVertex.dual.T
  polytime
  all_goals
    dsimp only [Equiv.coe_fn_mk]
    polytime

/-- So can the generators. -/
theorem ptime_marking_petal (hW : PTime e W) (h : ∀ a, IsBoundaryWord (W a)) {x : ∀ a, α a} (hx : PTime e x) :
    PTime e fun a => (h a).marking.petal (x a) := by
  have formula (F : Fan) (d : Fin F.T.size) : F.domain.pairing d =
      carry (Fan.cusp (Fan.vertex (F.rev d)), Fan.cusp (Fan.vertex (Fan.next (F.rev d))))
        (Fan.cusp (Fan.vertex (Fan.next d)), Fan.cusp (Fan.vertex d)) :=
    (carry_eq (F.T.deck_le_modular (F.domain.pairing_mem d)) (F.lies_over (F.T.rev d)).farey.ne
      (F.domain.pairing_corner_rev d) (F.domain.pairing_corner_next d)).symm
  refine LiftTime.ptime_mk (φ := fun a => (h a).oneVertex.dual.petal ((h a).polygon.time (place (W a) (x a, true)))) ?_
  simp only [Fan.petal, formula, Fan.coe_sideEdge]
  polytime

end MappingClasses
