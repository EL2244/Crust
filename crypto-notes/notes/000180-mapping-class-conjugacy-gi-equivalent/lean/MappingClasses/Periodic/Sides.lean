import MappingClasses.Periodic.Darts
import MappingClasses.Periodic.Moves.Marks
import MappingClasses.Circle.Order

/-!
# The faces of a cell structure form a tree

Each dart cuts off the interval of cusps on its right, and we order darts by inclusion of these intervals. The face of a
dart is the one on its left, and we say that a face lies *behind* a dart if it lies anywhere on its right. One can get
behind a dart only by crossing that very edge. So the dual graph is a tree, and a symmetry of finite order preserves a
face or reverses an edge.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Cellulation

variable {T : Triangulation} {G : Subgroup (Perm Cusp)} {C : Cellulation T G} {x y z : C.Dart} {ψ : G}

/-- `x ≤ y` if the interval on the right of `x` lies in that on the right of `y`. -/
instance : PartialOrder C.Dart where
  le x y := Beyond y.head y.tail x.head x.tail
  le_refl _ := .refl ..
  le_trans _ _ _ h h' := h'.trans h
  le_antisymm x y h h' := Dart.ext (by by_picture [h, h', x.ne]) (by by_picture [h, h', x.ne])

theorem le_def : x ≤ y ↔ Beyond y.head y.tail x.head x.tail := Iff.rfl

theorem lt_def : x < y ↔ Beyond y.head y.tail x.head x.tail ∧ ¬ Beyond x.head x.tail y.head y.tail := Iff.rfl

theorem rev_le_comm : C.rev x ≤ y ↔ C.rev y ≤ x := by
  simp only [le_def, tail_rev, head_rev]
  by_picture [x.ne, y.ne]

theorem not_le_rev_of_le (h : x ≤ y) : ¬ x ≤ C.rev y := by
  simp only [le_def, tail_rev, head_rev] at h ⊢
  by_picture [h, x.ne, y.ne]

theorem smul_le_smul (γ : G) (h : x ≤ y) : γ • x ≤ γ • y := (C.preservesOrder _ γ.2).beyond_iff.2 h

/-- A symmetry of finite order cannot shrink an interval. -/
theorem not_smul_lt (finite : IsOfFinOrder ψ) (x : C.Dart) : ¬ ψ • x < x := fun lt => by
  have all (n : ℕ) : ψ ^ (n + 1) • x < x := by
    induction n with
    | zero => simpa using lt
    | succ n ih => rw [pow_succ', mul_smul]; exact (smul_le_smul ψ ih.le).trans_lt lt
  obtain ⟨_ | n, pos, eq⟩ := finite.exists_pow_eq_one
  · omega
  · simpa [eq] using all n

/-- The face of `y` lies on the right of `x`. -/
def Behind (y x : C.Dart) : Prop := y < x ∨ C.rev y ≤ x

theorem not_behind_self (x : C.Dart) : ¬ Behind x x :=
  fun h => h.elim (lt_irrefl _) fun le => not_le_rev_of_le le le_rfl

theorem behind_rev_self (x : C.Dart) : Behind (C.rev x) x := .inr le_rfl

/-- Whether a face lies behind `x` does not depend on which of its sides we name it by. -/
theorem behind_next : Behind (C.next y) x ↔ Behind y x := by
  have second := x.not_linked (C.next y)
  have backwards := not_ccw_next y (C.rev x)
  simp only [Behind, le_def, lt_def, tail_rev, head_rev, tail_next] at second backwards ⊢
  by_picture [(isCorner_next y).ccw, x.ne, x.not_linked y, second, not_ccw_next y x, backwards]

theorem behind_congr (h : C.next.SameCycle y z) : Behind y = Behind z :=
  h.apply_eq_of_invariant fun _ => funext fun _ => propext behind_next

/-- Every other face lies behind one of the sides of a given face. -/
theorem exists_behind (x y : C.Dart) : ∃ x', C.next.SameCycle x x' ∧ (y = x' ∨ Behind y x') := by
  refine Dart.induction (P := fun y => ∃ x', C.next.SameCycle x x' ∧ (y = x' ∨ Behind y x')) x ⟨x, .refl .., .inl rfl⟩
    (fun y ⟨x', same, h⟩ => ⟨x', same, ?_⟩) (fun y => ?_) y
  · simp only [Behind, rev_rev, le_iff_lt_or_eq] at h ⊢
    tauto
  · simp only [behind_next, and_or_left, exists_or, exists_eq_right', Perm.sameCycle_apply_right]

/-- The darts that are crossed on the way from the face of `y` to that of `z`. -/
def between (y z : C.Dart) : Set C.Dart := {x | Behind z x ∧ ¬ Behind y x}

theorem finite_between (y z : C.Dart) : (between y z).Finite := by
  refine Dart.induction (P := fun z => (between y z).Finite) y (by simp [between])
    (fun z finite => (finite.insert z).subset fun x ⟨h, h'⟩ => ?_) (fun z => by simp only [between, behind_next]) z
  rcases h with lt | le
  · exact .inr ⟨.inr lt.le, h'⟩
  · exact le.eq_or_lt.imp Eq.symm fun lt => ⟨.inl lt, h'⟩

theorem sameCycle_smul {σ : Perm C.Dart} (comm : Moves.Equivariant G σ) (h : σ.SameCycle x y) (γ : G) :
    σ.SameCycle (γ • x) (γ • y) :=
  h.imp fun n eq => by rw [comm.zpow, eq]

/-- A symmetry of finite order preserves a face or reverses an edge. To find it, walk from a face towards its image. -/
theorem exists_centre (C : Cellulation T G) (finite : IsOfFinOrder ψ) :
    ∃ x : C.Dart, C.next.SameCycle x (ψ • x) ∨ C.rev.SameCycle x (ψ • x) := by
  obtain ⟨y, -⟩ := C.exists_tail_eq ⊤
  induction distance : (between y (ψ • y)).ncard using Nat.strong_induction_on generalizing y with | _ n ih
  obtain ⟨x, same, eq | behind⟩ := exists_behind y (ψ • y)
  · exact ⟨y, .inl (eq ▸ same)⟩
  have same' := behind_congr (sameCycle_smul next_smul same ψ)
  rw [between, behind_congr same, same'] at distance
  rw [same'] at behind
  obtain eq | lt := (behind.resolve_left (not_smul_lt finite x)).eq_or_lt
  · exact ⟨x, .inr (.symm ⟨1, by simpa using eq⟩)⟩
  have lt' : C.rev x < ψ • x := (rev_le_comm.1 lt.le).lt_of_ne fun eq => lt.ne (eq ▸ rfl)
  refine ih _ (distance ▸ Set.ncard_lt_ncard ⟨fun z ⟨h, h'⟩ => ?_, fun sub => ?_⟩ (finite_between x (ψ • x)))
    (C.rev x) rfl
  · have far : C.rev (ψ • x) < z := h.resolve_right fun le => h' (.inl (lt'.trans_le le))
    refine ⟨.inr far.le, fun near => near.elim (fun lt => h' (.inr lt.le)) fun le => ?_⟩
    obtain rfl | near := le.eq_or_lt
    exacts [not_le_rev_of_le lt.le far.le, h' (.inl near)]
  · exact (sub ⟨behind, not_behind_self x⟩).2 (behind_rev_self x)

end Cellulation

end MappingClasses
