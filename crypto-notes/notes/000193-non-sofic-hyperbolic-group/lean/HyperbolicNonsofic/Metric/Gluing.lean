import HyperbolicNonsofic.Metric.Plane

/-!
# Spaces glued from pieces of the hyperbolic plane

The complex is glued from triangles, and the cone over a link from sectors. Where two such spaces have matching pieces,
they have the same short distances.
-/

namespace HyperbolicNonsofic

open Metric

variable {A B : Type*} (SamePiece : A → A → Prop) (fold : A → Hyperboloid)

/-- On each piece, the function `F` is 1-Lipschitz. Here `SamePiece` says that two points lie in a common piece, and
`fold` lays all the pieces in the plane. -/
def PiecewiseShort (F : A → ℝ) : Prop := ∀ a a', SamePiece a a' → F a' - F a ≤ dist (fold a) (fold a')

/-- The correspondence `R` takes pieces of `A` into `B` without stretching them. If it is defined at one point of a
piece, it is defined on all of the piece that lies over `U`. -/
structure MatchesPieces [PseudoMetricSpace B] (R : A → B → Prop) (U : Set Hyperboloid) : Prop where
  dist_le : ∀ {a a' b b'}, SamePiece a a' → R a b → R a' b' → dist b b' ≤ dist (fold a) (fold a')
  extend : ∀ {a a' b}, SamePiece a a' → R a b → fold a' ∈ U → ∃ b', R a' b'

variable [PseudoMetricSpace A] [PseudoMetricSpace B]

/-- The space has no shortcuts besides the paths through its pieces: a function that is 1-Lipschitz on each piece is
1-Lipschitz. -/
structure IsGlued : Prop where
  refl : ∀ a, SamePiece a a
  symm : ∀ {a a'}, SamePiece a a' → SamePiece a' a
  short : ∀ {F}, PiecewiseShort SamePiece fold F → ∀ a a', F a' - F a ≤ dist a a'

variable {SamePiece fold}

theorem IsGlued.dist_fold_le (h : IsGlued SamePiece fold) (a a' : A) : dist (fold a) (fold a') ≤ dist a a' := by
  simpa using h.short (F := fun x => dist (fold a) (fold x)) (fun _ _ _ => sub_le_iff_le_add'.2 (dist_triangle ..)) a a'

/-- Let `a` correspond to `b`, and let `a'` be so close to `a` that a path between them stays over `U`. Then the path
can be followed in `B`, so `a'` corresponds to a point that is no farther from `b`. -/
theorem IsGlued.follow (h : IsGlued SamePiece fold) {R : A → B → Prop} {U} (hR : MatchesPieces SamePiece fold R U)
    {a a' b η} (hab : R a b) (room : ball (fold a) η ⊆ U) (close : dist a a' < η) :
    (∃ b', R a' b') ∧ ∀ b', R a' b' → dist b b' ≤ dist a a' := by
  classical
  have : Nonempty B := ⟨b⟩
  choose! g hg using fun (x : A) (hx : ∃ y, R x y) => hx
  -- The distance from `b`, made to reach `η` before it runs out of `U`.
  let F x := if ∃ y, R x y then min η (max (dist b (g x)) (dist (fold a) (fold x))) else η
  have short : PiecewiseShort SamePiece fold F := fun x x' near => by
    have := dist_triangle (fold a) (fold x) (fold x')
    have := dist_nonneg (x := fold x) (y := fold x')
    simp only [F, sub_le_iff_le_add', ite_add, ← min_add_add_right, ← max_add_add_right]
    split_ifs with hx' hx hx
    · have := hR.dist_le near (hg x hx) (hg x' hx')
      have := dist_triangle b (g x) (g x')
      exact min_le_min (by linarith) (max_le_max (by linarith) (by linarith))
    · exact min_le_of_left_le (by linarith)
    · have : η ≤ dist (fold a) (fold x') := not_lt.1 fun lt => hx' (hR.extend near (hg x hx) (room (mem_ball'.2 lt)))
      exact le_min (by linarith) (le_max_of_le_right (by linarith))
    · linarith
  have unique {x y} (hy : R x y) : dist y (g x) = 0 :=
    le_antisymm (by simpa using hR.dist_le (h.refl x) hy (hg x ⟨y, hy⟩)) dist_nonneg
  have start : F a ≤ 0 := by simp [F, ite_eq_left (Exists.intro b hab), unique hab]
  have finish : F a' ≤ dist a a' := by linarith [h.short short a a']
  simp only [F] at finish
  split_ifs at finish with defined
  · refine ⟨defined, fun b' hb' => ?_⟩
    linarith [dist_triangle_right b b' (g a'), unique hb',
      (le_max_left _ _).trans ((min_le_iff.1 finish).resolve_left close.not_ge)]
  · linarith

end HyperbolicNonsofic
