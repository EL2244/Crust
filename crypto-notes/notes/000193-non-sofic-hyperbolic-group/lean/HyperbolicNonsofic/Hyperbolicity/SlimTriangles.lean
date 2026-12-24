import HyperbolicNonsofic.Definitions
import HyperbolicNonsofic.Hyperbolicity.Geodesics

/-!
# The four-point condition and slim triangles

In a hyperbolic graph all geodesic triangles are slim. Conversely, a graph is hyperbolic if one geodesic can be chosen
between each two vertices so that the triangles they form are slim.
-/

namespace HyperbolicNonsofic

variable {V : Type} {G : SimpleGraph V}

/-- Think of `L x y` as a line from `x` to `y`. The lines form `δ`-slim triangles if each side of a triangle stays
within `δ` of the other two. -/
def Slim (G : SimpleGraph V) (L : V → V → Set V) (δ : ℕ) : Prop :=
  ∀ x y z, ∀ v ∈ L x y, ∃ w ∈ L x z ∪ L z y, G.dist v w ≤ δ

/-- The three triangle inequalities for three vertices, with the symmetry of their distances. -/
theorem triangle_inequalities (hG : G.Connected) (x y z : V) :
    G.dist x z ≤ G.dist x y + G.dist y z ∧ G.dist y x ≤ G.dist y z + G.dist z x ∧
      G.dist z y ≤ G.dist z x + G.dist x y ∧
      G.dist x y = G.dist y x ∧ G.dist y z = G.dist z y ∧ G.dist z x = G.dist x z :=
  ⟨hG.dist_triangle, hG.dist_triangle, hG.dist_triangle, G.dist_comm, G.dist_comm, G.dist_comm⟩

/-- In a hyperbolic graph, all geodesic triangles are slim. -/
theorem IsHyperbolic.slim (hG : IsHyperbolic G) : ∃ δ, ∀ {x y z a b c},
    IsGraphGeodesic G x y a → IsGraphGeodesic G x z b → IsGraphGeodesic G z y c →
    ∀ v ∈ Set.range a, ∃ w ∈ Set.range b ∪ Set.range c, G.dist v w ≤ δ := by
  obtain ⟨δ, four⟩ := hG.four_point
  -- If a detour through `v` costs little, then `v` is close to the geodesic.
  have near {x y c v} (hc : IsGraphGeodesic G x y c) (cheap : G.dist x v + G.dist v y ≤ G.dist x y + 2 * δ) :
      G.dist v (c (G.dist x v)) ≤ 4 * δ := by
    have := four x y v (c (G.dist x v))
    rw [G.dist_comm (u := y), G.dist_comm (u := y), hc.dist_start, hc.dist_finish] at this
    omega
  refine ⟨4 * δ, ?_⟩
  rintro x y z a b c ha hb hc _ ⟨i, rfl⟩
  have cheap : G.dist x (a i) + G.dist (a i) z ≤ G.dist x z + 2 * δ ∨
      G.dist z (a i) + G.dist (a i) y ≤ G.dist z y + 2 * δ := by
    have := four x y z (a i)
    rw [G.dist_comm (u := y), G.dist_comm (u := y), ha.dist_start, ha.dist_finish] at this
    rw [G.dist_comm (v := z), ha.dist_start, ha.dist_finish]
    omega
  exact cheap.elim (fun h => ⟨_, .inl ⟨_, rfl⟩, near hb h⟩) fun h => ⟨_, .inr ⟨_, rfl⟩, near hc h⟩

/-- If some choice of geodesics forms slim triangles, then the four-point condition holds. -/
theorem isHyperbolic_of_slim (hG : G.Connected) {c : V → V → ℕ → V} (hc : ∀ x y, IsGraphGeodesic G x y (c x y)) {δ : ℕ}
    (slim : Slim G (fun x y => Set.range (c x y)) δ) : IsHyperbolic G := by
  have between {x y v} : v ∈ Set.range (c x y) → G.dist x v + G.dist v y = G.dist x y := by
    rintro ⟨i, rfl⟩
    rw [(hc x y).dist_start, (hc x y).dist_finish]
    omega
  refine ⟨hG, 3 * δ + 1, fun x y z w => ?_⟩
  -- The distance from `w` to the side `xy` is at most about the Gromov product of `x` and `y` at `w`.
  obtain ⟨m, hm, close⟩ : ∃ m ∈ Set.range (c x y),
      2 * G.dist m w + G.dist x y ≤ G.dist x w + G.dist y w + 4 * δ + 1 := by
    have := triangle_inequalities hG x y w
    obtain ⟨m, hm, place⟩ : ∃ m ∈ Set.range (c x y), G.dist x m = (G.dist x y + G.dist x w - G.dist y w) / 2 :=
      ⟨_, ⟨_, rfl⟩, ((hc x y).dist_start _).trans (min_eq_left (by omega))⟩
    refine ⟨m, hm, ?_⟩
    have := between hm
    obtain ⟨v, hv, near⟩ := slim x y w m hm
    have := triangle_inequalities hG m v w
    have := triangle_inequalities hG m v x
    have := triangle_inequalities hG m v y
    obtain hv | hv := hv <;> have := between hv <;> omega
  -- So the same is true of the distance from `w` to one of the sides `xz` and `zy`.
  obtain ⟨v, hv, near⟩ := slim x y z m hm
  have := triangle_inequalities hG m v w
  have := triangle_inequalities hG x v w
  have := triangle_inequalities hG y v w
  have := triangle_inequalities hG z v w
  rw [G.dist_comm (u := y) (v := z)]
  obtain hv | hv := hv <;> have := between hv <;> omega

end HyperbolicNonsofic
