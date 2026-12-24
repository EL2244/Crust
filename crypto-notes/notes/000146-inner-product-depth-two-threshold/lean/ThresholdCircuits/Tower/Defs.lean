import ThresholdCircuits.Geometry.Statements

/-!
# A tower of graphs

The graphs `V 0, V 1, …` have coloured edges, and each covers the one below it. They are connected well enough to hold a
Boolean cube. Yet if the edges of any one colour are removed, they fall apart into clusters of constant size, and the
clusters satisfy a Poincaré inequality whose constant does not depend on the number of colours.

`Tower/Existence.lean` constructs towers with arbitrarily many colours.
-/

namespace ThresholdCircuits

open Finset

/-- The end of the walk from `v` that follows the generators in `word`. -/
def walk {Gen V : Type} (act : Gen → V → V) (word : List Gen) (v : V) : V := word.foldl (fun v g => act g v) v

/-- A tower of coloured graphs. The edges of `V n` are the pairs `(v, act g v)`, for the generators `g`. -/
structure Tower where
  (Colour Gen Fiber : Type)
  V : ℕ → Type
  /-- The shape of the clusters that are left when one colour is removed. -/
  Cluster : Colour → Type
  [colourFintype : Fintype Colour] [colourDecidableEq : DecidableEq Colour]
  [genFintype : Fintype Gen] [genDecidableEq : DecidableEq Gen]
  [fiberFintype : Fintype Fiber] [fiberDecidableEq : DecidableEq Fiber]
  [vertexFintype : ∀ n, Fintype (V n)] [vertexDecidableEq : ∀ n, DecidableEq (V n)]
  [clusterFintype : ∀ i, Fintype (Cluster i)] [clusterDecidableEq : ∀ i, DecidableEq (Cluster i)]
  /-- A few generators have no colour, and are never removed. -/
  colour : Gen → Option Colour
  card_colour : ∀ i, #{g | colour g = some i} ≤ 64
  act : ∀ {n}, Gen → V n → V n
  act_act : ∀ {n} g (v : V n), act g (act g v) = v
  cover : ∀ {n}, V (n + 1) → V n
  cover_act : ∀ {n} g (v : V (n + 1)), cover (act g v) = act g (cover v)
  /-- Each graph has `2 ^ growth` times as many vertices as the one below it. -/
  growth : ℕ
  growth_pos : 0 < growth
  card_fiber : Fintype.card Fiber = 2 ^ growth
  card_vertex : ∀ n, Fintype.card (V n) = Fintype.card (V 0) * 2 ^ (growth * n)
  /-- The edges of a cluster. The generators of the removed colour do nothing. -/
  step : ∀ i, Gen → Cluster i → Cluster i
  step_step : ∀ i g a, step i g (step i g a) = a
  step_removed : ∀ i g a, colour g = some i → step i g a = a
  poincare : ∀ i, Poincare (step i) 1
  card_cluster_dvd : ∀ i, Fintype.card (Cluster i) ∣ Fintype.card Fiber
  /-- Without the colour `i`, both `V n` and `V (n + 1)` are disjoint unions of copies of `Cluster i`, and the copies
  that lie over a given copy are indexed by `Fiber`. -/
  split : ∀ n i, ∃ (O : Type) (_ : Fintype O) (down : Cluster i × O ≃ V n) (up : Cluster i × O × Fiber ≃ V (n + 1)),
    (∀ a o f, cover (up (a, o, f)) = down (a, o)) ∧
    ∀ g, colour g ≠ some i → ∀ a o,
      act g (down (a, o)) = down (step i g a, o) ∧ ∀ f, act g (up (a, o, f)) = up (step i g a, o, f)
  /-- A constant fraction of the vertices form a Boolean cube, and each translation of the cube is a short walk. -/
  cube : ∃ C : ℕ, ∀ n, ∃ cube : ℕ → V n, Set.InjOn cube {x | x < 2 ^ (growth * n)} ∧
    ∀ mask, ∃ word : List Gen, word.length ≤ C * (n + 1) ∧ ∀ x, walk act word (cube x) = cube (x ^^^ mask)

namespace Tower

attribute [instance] colourFintype colourDecidableEq genFintype genDecidableEq fiberFintype fiberDecidableEq
  vertexFintype vertexDecidableEq clusterFintype clusterDecidableEq

/-- A *tiling* is a network on one graph of the tower. Each vertex holds a token, and its entry `T` depends on its own
token and those of its neighbours. This is the value of the network. -/
def tiling (𝒯 : Tower) {n : ℕ} {Token : Type} [Fintype Token] (T : 𝒯.V n → Token → (𝒯.Gen → Token) → ℤ) : ℤ :=
  ∑ z : 𝒯.V n → Token, ∏ v, T v (z v) fun g => z (𝒯.act g v)

end Tower

end ThresholdCircuits
