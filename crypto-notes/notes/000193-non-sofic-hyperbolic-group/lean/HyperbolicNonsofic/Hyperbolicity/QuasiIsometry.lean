import HyperbolicNonsofic.Hyperbolicity.GuessingGeodesics

/-!
# Hyperbolicity is invariant under quasi-isometry

The images of geodesics under a quasi-isometry are good guesses for the geodesics of its target. Only one of the two
composites of the quasi-isometry and its quasi-inverse needs to be close to the identity.
-/

namespace HyperbolicNonsofic

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Suppose that `f` and `g` stretch edges by a bounded amount, and that `f ∘ g` moves the vertices of `G` a bounded
distance. If `H` is hyperbolic, then so is `G`. -/
theorem IsHyperbolic.of_quasiRetract (hH : IsHyperbolic H) (hG : G.Connected) (f : W → V) (g : V → W) {a b r : ℕ}
    (hf : ∀ u v, H.Adj u v → G.dist (f u) (f v) ≤ a) (hg : ∀ u v, G.Adj u v → H.dist (g u) (g v) ≤ b)
    (hfg : ∀ v, G.dist v (f (g v)) ≤ r) : IsHyperbolic G := by
  obtain ⟨δ, slim⟩ := hH.slim
  choose c hc using fun x y => exists_isGraphGeodesic hH.connected (g x) (g y)
  have stretch {u v k} (h : H.dist u v ≤ k) : G.dist (f u) (f v) ≤ a * k :=
    (graph_dist_map_le hH.connected hG hf u v).trans (Nat.mul_le_mul_left a h)
  let L x y : Set V := {v | ∃ i, G.dist v (f (c x y i)) ≤ r}
  have mem (x y i) : f (c x y i) ∈ L x y := ⟨i, by simp⟩
  obtain ⟨h, _⟩ : ∃ h, h = 2 * r + a + a * b + a * δ := ⟨_, rfl⟩
  refine IsGuess.isHyperbolic (L := L) (h := h) ⟨?start_mem, ?joins, ?small, ?slim⟩ hG
  case start_mem => exact fun x y => ⟨0, (hc x y).start ▸ hfg x⟩
  case joins =>
    intro x y
    have along (i) : Relation.ReflTransGen (fun u v => v ∈ L x y ∧ G.dist u v ≤ h) x (f (c x y i)) := by
      induction i with
      | zero => exact .single ⟨mem x y 0, (hc x y).start ▸ (hfg x).trans (by omega)⟩
      | succ i ih =>
        have step : H.dist (c x y i) (c x y (i + 1)) ≤ 1 := by rw [(hc x y).dist_eq _ _ i.le_succ]; omega
        exact ih.tail ⟨mem x y _, (stretch step).trans (by omega)⟩
    have last : G.dist y (f (c x y (H.dist (g x) (g y)))) ≤ r := by rw [(hc x y).finish _ le_rfl]; exact hfg y
    exact (along _).tail ⟨⟨_, last⟩, G.dist_comm ▸ last.trans (by omega)⟩
  case small =>
    rintro x y close v ⟨i, hv⟩
    have short : H.dist (c x y i) (g x) ≤ b := by
      have := (graph_dist_map_le hG hH.connected hg x y).trans (Nat.mul_le_mul_left b close)
      rw [H.dist_comm, (hc x y).dist_start]
      omega
    calc G.dist v x ≤ r + (a * b + r) := hG.dist_triangle.trans <| add_le_add hv <|
          hG.dist_triangle.trans <| add_le_add (stretch short) (G.dist_comm ▸ hfg x)
      _ ≤ h := by omega
  case slim =>
    rintro x y z v ⟨i, hv⟩
    obtain ⟨w, hw, near⟩ := slim (hc x y) (hc x z) (hc z y) _ ⟨i, rfl⟩
    refine ⟨f w, ?_, (hG.dist_triangle.trans (add_le_add hv (stretch near))).trans (by omega)⟩
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := hw
    exacts [.inl (mem x z j), .inr (mem z y j)]

end HyperbolicNonsofic
