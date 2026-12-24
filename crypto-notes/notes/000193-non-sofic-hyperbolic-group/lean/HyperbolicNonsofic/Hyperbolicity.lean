import HyperbolicNonsofic.Hyperbolicity.CayleyGraphs
import HyperbolicNonsofic.Hyperbolicity.Contraction
import HyperbolicNonsofic.Hyperbolicity.QuasiIsometry

/-!
# Hyperbolic graphs and groups

Three facts of coarse geometry behind Propositions 3.4 and 4.2. The first shows that the universal cover is hyperbolic;
it replaces the fact that CAT(−1) spaces are, which the paper quotes. The second carries hyperbolicity from the
universal cover to `Λ`, and the third from `Λ` to `E`. A fourth, for `NoFiniteQuotients`, says that the choice of
generators does not matter. All of them rest on one lemma, in `GuessingGeodesics`.
-/

namespace HyperbolicNonsofic

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A graph is hyperbolic if moving towards a base point never separates neighbours, and halves short distances along a
sphere within `C` steps. -/
theorem isHyperbolic_of_contraction (hG : G.Connected) (o : V) (parent : V → V) (C : ℕ)
    (step : ∀ v, G.dist v (parent v) ≤ 1) (descend : ∀ v, G.dist o (parent v) = G.dist o v - 1)
    (lower : ∀ u v, G.Adj u v → G.dist o u < G.dist o v → G.dist u (parent v) ≤ 1)
    (nonexpanding : ∀ u v, G.Adj u v → G.dist o u = G.dist o v → G.dist (parent u) (parent v) ≤ 1)
    (contract : ∀ x y z, G.Adj x y → G.Adj y z → G.dist o x = G.dist o y → G.dist o z = G.dist o y →
      G.dist (parent^[C] x) (parent^[C] z) ≤ 1) : IsHyperbolic G :=
  (SphereContraction.isGuess_route ⟨parent, C, hG, step, descend, lower, nonexpanding, contract⟩).isHyperbolic hG

theorem IsHyperbolic.wordHyperbolic {Γ : Type} [Group Γ] {S : Set Γ} (h : IsHyperbolic (mulCayley S))
    (finite : S.Finite) : WordHyperbolic Γ := by
  lift S to Finset Γ using finite
  exact ⟨S, mulCayley_connected_iff.1 h.connected, h⟩

/-- **The Švarc–Milnor lemma.** A group that acts properly and cocompactly on a locally finite hyperbolic graph is
word-hyperbolic. -/
theorem wordHyperbolic_of_action {Γ : Type} [Group Γ] [MulAction Γ V] (hG : IsHyperbolic G)
    (adj : ∀ (g : Γ) u v, G.Adj u v → G.Adj (g • u) (g • v)) (o : V)
    (locallyFinite : ∀ v, (G.neighborSet v).Finite) (proper : {g : Γ | g • o = o}.Finite)
    (cocompact : ∃ F : Set V, F.Finite ∧ ∀ v, ∃ g : Γ, ∃ w ∈ F, g • w = v) : WordHyperbolic Γ := by
  have isometry := graph_dist_smul hG.connected adj
  -- Every vertex `v` is within `R` of a point `near v • o` of the orbit.
  obtain ⟨R, near, close⟩ : ∃ (R : ℕ) (near : V → Γ), ∀ v, G.dist (near v • o) v ≤ R := by
    obtain ⟨F, finite, covers⟩ := cocompact
    choose near w mem eq using covers
    refine ⟨finite.toFinset.sup (G.dist o), near, fun v => ?_⟩
    calc G.dist (near v • o) v = G.dist o (w v) := by rw [← isometry (near v) o, eq]
      _ ≤ _ := Finset.le_sup (finite.mem_toFinset.2 (mem v))
  -- The generators are the elements that move `o` by at most `2R + 1`.
  let S : Set Γ := {s | G.dist o (s • o) ≤ 2 * R + 1}
  have finite : S.Finite := by
    refine ((graph_ball_finite hG.connected locallyFinite o (2 * R + 1)).biUnion (t := fun v => {s : Γ | s • o = v})
      fun v _ => ?_).subset fun s hs => Set.mem_biUnion (x := s • o) hs rfl
    obtain empty | ⟨g, rfl⟩ := {s : Γ | s • o = v}.eq_empty_or_nonempty
    · exact empty ▸ Set.finite_empty
    · exact (proper.image (g * ·)).subset fun s (hs : s • o = g • o) => ⟨g⁻¹ * s, by simp [mul_smul, hs], by simp⟩
  have generator {g h : Γ} (hgh : G.dist (g • o) (h • o) ≤ 2 * R + 1) : g⁻¹ * h ∈ S := by
    simpa [S, ← isometry g o, smul_smul] using hgh
  have of_adj {u v} (huv : G.Adj u v) : (near u)⁻¹ * near v ∈ S := by
    have := hG.connected.dist_triangle.trans (add_le_add (close u) (graph_dist_le_one_of_adj huv))
    exact generator ((hG.connected.dist_triangle.trans (add_le_add this (G.dist_comm.trans_le (close v)))).trans
      (by omega))
  have of_orbit (g : Γ) : g⁻¹ * near (g • o) ∈ S :=
    generator (G.dist_comm.trans_le ((close _).trans (by omega)))
  -- They generate, because a walk in the graph can be followed in the Cayley graph.
  have connected : (mulCayley S).Connected := ⟨fun g h =>
    ((hG.connected.1 (g • o) (h • o)).imp (P := fun v => (mulCayley S).Reachable g (near v))
      (fun _ _ huv reach => reach.trans (mulCayley_reachable (of_adj huv)))
      (mulCayley_reachable (of_orbit g))).trans (mulCayley_reachable (of_orbit h)).symm⟩
  -- The orbit map is a quasi-isometry, with quasi-inverse `near`.
  exact (hG.of_quasiRetract connected near (· • o) (fun _ _ huv => mulCayley_dist_le_one (of_adj huv))
    (graph_dist_orbit_le hG.connected adj fun _ => id)
    fun g => mulCayley_dist_le_one (of_orbit g)).wordHyperbolic finite

/-- An extension of a word-hyperbolic group by a finite kernel is word-hyperbolic, since it acts properly on the Cayley
graph of the quotient. -/
theorem WordHyperbolic.of_finite_kernel {Γ Δ : Type} [Group Γ] [Group Δ] (h : WordHyperbolic Δ) (f : Γ →* Δ)
    (surjective : Function.Surjective f) (finite : {g | f g = 1}.Finite) : WordHyperbolic Γ := by
  obtain ⟨S, -, hyperbolic⟩ := h
  let _ := MulAction.compHom Δ f
  have orbit (g : Γ) : g • (1 : Δ) = f g := mul_one _
  refine wordHyperbolic_of_action hyperbolic (fun _ _ _ => mulCayley_adj_mul_iff_right.2) 1
    (mulCayley_locallyFinite S.finite_toSet) (by simpa only [orbit] using finite)
    ⟨{1}, Set.finite_singleton 1, fun v => ?_⟩
  obtain ⟨g, rfl⟩ := surjective v
  exact ⟨g, 1, rfl, orbit g⟩

/-- Hyperbolicity does not depend on the generators: the identity is a quasi-isometry between any two Cayley graphs. -/
theorem WordHyperbolic.isHyperbolic {Γ : Type} [Group Γ] (h : WordHyperbolic Γ) (S : Finset Γ)
    (generates : Subgroup.closure (S : Set Γ) = ⊤) : IsHyperbolic (mulCayley (S : Set Γ)) := by
  obtain ⟨T, -, hyperbolic⟩ := h
  have connected := mulCayley_connected_iff.2 generates
  have stretch (A : Finset Γ) {B : Set Γ} (hB : (mulCayley B).Connected) (g h)
      (adj : (mulCayley (A : Set Γ)).Adj g h) : (mulCayley B).dist g h ≤ A.sup ((mulCayley B).dist 1) := by
    simpa only [smul_eq_mul, mul_one] using graph_dist_orbit_le hB (fun (_ _ _ : Γ) => mulCayley_adj_mul_iff_right.2)
      (o := 1) (fun _ => Finset.le_sup (f := fun s : Γ => (mulCayley B).dist 1 (s • 1))) g h adj
  exact hyperbolic.of_quasiRetract connected id id (stretch T connected) (stretch S hyperbolic.connected)
    fun _ => SimpleGraph.dist_self.le

end HyperbolicNonsofic
