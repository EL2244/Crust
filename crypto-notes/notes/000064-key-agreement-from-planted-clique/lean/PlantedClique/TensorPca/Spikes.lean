import PlantedClique.TensorPca.Protocol
import PlantedClique.TensorPca.Tame

/-!
# The spikes of the first messages are tame

On each node a party hides a spike `c ⊗ φ`, where `c` is its secret direction and `φ` its signal. The signal is tame
because it is made of uniform unit vectors. So the spikes are tame as soon as the directions are, and the turns leave
them so (`Hides.tame`). Together these make the second half of Lemma 14.8(c).
-/

noncomputable section

namespace PlantedClique.Pca

variable {R : Type} [Fintype R] {k m n i j : ℕ} {Λ : ℝ}

/-- A signal is tame. If `m = n ^ (2 i)`, its weight is `8 k⁴ / m ^ (3 / 4)`. An edge vector appears at two nodes, which
does no harm: each entry of the signal is a product of three entries of one tame vector, the list of all edge
vectors. -/
theorem tame_signal (H : Network k) (hn : 0 < n) (large : n ^ (2 * i) ≤ m) :
    Tame n (3 * i) (k * (2 * k / √n ^ i) ^ 3) ((signal H m).map fun φ (q : Fin k × Triple m) => φ q.1 q.2) := by
  have few : (Fintype.card H.Edge : ℝ) ≤ 2 * k := by have := H.card_edge; exact_mod_cast (by omega)
  have edges := (Tame.pi fun _ : H.Edge => .sphere (I := Fin m) (by simpa using large) hn).mono (j' := i) le_rfl
    (Λ' := 2 * k / √n ^ i) (by rw [mul_one_div]; gcongr)
  have nodes := edges.monomials (factor := fun u (c : Triple m) l => (H.edge u l, c l))
    fun u c c' same => funext fun l => congrArg Prod.snd (congrFun same l)
  rw [Random.map_map, Fintype.card_fin] at nodes
  rwa [signal, Random.map_map]

/-- The spikes `c ⊗ φ` of all nodes together are tame, if the directions `c` are tame and independent. -/
theorem tame_spikes (H : Network k) (hn : 0 < n) (large : n ^ (2 * i) ≤ m) {μ : Fin k → Random (R → ℝ)}
    (h : ∀ u, Tame n j Λ (μ u)) : Tame n (j + 3 * i) (8 * k ^ 5 * Λ / √n ^ (3 * i)) ((Random.pi μ).bind fun c =>
      (signal H m).map fun φ (q : Fin k × R × Triple m) => c q.1 q.2.1 * φ q.1 q.2.2) := by
  have product := ((Tame.pi h).tensor (tame_signal H hn large)).reindex
    (e := fun q : Fin k × R × Triple m => ((q.1, q.2.1), q.1, q.2.2)) fun q q' => by grind
  refine Tame.mono (Λ := Fintype.card (Fin k) * Λ * (k * (2 * k / √n ^ i) ^ 3)) ?_ le_rfl
    (le_of_eq (by rw [Fintype.card_fin]; ring))
  flatten at product ⊢
  exact product

end PlantedClique.Pca
