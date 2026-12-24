import Froberg.TwoConstructions.MapToModule.Layers
/-!
# A worst quotient is worst on every layer

Write χ(Q) = dim Q_D - μ dim Q_{D-j}. No layer of the glued module allows a larger χ than its share of β. So if the
total is within Δ of β, then every layer is within Δ of its bound. By Lemma 10.1(b), the quotients of C that occur as
layers then all factor through one quotient that is nearly worst.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {σ V : Type} {v : σ → End F M} {j : ℕ} {μ : ℝ}

/-- **Lemma 10.1(b).** If two quotients are within `a` and `a'` of the worst, then the least quotient through which
both factor is within a + a'. -/
theorem nearly_worst_sup {T P Q P' Q' : Submodule F M} [FiniteDimensional F T] [FiniteDimensional F Q]
    [FiniteDimensional F Q'] {b a a' : ℝ} (h : DefectLE v T j μ b) (hμ : 0 ≤ μ) (hP : P ≤ T) (hP' : P' ≤ T)
    (hd : lowerBy v j P ≤ Q) (hd' : lowerBy v j P' ≤ Q') (h1 : μ * dim Q + b - a ≤ dim P)
    (h2 : μ * dim Q' + b - a' ≤ dim P') : μ * dim (Q ⊔ Q') + b - (a + a') ≤ dim (P ⊔ P') := by
  have := Submodule.finiteDimensional_of_le hP
  have := Submodule.finiteDimensional_of_le hP'
  have common : dim (P ⊓ P') ≤ μ * dim (Q ⊓ Q') + b := h.dim_le_of_le hμ (inf_le_left.trans hP)
    (le_inf ((lowerBy_mono v j inf_le_left).trans hd) ((lowerBy_mono v j inf_le_right).trans hd'))
  linear_combination h1 + h2 + common - dim_sup_add_inf P P' + μ * dim_sup_add_inf Q Q'

/-- Let a quotient of the glued module, with the components `Q` and `Q'`, be within Δ of the sum of the bounds `bA`
and `bC` for its layers. Then its first layer is within Δ of `bA`. Moreover one quotient of C, with the components
`U` and `U'`, is nearly worst and covers the layer of every vertex. -/
theorem extremal_on_layers [Finite σ] [Fintype V] (len : V → ℕ) (w₀ : V) {Q Q' : Submodule F (Option V → M)}
    [FiniteDimensional F Q] (hQ' : Q' = lowerBy (fun q => diag (Option V) (v q)) j Q) {TA TC : Submodule F M}
    [FiniteDimensional F TC] {bA bC Δ : ℝ} (hμ : 0 ≤ μ) (cA : DefectLE v TA j μ bA) (cC : DefectLE v TC j μ bC)
    (hA : ∀ ξ ∈ Q, ξ none ∈ TA)
    (hC : ∀ ξ ∈ Q, ∀ w, ξ none = 0 → (∀ w', len w' < len w → ξ (some w') = 0) → ξ (some w) ∈ TC)
    (hv : μ * dim Q' + (bA + Fintype.card V * bC - Δ) ≤ dim Q) :
    μ * dim (Q'.map (entry none)) + bA - Δ ≤ dim (Q.map (entry none)) ∧
    ∃ U U' : Submodule F M, U ≤ TC ∧ lowerBy v j U ≤ U' ∧ FiniteDimensional F U' ∧
      μ * dim U' + bC - (Fintype.card V + 1) * Δ ≤ dim U ∧
      ∀ ξ ∈ Q', ∀ w, ξ none = 0 → (∀ w', len w' < len w → ξ (some w') = 0) → ξ (some w) ∈ U' := by
  classical
  have : FiniteDimensional F Q' := by rw [hQ']; infer_instance
  -- Let `f I` be the value of χ on what is left after the vertices in I.
  let f : Finset V → ℝ := fun I => dim (beyond Q I) - μ * dim (beyond Q' I)
  have inC : ∀ I w, (∀ w', len w' < len w → w' ∈ I) → (beyond Q I).map (entry (some w)) ≤ TC := by
    rintro I w hI _ ⟨ξ, hξ, rfl⟩
    obtain ⟨inQ, root, others⟩ := mem_beyond.1 hξ
    exact hC ξ inQ w root fun w' hl => others w' (hI w' hl)
  have isModule : ∀ I w, lowerBy v j ((beyond Q I).map (entry (some w))) ≤
      (beyond Q' I).map (entry (some w)) := by
    intro I w
    rw [← map_entry_lowerBy, hQ']
    exact Submodule.map_mono (lowerBy_beyond_le Q I)
  have hf : ∀ I w, f I = f (insert w I) + (dim ((beyond Q I).map (entry (some w))) -
      μ * dim ((beyond Q' I).map (entry (some w)))) := by
    intro I w
    show dim _ - μ * dim _ = dim _ - μ * dim _ + _
    rw [dim_beyond_insert Q I w, dim_beyond_insert Q' I w]
    ring
  -- Each further layer takes at most bC from it.
  have fill := telescope_by_length len f bC fun I w hI => by
    have := cC.dim_le_of_le hμ (inC I w hI) (isModule I w)
    rw [hf I w]
    linarith
  have huniv : f Finset.univ = 0 := by simp [f, dim_beyond_univ]
  have top := fill Finset.univ fun _ _ w' _ => Finset.mem_univ w'
  have upper := dim_eq_beyond_add_root Q
  have lower : μ * dim Q' = μ * dim (beyond Q' ∅) + μ * dim (Q'.map (entry none)) := by
    rw [dim_eq_beyond_add_root Q', mul_add]
  have start : f ∅ = dim (beyond Q ∅) - μ * dim (beyond Q' ∅) := rfl
  have layers := top (Fintype.card V) ∅ (Finset.empty_subset _) (by simp)
  have root := cA.dim_le_of_le hμ (P := Q.map (entry none)) (Q := Q'.map (entry none))
    (Submodule.map_le_iff_le_comap.2 hA) (by rw [hQ', map_entry_lowerBy])
  refine ⟨by linarith, ?_⟩
  -- Any vertex may be listed first among those of its depth, and its layer is then within Δ of bC.
  let I : V → Finset V := fun w => Finset.univ.filter fun w' => len w' < len w
  have hI : ∀ w w', w' ∈ I w ↔ len w' < len w := by simp [I]
  have nearly_worst : ∀ w, μ * dim ((beyond Q' (I w)).map (entry (some w))) + bC - Δ ≤
      dim ((beyond Q (I w)).map (entry (some w))) := by
    intro w
    have hw : w ∉ I w := fun h => lt_irrefl _ ((hI w w).1 h)
    have before := fill (I w) (fun w' h1 w'' h2 => (hI w w'').2 (h2.trans ((hI w w').1 h1)))
      (I w).card ∅ (Finset.empty_subset _) (by rw [Finset.card_empty, zero_add])
    have card : (insert w (I w)).card = (I w).card + 1 := Finset.card_insert_of_notMem hw
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (Finset.card_le_univ (insert w (I w)))
    have after := top a (insert w (I w)) (Finset.subset_univ _) (by rw [Finset.card_univ, ha])
    have here := hf (I w) w
    have total : (Fintype.card V : ℝ) * bC = (I w).card * bC + bC + a * bC := by
      rw [ha, card]
      push_cast
      ring
    linarith
  -- Join these quotients of C one at a time.
  have all : ∀ J : Finset V, ∃ U U' : Submodule F M, U ≤ TC ∧ lowerBy v j U ≤ U' ∧ FiniteDimensional F U' ∧
      μ * dim U' + bC - (J.card + 1) * Δ ≤ dim U ∧
      ∀ w ∈ J, (beyond Q' (I w)).map (entry (some w)) ≤ U' := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨_, _, inC (I w₀) w₀ fun w' => (hI w₀ w').2, isModule _ _, inferInstance,
        by simpa using nearly_worst w₀, by simp⟩
    | insert w J hw ih =>
      obtain ⟨U, U', hU, images, _, worst, covers⟩ := ih
      have layer := inC (I w) w fun w' => (hI w w').2
      refine ⟨_, _, sup_le hU layer, (lowerBy_sup ..).trans_le (sup_le_sup images (isModule _ _)), inferInstance, ?_,
        (Finset.forall_mem_insert ..).2 ⟨le_sup_right, fun w' hw' => (covers w' hw').trans le_sup_left⟩⟩
      rw [Finset.card_insert_of_notMem hw, Nat.cast_succ]
      linarith [nearly_worst_sup cC hμ hU layer images (isModule _ _) worst (nearly_worst w)]
  obtain ⟨U, U', hU, images, finite, worst, covers⟩ := all Finset.univ
  exact ⟨U, U', hU, images, finite, worst, fun ξ hξ w h0 hs => covers w (Finset.mem_univ w)
    ⟨ξ, mem_beyond.2 ⟨hξ, h0, fun w' hw' => hs w' ((hI w w').1 hw')⟩, rfl⟩⟩

end Froberg.Dual
