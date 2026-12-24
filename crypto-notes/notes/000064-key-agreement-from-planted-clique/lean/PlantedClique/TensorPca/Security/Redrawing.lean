import PlantedClique.TensorPca.OneRun
import PlantedClique.TensorPca.Security.HiddenSpikes

/-!
# In a null run, Alice's directions can be redrawn

Bob's reply and the turns cut Alice's space into blocks and a last line. In a null run she uses her direction `c` only
in the turns, and we may give the part of `c` in each block a fresh uniform direction. That changes neither the law of
the cores nor anything that Eve sees. So we can fix the cores, and still treat Alice's spikes as the random spikes of
`HiddenSpikes`.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {k n t : ℕ} {s : ℝ}

/-! ## Redrawing -/

/-- **Lemma 14.8(a),** for the core. Redrawing Alice's direction does not change its law. -/
theorem core_redraw [NeZero n] :
    ((core n t s).bind fun ω => (redraw ω.subspaces ω.c).map fun c => ⟨ω.ξ, ω.d, ω.X, c, ω.bases⟩) = core n t s := by
  rw [core, Random.bind_bind _]
  refine Random.bind_congr_ae (ae_reply.mono fun (ξ, d, X) ⟨hd, hF⟩ => ?_)
  simp only [talk, Core.subspaces]
  conv_rhs => rw [redraw_alice hF (ne_zero_of_unit hd)]
  flatten

/-- The cores, with other directions for Alice. -/
def redirect (ω : Cores k n) (c : Fin k → Vec n (turnCount k + 1)) : Cores k n := fun u => { ω u with c := c u }

@[fun_prop] theorem measurable_redirect {ω : Ω → Cores k n} {c : Ω → Fin k → Vec n (turnCount k + 1)}
    (hω : Measurable ω) (hc : Measurable c) : Measurable fun a => redirect (ω a) (c a) := by
  unfold redirect; fun_prop

/-- Fresh directions and a signal for Alice, given the cores `ω`. -/
abbrev aliceUnknowns (H : Network k) (ω : Cores k n) :=
  unknowns H (side k n) (fun u => (ω u).subspaces) fun u => (ω u).c

/-- The null run with the cores `ω`, and with these directions and this signal. -/
abbrev redrawnRun (H : Network k) (ω : Cores k n) : Random (Cores k n × Tensors k n) :=
  (aliceUnknowns H ω).map fun (c, φ) => (redirect ω c, φ)

/-- If the cores `ω` are random, then this is a null run again. -/
theorem nullRun_redraw [NeZero n] (H : Network k) :
    nullRun H n = (cores k n).bind fun ω => redrawnRun H ω := by
  conv_lhs => rw [nullRun, cores, oneCore, ← core_redraw]
  simp (disch := fun_prop) only [Random.iid, Random.pi_bind, Random.pi_map, redrawnRun, aliceUnknowns, unknowns]
  flatten
  rfl

/-- Eve sees no difference, because Alice's last numbers stay the same. -/
theorem ae_outcomes_redirect [NeZero n] (H : Network k) {ω : Cores k n} (regular : ∀ u, (ω u).Regular)
    (ψ : Tensors k n) : ∀ᵐ p ∂(aliceUnknowns H ω).toMeasure, outcomes (redirect ω p.1) ψ = outcomes ω ψ := by
  filter_upwards [ae_unknowns (fun u => (regular u).orthonormal) fun u => (regular u).alice] with (c, _) ⟨_, _, last⟩
  funext G u
  have same : (redirect ω c u).α = (ω u).α := (Core.α_eq _).trans ((last u).trans (Core.α_eq _).symm)
  simp only [outcomes, Core.outcome, same]
  rfl

/-! ## The directions stay hidden -/

/-- **The first half of Lemma 14.8(c),** for the core. The subspaces hide Alice's direction, except with a probability
that is below every power of `1 / n`. -/
theorem core_hides (t A : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ s,
    ((core n t s).pr fun ω => ¬Hides ω.subspaces ω.c) ≤ 1 / (n : ℝ) ^ A := by
  filter_upwards [alice_is_hidden t A, eventually_neZero] with n hidden _ s
  exact Random.pr_bind_le <| ae_reply.mono fun p ⟨hd, hF⟩ =>
    (Random.pr_map _).trans_le (hidden _ _ hF (ne_zero_of_unit hd))

/-- A union bound over the nodes costs at most a factor `n`. -/
theorem pr_some_node_le [NeZero n] {μ : Random Ω} {E : Ω → Prop} {A : ℕ} (rare : μ.pr E ≤ 1 / (n : ℝ) ^ (A + 1))
    (few : k ≤ n) (hE : Measurable E := by fun_prop) :
    ((μ.iid (Fin k)).pr fun ω => ∃ u, E (ω u)) ≤ 1 / (n : ℝ) ^ A := by
  have one := one_le_cast n
  calc _ ≤ Fintype.card (Fin k) * (1 / (n : ℝ) ^ (A + 1)) := Random.pr_iid_exists_le rare hE
    _ ≤ n * (1 / (n : ℝ) ^ (A + 1)) := by rw [Fintype.card_fin]; gcongr
    _ = _ := by rw [pow_succ]; field_simp

/-- So the same holds for all nodes at once. -/
theorem cores_hide (k A : ℕ) : ∀ᶠ n : ℕ in atTop,
    ((cores k n).pr fun ω => ∃ u, ¬Hides (ω u).subspaces (ω u).c) ≤ 1 / (n : ℝ) ^ A := by
  filter_upwards [core_hides (turnCount k) (A + 1), eventually_gt_atTop k] with n hidden large
  have : NeZero n := ⟨by omega⟩
  exact pr_some_node_le (hidden _) large.le

end PlantedClique.Pca
