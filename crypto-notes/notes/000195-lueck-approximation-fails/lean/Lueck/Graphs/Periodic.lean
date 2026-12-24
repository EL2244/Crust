import Lueck.Graphs.Balls
import Lueck.Nullity.Chains

/-!
# The local limit of a periodic graph does not depend on the chain
-/

noncomputable section

open Filter Topology

namespace Lueck

/-- A graph on `T` whose edges carry elements of `Γ`. Going along an edge backwards inverts its element. -/
structure LabelledGraph (T Γ : Type) [Group Γ] where
  labels : T → T → Finset Γ
  symm : ∀ {s t γ}, γ ∈ labels s t → γ⁻¹ ∈ labels t s
  loopless : ∀ t, labels t t = ∅

namespace LabelledGraph

variable {T Γ Q : Type} [Group Γ] [Group Q] (A : LabelledGraph T Γ)

/-- The cover with sheets `Q`, in which an edge with the label `γ` leads from the sheet `g` to the sheet `g * φ γ`. -/
def cover (φ : Γ →* Q) : SimpleGraph (T × Q) where
  Adj v w := ∃ γ ∈ A.labels v.1 w.1, v.2 * φ γ = w.2
  symm := ⟨fun _ _ ⟨γ, h, e⟩ => ⟨γ⁻¹, A.symm h, by simp [← e]⟩⟩
  loopless := ⟨by simp [A.loopless]⟩

variable [Fintype T]

theorem neighbors_subset (φ : Γ →* Q) (v : T × Q) :
    {w | (A.cover φ).Adj v w} ⊆ Set.range fun e : Σ s t, A.labels s t => (e.2.1, v.2 * φ e.2.2) :=
  fun w ⟨γ, h, e⟩ => ⟨⟨v.1, w.1, γ, h⟩, Prod.ext rfl e⟩

/-- Along a residual chain, the projection from the infinite graph is eventually an isomorphism on the balls of a given
radius, edge by edge. -/
theorem eventually_iso (c : ResidualChain Γ) (r : ℕ) (t : T) : ∀ᶠ n in atTop, ∀ g : Γ ⧸ c.term n,
    (∃ e : (A.cover (.id Γ)).induce ((A.cover (.id Γ)).ball (t, 1) (r + 1)) ≃g
        (A.cover (QuotientGroup.mk' (c.term n))).induce ((A.cover (QuotientGroup.mk' (c.term n))).ball (t, g) (r + 1)),
      ∀ v, (e v).val = (v.val.1, g * v.val.2)) ∧
    ∀ v ∈ (A.cover (.id Γ)).ball (t, 1) (r + 1), ∀ w ∈ (A.cover (.id Γ)).ball (t, 1) (r + 1), ∀ γ ∈ A.labels v.1 w.1,
      g * v.2 * γ = g * w.2 → v.2 * γ = w.2 := by
  have finite := finite_ball (fun v => (Set.finite_range _).subset (A.neighbors_subset (.id Γ) v)) r (t, 1)
  filter_upwards [finite.eventually_all.2 fun v _ => finite.eventually_all.2 fun w _ =>
    (c.eventually_eq_one (v.2⁻¹ * w.2)).and
    ((A.labels v.1 w.1).eventually_all.2 fun γ _ => c.eventually_eq_one ((v.2 * γ)⁻¹ * w.2))] with n apart g
  have edges (v : T × Γ) (hv) (w : T × Γ) (hw) (γ : Γ) (h) (e : g * v.2 * γ = g * w.2) : v.2 * γ = w.2 :=
    inv_mul_eq_one.1 ((apart v hv w hw).2 γ h (QuotientGroup.eq.1 (mul_left_cancel ((mul_assoc g v.2 γ).symm.trans e))))
  refine ⟨exists_iso_of_covering (fun v : T × Γ => (v.1, g * v.2)) (by simp) ?_ ?_ ?_ ?_, edges⟩
  · exact fun v w ⟨γ, h, e⟩ => ⟨γ, h, by simp [← e, mul_assoc]⟩
  · exact fun v w ⟨γ, h, e⟩ => ⟨(w.1, v.2 * γ), ⟨γ, h, rfl⟩, Prod.ext rfl ((mul_assoc g v.2 γ).symm.trans e)⟩
  · intro v hv w hw e
    obtain ⟨first, second⟩ := Prod.mk.inj e
    exact Prod.ext first (inv_mul_eq_one.1 ((apart v hv w hw).1 (QuotientGroup.eq.1 (mul_left_cancel second))))
  · exact fun v hv w hw ⟨γ, h, e⟩ => ⟨γ, h, edges v hv w hw γ h e⟩

/-- So the balls of a given radius are eventually those of the infinite graph. -/
theorem eventually_sameBall (c : ResidualChain Γ) (r : ℕ) (t : T) :
    ∀ᶠ n in atTop, ∀ g, SameBall r (A.cover (.id Γ)) (t, 1) (A.cover (QuotientGroup.mk' (c.term n))) (t, g) :=
  (A.eventually_iso c r t).mono fun _ h g => let ⟨e, he⟩ := (h g).1; ⟨e, Subtype.ext (by simp [he])⟩

variable [Nonempty T]

/-- The finite cover that belongs to `N`. -/
def finiteCover (N : Subgroup Γ) [N.Normal] [N.FiniteIndex] : FiniteGraph where
  Vertex := T × Γ ⧸ N
  fintype := letI := Fintype.ofFinite (Γ ⧸ N); inferInstance
  graph := A.cover (QuotientGroup.mk' N)

variable (c c' : ResidualChain Γ)

open Classical in
theorem boundedDegree : BoundedDegree fun n => A.finiteCover (c.term n) := by
  classical
  refine ⟨Fintype.card (Σ s t, A.labels s t), fun _ => SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_⟩
  exact Finset.card_le_card_of_surjOn _ fun _ hw =>
    let ⟨e, he⟩ := A.neighbors_subset _ v ((SimpleGraph.mem_neighborFinset ..).1 hw)
    ⟨e, Finset.mem_univ e, he⟩

theorem tendsto_frequency (r : ℕ) {W : Type} (B : SimpleGraph W) (w : W) :
    Tendsto (fun n => (A.finiteCover (c.term n)).frequency r B w) atTop
      (𝓝 ((Nat.card {t // SameBall r (A.cover (.id Γ)) (t, 1) B w} : ℝ) / Nat.card T)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_all.2 (A.eventually_sameBall c r)] with n same
  let split : {v // SameBall r (A.finiteCover (c.term n)).graph v B w} ≃
      {t // SameBall r (A.cover (.id Γ)) (t, 1) B w} × Γ ⧸ c.term n :=
    { toFun v := (⟨v.1.1, (same v.1.1 v.1.2).trans v.2⟩, v.1.2)
      invFun z := ⟨(z.1.1, z.2), (same z.1 z.2).symm.trans z.1.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have vertices : Nat.card (A.finiteCover (c.term n)).Vertex = Nat.card T * Nat.card (Γ ⧸ c.term n) := Nat.card_prod _ _
  rw [FiniteGraph.frequency, Nat.card_congr split, Nat.card_prod, vertices, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

theorem sameLocalLimit : SameLocalLimit (fun n => A.finiteCover (c.term n)) fun n => A.finiteCover (c'.term n) :=
  fun r _ B w => ⟨_, A.tendsto_frequency c r B w, A.tendsto_frequency c' r B w⟩

end LabelledGraph

end Lueck
