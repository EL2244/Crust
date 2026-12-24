import RelationGap.Background.FundamentalGroup.Spelling

/-!
# A cocycle is determined by its values on the 1-cells

More exactly, two cocycles on a CW complex that agree on the 1-cells differ by a coboundary. This is the half of
van Kampen's theorem that says that the 1-cells generate.
-/

noncomputable section

open Set Filter Topology

namespace RelationGap

open Disc

variable {X J Γ T : Type} [TopologicalSpace X] [Group Γ] {n : ℕ} {A B : Set X} {Φ : J → C(Disc n, X)}

/-- Spheres of positive dimension are path-connected, so a function that no edge changes is constant. -/
theorem Disc.constant_on_sphere (g : Disc (n + 2) → T)
    (h : ∀ σ : C(Δ 1, Disc (n + 2)), (∀ x, σ x ∈ sphere _) → g (σ (vertex 1)) = g (σ (vertex 0))) :
    ∃ k, ∀ x ∈ sphere (n + 2), g x = k := by
  obtain ⟨p, -, joined⟩ := Disc.isPathConnected_sphere n
  refine ⟨g p, fun x hx => ?_⟩
  obtain ⟨γ, hγ⟩ := joined hx
  simpa [Path.toEdge] using h γ.toEdge fun _ => hγ _

namespace Attachment

variable {c c' : C(Δ 1, X) → Γ}

/-- Two cocycles that agree on A and on the cells agree on the edges that avoid the inner halves of the cells, because
such an edge can be pushed into A. -/
theorem cocycle_eq_on_collar (h : Attachment A B Φ) (hc : IsCocycle B c) (hc' : IsCocycle B c')
    (hA : ∀ σ : C(Δ 1, X), (∀ x, σ x ∈ A) → c' σ = c σ) (hΦ : ∀ j σ, c' ((Φ j).comp σ) = c ((Φ j).comp σ))
    (σ : C(Δ 1, X)) (hB : ∀ s, σ s ∈ B) (hσ : ∀ s j x, Φ j x = σ s → 1 / 2 < ‖x.1‖) : c' σ = c σ := by
  obtain ⟨H, hH, hHA, hHΦ⟩ := h.exists_push
  let S : C(I × Δ 1, X) := ⟨fun p => H (p.1, σ p.2), hH.comp_continuous (by fun_prop) fun p => ⟨trivial, hB _⟩⟩
  let track (s : Δ 1) : C(Δ 1, X) := { toFun x := S (affine ![0, 1] x, s) }
  have hS (s : Δ 1) : (∀ t, S (t, s) ∈ B) ∧ S (0, s) = σ s ∧ S (1, s) ∈ A ∧ c' (track s) = c (track s) := by
    obtain ha | ⟨j, x, hx⟩ := h.mem_iff.1 (hB s)
    · have e (t : I) : S (t, s) = σ s := hHA t _ ha
      exact ⟨fun t => e t ▸ hB s, e 0, e 1 ▸ ha, hA _ fun _ => show S _ ∈ A from (e _).symm ▸ ha⟩
    · have e (t : I) : S (t, s) = Φ j (expand (t, x)) := by rw [← hHΦ, hx]; rfl
      have : track s = (Φ j).comp { toFun y := expand (affine ![0, 1] y, x) } := ContinuousMap.ext fun _ => e _
      exact ⟨fun t => e t ▸ h.cell_mem _ _, by rw [e, expand_zero, hx],
        e 1 ▸ h.cell_mem_iff.2 (expand_one_mem_sphere (hσ s j x hx).le), this ▸ hΦ j _⟩
  have square {c : C(Δ 1, X) → Γ} (hc : IsCocycle B c) :=
    hc.square S (fun p => (hS p.2).1 p.1) (τ := { toFun s := S (1, s) }) (α := track (vertex 0)) (β := track (vertex 1))
      (fun s => (hS s).2.1) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have := square hc'
  rwa [(hS _).2.2.2, (hS _).2.2.2, hA { toFun s := S (1, s) } fun s => (hS s).2.2.1, ← square hc, mul_left_inj] at this

/-- Two cocycles that agree on A and on the cells agree on B, because every edge is made of short ones. -/
theorem cocycle_eq (h : Attachment A B Φ) (hc : IsCocycle B c) (hc' : IsCocycle B c')
    (hA : ∀ σ : C(Δ 1, X), (∀ x, σ x ∈ A) → c' σ = c σ) (hΦ : ∀ j σ, c' ((Φ j).comp σ) = c ((Φ j).comp σ))
    (σ : C(Δ 1, X)) (hσ : ∀ s, σ s ∈ B) : c' σ = c σ := by
  have short (b : X) (hb : b ∈ B) : ∃ V ∈ 𝓝[B] b, ∀ σ : C(Δ 1, X), (∀ s, σ s ∈ B) → (∀ s, σ s ∈ V) → c' σ = c σ := by
    by_cases hcollar : ∀ j x, Φ j x = b → 1 / 2 < ‖x.1‖
    · exact ⟨_, h.openIn_collar b hb hcollar, h.cocycle_eq_on_collar hc hc' hA hΦ⟩
    push Not at hcollar
    obtain ⟨j, x, rfl, hx⟩ := hcollar
    have hopen : IsOpen (sphere n)ᶜ := isClosed_sphere.isOpen_compl
    refine ⟨_, h.openIn_image j hopen (fun _ => id) _ hb ⟨x, fun (hx' : _ = _) => by linarith, rfl⟩, fun σ hB hV => ?_⟩
    choose f hf hfσ using hV
    have hcont : Continuous f := continuous_def.2 fun V hV => isOpen_iff_eventually.2 fun s hs => by
      filter_upwards [tendsto_nhdsWithin_iff.2 ⟨σ.continuous.tendsto s, .of_forall hB⟩
        (h.openIn_image j (hV.inter hopen) (fun _ => And.right) _ (hB s) ⟨f s, ⟨hs, hf s⟩, hfσ s⟩)] with t ⟨y, hy, hyt⟩
      exact show f t ∈ V from (h.injective hy.2 (hyt.trans (hfσ t).symm)).2 ▸ hy.1
    exact (ContinuousMap.ext hfσ : (Φ j).comp ⟨f, hcont⟩ = σ) ▸ hΦ j _
  have agree : IsLocallyConstant fun s => c' (edge σ (vertex 0) s) = c (edge σ (vertex 0) s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    obtain ⟨V, hV, hshort⟩ := short _ (hσ s)
    filter_upwards [eventually_affine_mem (V := σ ⁻¹' V)
      (tendsto_nhdsWithin_iff.2 ⟨σ.continuous.tendsto s, .of_forall hσ⟩ hV)] with t ht
    rw [← hc.edge_mul_edge σ hσ _ s t, ← hc'.edge_mul_edge σ hσ _ s t, hshort (edge σ s t) (fun _ => hσ _) ht,
      mul_left_inj]
  refine (hc'.comp_eq_edge σ hσ (.id _)).trans <|
    ((agree.apply_eq_of_preconnectedSpace (vertex 0) (vertex 1)).mp ?_).trans (hc.comp_eq_edge σ hσ (.id _)).symm
  rw [mul_eq_left.1 (hc.edge_mul_edge σ hσ (vertex 0) _ _), mul_eq_left.1 (hc'.edge_mul_edge σ hσ (vertex 0) _ _)]

/-- Suppose that two cocycles differ on A by the coboundary of `g`. Each radius of a cell dictates a value of `g` at the
centre. If the radii agree, then `g` extends over the cells. -/
theorem exists_gauge (h : Attachment A B Φ) (hc : IsCocycle B c) (hc' : IsCocycle B c') {g : X → Γ}
    (hg : ∀ σ : C(Δ 1, X), (∀ x, σ x ∈ A) → c' σ = gauge g c σ) (k : J → Γ)
    (hk : ∀ j, ∀ x ∈ sphere n, c' (edge (Φ j) 0 x) * g (Φ j x) * (c (edge (Φ j) 0 x))⁻¹ = k j) :
    ∃ g' : X → Γ, ∀ σ : C(Δ 1, X), (∀ x, σ x ∈ B) → c' σ = gauge g' c σ := by
  obtain ⟨g', hA, hΦ⟩ := h.exists_glue g (fun j x => (c' (edge (Φ j) 0 x))⁻¹ * k j * c (edge (Φ j) 0 x))
    fun j x hx => by simp [← hk j x hx, mul_assoc]
  refine ⟨g', h.cocycle_eq (hc.gauge g') hc' (fun σ hσ => by simp only [hg σ hσ, gauge, hA _ (hσ _)]) fun j σ => ?_⟩
  simp [gauge, hΦ, hc.comp_eq_edge _ (h.cell_mem j), hc'.comp_eq_edge _ (h.cell_mem j), mul_assoc,
    ← hc.edge_mul_edge _ (h.cell_mem j) 0 (σ (vertex 0)) (σ (vertex 1)),
    ← hc'.edge_mul_edge _ (h.cell_mem j) 0 (σ (vertex 0)) (σ (vertex 1))]

end Attachment

/-- Two cocycles that agree on the 1-cells differ by a coboundary. -/
theorem CWSpace.exists_gauge (Y : CWSpace) {c c' : C(Δ 1, Y) → Γ} (hc : IsCocycle (Y.below (n + 2)) c)
    (hc' : IsCocycle (Y.below (n + 2)) c') (h : ∀ e, c' (along (Y.map e)) = c (along (Y.map e))) :
    ∃ g : Y → Γ, ∀ σ : C(Δ 1, Y), (∀ x, σ x ∈ Y.below (n + 2)) → c' σ = gauge g c σ := by
  induction n with
  | zero =>
    -- They are equal on the 0-skeleton, and the two radii of a 1-cell agree by hypothesis.
    have h₀ := (Y.attachment 0).cocycle_eq (hc.mono (Y.below_mono one_le_two)) (hc'.mono (Y.below_mono one_le_two))
      (fun σ hσ => by simpa using hσ (vertex 0)) fun v σ => by
        have hv := Y.below_mono one_le_two ((Y.attachment 0).cell_mem v 0)
        have : (Y.map v).comp σ = .const _ (Y.map v 0) :=
          ContinuousMap.ext fun _ => congrArg (Y.map v) (Subsingleton.elim _ _)
        rw [this, hc.const hv, hc'.const hv]
    refine (Y.attachment 1).exists_gauge hc hc' (g := 1) (by simpa [gauge] using h₀)
      (fun e => c' (edge (Y.map e) 0 left) * (c (edge (Y.map e) 0 left))⁻¹) fun e x hx => ?_
    obtain rfl | rfl := sphere_one.le hx
    · simp
    · have he := (Y.attachment 1).cell_mem e
      rw [← hc.edge_mul_edge _ he 0 left right, ← hc'.edge_mul_edge _ he 0 left right, ← along, h]
      simp [mul_assoc]
  | succ n ih =>
    -- The radii of a higher cell agree because its boundary is connected.
    have hA := Y.attachment (n + 2)
    obtain ⟨g, hg⟩ := ih (hc.mono hA.subset) (hc'.mono hA.subset)
    choose k hk using fun e : Y.Cell (n + 2) =>
      constant_on_sphere (fun x => c' (edge (Y.map e) 0 x) * g (Y.map e x) * (c (edge (Y.map e) 0 x))⁻¹) fun σ hσ => by
        have he := hA.cell_mem e
        rw [← hc.edge_mul_edge _ he 0 (σ (vertex 0)), ← hc'.edge_mul_edge _ he 0 (σ (vertex 0)), ← hc.comp_eq_edge _ he,
          ← hc'.comp_eq_edge _ he, hg ((Y.map e).comp σ) fun x => hA.cell_mem_iff.2 (hσ x)]
        simp [gauge, mul_assoc]
    exact hA.exists_gauge hc hc' hg k hk

end RelationGap
