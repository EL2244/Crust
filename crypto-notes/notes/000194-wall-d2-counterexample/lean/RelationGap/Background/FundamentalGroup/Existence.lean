import RelationGap.Background.FundamentalGroup.Uniqueness
import RelationGap.Background.Covers.Flat

/-!
# Any values on the 1-cells that satisfy the relators come from a cocycle

This is the half of van Kampen's theorem that says that the 2-cells give all the relations. The cocycle is the holonomy of a
flat connection, which is built one skeleton at a time. It extends over a cell as soon as there is a parallel function
on the boundary of the cell.
-/

noncomputable section

open Set Filter Topology

namespace RelationGap

open Disc

variable {X Z S J Γ : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group Γ] {n : ℕ} {A B : Set X} {τ : X → X → Γ}

/-! ## Parallel functions on spheres -/

theorem IsParallel.union {f : Z → X} {S T : Set Z} {s t : Z → Γ} (hs : IsParallel τ f S s) (ht : IsParallel τ f T t)
    (hS : IsClosed S) (hT : IsClosed T) (k : Γ) (h : ∀ z ∈ S, z ∈ T → s z = k * t z) :
    ∃ u, IsParallel τ f (S ∪ T) u ∧ (∀ z ∈ S, u z = s z) ∧ ∀ z ∈ T, u z = k * t z := by
  classical
  let u (z : Z) := if z ∈ S then s z else k * t z
  have huS (z : Z) (hz : z ∈ S) : u z = s z := ite_eq_left hz
  have huT (z : Z) (hz : z ∈ T) : u z = k * t z := ite_eq_right_iff.2 (h z · hz)
  have piece {S : Set Z} {s : Z → Γ} (k : Γ) (hs : IsParallel τ f S s) (hS : IsClosed S) (hu : ∀ z ∈ S, u z = k * s z)
      (z : Z) : ∀ᶠ w in 𝓝 z, w ∈ S → u w = u z * τ (f z) (f w) := by
    by_cases hz : z ∈ S
    · filter_upwards [eventually_nhdsWithin_iff.1 (hs z hz)] with w hsw hw
      rw [hu w hw, hu z hz, hsw hw, mul_assoc]
    · filter_upwards [hS.compl_mem_nhds hz] with w hw hw' using absurd hw' hw
  refine ⟨u, fun z _ => eventually_nhdsWithin_iff.2 ?_, huS, huT⟩
  filter_upwards [piece 1 hs hS (by simpa using huS) z, piece k ht hT huT z] with w h h' hw using hw.elim h h'

/-- A retract of a disc is closed, and carries a parallel function. -/
theorem IsFlat.exists_parallel_retract (hτ : IsFlat A τ) (f : C(Disc n, X)) {S : Set (Disc n)} (hf : ∀ x ∈ S, f x ∈ A)
    (r : C(Disc n, Disc n)) (hr : ∀ x, r x ∈ S) (hfix : ∀ x ∈ S, r x = x) : IsClosed S ∧ ∃ s, IsParallel τ f S s := by
  obtain ⟨s, hs⟩ := hτ.exists_parallel (f.comp r) fun x => hf _ (hr x)
  have hS : S = {x | r x = x} := Set.ext fun x => ⟨hfix x, fun (hx : r x = x) => hx ▸ hr x⟩
  refine ⟨hS ▸ isClosed_eq r.continuous continuous_id, s, fun x hx => ?_⟩
  filter_upwards [nhdsWithin_mono x (subset_univ S) (hs x trivial), self_mem_nhdsWithin] with y h hy
  simpa [hfix x hx, hfix y hy] using h

/-- The box and the lid each carry a parallel function. If these differ by a constant on the boundary of the lid, they fit
together. -/
theorem IsFlat.exists_box_lid (hτ : IsFlat A τ) (f : C(Disc (n + 1), X)) (hf : ∀ x ∈ sphere _, f x ∈ A) :
    ∃ s t, IsParallel τ f (box n) s ∧ IsParallel τ f (range lid) t ∧ ∀ k, (∀ x ∈ sphere n, s (lid x) = k * t (lid x)) →
      ∃ u, IsParallel τ f (sphere _) u ∧ (∀ x ∈ box n, u x = s x) ∧ ∀ x ∈ range lid, u x = k * t x := by
  rw [sphere_succ] at hf ⊢
  obtain ⟨r, hr, hfix⟩ := exists_retraction n
  have htail : Continuous fun (x : Disc (n + 1)) (i : Fin n) => x.1 i.succ :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  let tail : C(Disc (n + 1), Disc n) := ⟨_, htail.subtype_mk fun x => mem_iff_coord.2 fun _ => mem_iff_coord.1 x.2 _⟩
  obtain ⟨hS, s, hs⟩ := hτ.exists_parallel_retract f (fun x hx => hf x (.inl hx)) r hr hfix
  obtain ⟨hT, t, ht⟩ := hτ.exists_parallel_retract f (fun x hx => hf x (.inr hx)) (lid.comp tail) (fun _ => ⟨_, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; rfl)
  refine ⟨s, t, hs, ht, fun k hk => hs.union ht hS hT k ?_⟩
  rintro _ hx ⟨x, rfl⟩
  exact hk x (lid_mem_box.1 hx)

/-- On two points, a parallel function may change by any factor. -/
theorem IsFlat.exists_parallel_ends (hτ : IsFlat A τ) (f : C(Disc 1, X)) (hf : ∀ x ∈ sphere 1, f x ∈ A) (g : Γ) :
    ∃ u, IsParallel τ f (sphere 1) u ∧ u right = u left * g := by
  obtain ⟨s, t, -, -, glue⟩ := hτ.exists_box_lid f hf
  obtain ⟨u, hu, hus, hut⟩ := glue (s left * g * (t right)⁻¹) fun x hx => (sphere_zero.le hx).elim
  exact ⟨u, hu, by simp [hus _ left_mem_box, hut _ ⟨0, lid_eq_right 0⟩]⟩

/-- On a circle, there is a parallel function if the holonomy is trivial. -/
theorem IsFlat.exists_parallel_circle (hτ : IsFlat A τ) (f : C(Disc 2, X)) (hf : ∀ x ∈ sphere 2, f x ∈ A)
    (h : around (holonomy τ) f = 1) : ∃ u, IsParallel τ f (sphere 2) u := by
  obtain ⟨s, t, hs, ht, glue⟩ := hτ.exists_box_lid f hf
  have step (i j : Fin 4) (hi : i ≠ 0) (hj : i + 1 = j) : s (corner j) = s (corner i) * holonomy τ (side f i) := by
    simpa [side, comp_edge, hj] using hs.holonomy_eq _ (side_mem_box hi)
  have top : t (corner 1) = t (corner 0) * holonomy τ (side f 0) := by
    simpa [side_zero, along, comp_edge, lid_left, lid_right] using ht.holonomy_eq (along lid) fun _ => ⟨_, rfl⟩
  refine (glue (s (corner 0) * (t (corner 0))⁻¹) fun x hx => ?_).imp fun _ => And.left
  obtain rfl | rfl := sphere_one.le hx
  · simp [lid_left]
  · rw [around, mul_assoc, mul_assoc] at h
    rw [lid_right, top, step 3 0 (by decide) rfl, step 2 3 (by decide) rfl, step 1 2 (by decide) rfl,
      eq_inv_of_mul_eq_one_left h]
    simp [mul_assoc]

/-- On a higher sphere there is always one, because the boundary of the lid is connected. -/
theorem IsFlat.exists_parallel_sphere (hτ : IsFlat A τ) (f : C(Disc (n + 3), X)) (hf : ∀ x ∈ sphere _, f x ∈ A) :
    ∃ u, IsParallel τ f (sphere _) u := by
  obtain ⟨s, t, hs, ht, glue⟩ := hτ.exists_box_lid f hf
  obtain ⟨k, hk⟩ := constant_on_sphere (fun x => s (lid x) * (t (lid x))⁻¹) fun σ hσ => by
    have h := hs.holonomy_eq (lid.comp σ) fun x => lid_mem_box.2 (hσ x)
    have h' := ht.holonomy_eq (lid.comp σ) fun _ => ⟨_, rfl⟩
    simp only [ContinuousMap.comp_apply] at h h'
    simp [h, h', mul_assoc]
  exact (glue k fun x hx => mul_inv_eq_iff_eq_mul.1 (hk x hx)).imp fun _ => And.left

/-! ## Extending a connection over cells -/

/-- Outside the inner halves of the cells, push into A and use the old connection. Inside them, declare the radial extension
of `s j` to be parallel. -/
theorem Attachment.exists_flat {Φ : J → C(Disc n, X)} (h : Attachment A B Φ) (hτ : IsFlat A τ) {s : J → Disc n → Γ}
    (hs : ∀ j, IsParallel τ (Φ j) (sphere n) (s j)) :
    ∃ τ' : X → X → Γ, IsFlat B τ' ∧ (∀ σ : C(Δ 1, X), (∀ x, σ x ∈ A) → holonomy τ' σ = holonomy τ σ) ∧
      ∀ j, IsParallel τ' (Φ j) univ fun x => s j (expand (1, x)) := by
  classical
  obtain ⟨H, hH, hHA, hHΦ⟩ := h.exists_push
  obtain ⟨T, -, hT⟩ := h.exists_glue 1 (fun j x => if x ∈ sphere n then 1 else s j (expand (1, x))) fun _ _ hx => ite_eq_left hx
  let V := {b | ∀ j x, Φ j x = b → 1 / 2 < ‖x.1‖}
  let τ' (y z : X) := if y ∈ V then τ (H (1, y)) (H (1, z)) else (T y)⁻¹ * T z
  have hAV : A ⊆ V := fun a ha j x hx => one_half_lt_one.trans_eq (h.cell_mem_iff.1 (hx ▸ ha)).symm
  have hopen : IsOpen (sphere n)ᶜ := isClosed_sphere.isOpen_compl
  have parallel (j : J) (x : Disc n) :
      ∀ᶠ y in 𝓝 x, s j (expand (1, y)) = s j (expand (1, x)) * τ' (Φ j x) (Φ j y) := by
    by_cases hx : Φ j x ∈ V
    · have near : Tendsto (fun y => expand (1, y)) (𝓝 x) (𝓝[sphere n] expand (1, x)) :=
        tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto (f := fun y => expand (1, y)) (by fun_prop) x,
          ((continuous_subtype_val.norm.tendsto x).eventually_const_le (hx j x rfl)).mono fun _ => expand_one_mem_sphere⟩
      simpa only [τ', ite_eq_left hx, hHΦ] using near.eventually (hs j _ (expand_one_mem_sphere (hx j x rfl).le))
    · have hxS : x ∉ sphere n := fun hxS => hx (hAV (h.cell_mem_iff.2 hxS))
      filter_upwards [hopen.mem_nhds hxS] with y (hy : y ∉ _)
      simp only [τ', hT, ite_eq_right hx, ite_eq_right hxS, ite_eq_right hy, mul_inv_cancel_left]
  refine ⟨τ', fun b hb => ?_, fun σ hσ => ?_, fun j x _ => nhdsWithin_le_nhds (parallel j x)⟩
  swap
  · simp only [holonomy, IsParallel, τ', hAV (hσ _), ite_true, hHA _ _ (hσ _)]
  obtain hbV | ⟨j, x, hx, rfl⟩ : b ∈ V ∨ ∃ j, ∃ x ∉ sphere n, Φ j x = b := (em (b ∈ A)).imp (hAV ·) fun hbA =>
    let ⟨j, x, hx⟩ := (h.mem_iff.1 hb).resolve_left hbA
    ⟨j, x, fun hxS => hbA (hx ▸ h.cell_mem_iff.2 hxS), hx⟩
  · have push_mem {b : X} (hb : b ∈ B) (hbV : b ∈ V) : H (1, b) ∈ A := by
      obtain ha | ⟨j, x, rfl⟩ := h.mem_iff.1 hb
      · rwa [hHA _ _ ha]
      · exact hHΦ 1 j x ▸ h.cell_mem_iff.2 (expand_one_mem_sphere (hbV j x rfl).le)
    have near {b : X} (hb : b ∈ B) (hbV : b ∈ V) : Tendsto (fun y => H (1, y)) (𝓝[B] b) (𝓝[A] H (1, b)) :=
      tendsto_nhdsWithin_iff.2 ⟨hH.comp (Continuous.prodMk_right 1).continuousOn (fun _ hy => ⟨trivial, hy⟩) b hb,
        by filter_upwards [self_mem_nhdsWithin, h.openIn_collar b hb hbV] with y using push_mem⟩
    obtain ⟨u, hu⟩ := hτ _ (push_mem hb hbV)
    refine ⟨fun y => u (H (1, y)), ?_⟩
    filter_upwards [self_mem_nhdsWithin, h.openIn_collar b hb hbV, (near hb hbV).eventually hu] with y hy (hyV : y ∈ V) hu
    simpa only [τ', ite_eq_left hyV] using (near hy hyV).eventually hu
  · refine ⟨T, ?_⟩
    filter_upwards [h.openIn_image j hopen (fun _ => id) _ hb ⟨x, hx, rfl⟩]
    rintro _ ⟨y, hy : y ∉ _, rfl⟩
    obtain ⟨W, hW, hWopen, hyW⟩ := eventually_nhds_iff.1 (parallel j y)
    filter_upwards [h.openIn_image j (hWopen.inter hopen) (fun _ => And.right) _ (h.cell_mem j y) ⟨y, ⟨hyW, hy⟩, rfl⟩]
    rintro _ ⟨z, ⟨hzW, hz : z ∉ _⟩, rfl⟩
    rw [hT, hT, ite_eq_right hy, ite_eq_right hz, hW z hzW]

/-! ## CW complexes -/

namespace CWSpace

/-- On the 1-skeleton, the holonomy of the 1-cells can be prescribed freely. -/
theorem exists_flat_graph (Y : CWSpace) (g : Y.Cell 1 → Γ) :
    ∃ τ, IsFlat (Y.below 2) τ ∧ ∀ e, holonomy τ (along (Y.map e)) = g e := by
  obtain ⟨τ₀, hτ₀, -⟩ := (Y.attachment 0).exists_flat (Γ := Γ) (τ := 1) (s := 1) (by simp [IsFlat])
    fun _ x hx => (sphere_zero.le hx).elim
  choose s hs hg using fun e => hτ₀.exists_parallel_ends (Y.map e) (fun _ => (Y.attachment 1).cell_mem_iff.2) (g e)
  obtain ⟨τ, hτ, -, hpar⟩ := (Y.attachment 1).exists_flat hτ₀ hs
  refine ⟨τ, hτ, fun e => ?_⟩
  simpa [along, comp_edge, expand_of_mem_sphere, sphere_one, hg] using
    ((hpar e).holonomy_eq (along (.id _)) fun _ => trivial).symm

/-- On the higher skeleta, it can be prescribed subject to the relators. -/
theorem Spells.exists_flat {Y : CWSpace} {r : J → FreeGroup S} (P : Y.Spells r) (g : S → Γ)
    (hg : ∀ j, FreeGroup.lift g (r j) = 1) (n : ℕ) :
    ∃ τ, IsFlat (Y.below (n + 2)) τ ∧ ∀ s, holonomy τ (along (Y.map (P.oneCell s))) = g s := by
  induction n with
  | zero =>
    obtain ⟨τ, hτ, h⟩ := Y.exists_flat_graph fun e => g (P.oneCell.symm e)
    exact ⟨τ, hτ, by simp [h]⟩
  | succ n ih =>
    obtain ⟨τ, hτ, h⟩ := ih
    have hA := Y.attachment (n + 2)
    have (e : Y.Cell (n + 2)) : ∃ s, IsParallel τ (Y.map e) (sphere _) s := by
      cases n with
      | zero =>
        refine hτ.exists_parallel_circle _ (fun _ => hA.cell_mem_iff.2) (isConj_one_left.1 ?_)
        simpa only [h, hg, Equiv.apply_symm_apply] using P.spells hτ.isCocycle (P.twoCell.symm e)
      | succ n => exact hτ.exists_parallel_sphere _ fun _ => hA.cell_mem_iff.2
    choose s hs using this
    obtain ⟨τ', hτ', old, -⟩ := hA.exists_flat hτ hs
    exact ⟨τ', hτ', fun s =>
      (old _ fun _ => Y.below_mono (Nat.le_add_left 2 n) ((Y.attachment 1).cell_mem _ _)).trans (h s)⟩

end CWSpace

end RelationGap
