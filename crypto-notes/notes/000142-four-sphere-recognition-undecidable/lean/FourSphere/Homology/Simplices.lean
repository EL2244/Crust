import FourSphere.Definitions.Complexes

/-!
# Simplices, supports and open stars
-/
noncomputable section

namespace FourSphere.Homology

open Set

/-- The closed simplex with the vertices `σ`. -/
def simplex (σ : Finset ℕ) : Set (ℕ → ℝ) := {x | (∀ v, 0 ≤ x v) ∧ (∀ v ∉ σ, x v = 0) ∧ ∑ v ∈ σ, x v = 1}

open Classical in
/-- The simplex that has `x` in its interior. -/
def support (x : ℕ → ℝ) : Finset ℕ := if h : {v | 0 < x v}.Finite then h.toFinset else ∅

/-- The open star of `σ`: the points whose support contains `σ`. -/
def openStar (σ : Finset ℕ) : Set (ℕ → ℝ) := {x | ∀ v ∈ σ, 0 < x v}

def barycentre (σ : Finset ℕ) (v : ℕ) : ℝ := if v ∈ σ then (σ.card : ℝ)⁻¹ else 0

variable {K : SimplicialComplex} {σ τ : Finset ℕ} {x y : ℕ → ℝ} {v : ℕ}

theorem simplex_subset_space (h : σ ∈ K.faces) : simplex σ ⊆ K.space := fun _ hx => ⟨σ, h, hx⟩

theorem simplex_mono (h : τ ⊆ σ) : simplex τ ⊆ simplex σ := fun _ hx =>
  ⟨hx.1, fun v hv => hx.2.1 v fun mem => hv (h mem), (Finset.sum_subset h fun v _ => hx.2.1 v).symm.trans hx.2.2⟩

theorem convex_simplex : Convex ℝ (simplex σ) := fun x hx y hy s t hs ht sum =>
  ⟨fun v => add_nonneg (mul_nonneg hs (hx.1 v)) (mul_nonneg ht (hy.1 v)),
    fun v hv => by simp [hx.2.1 v hv, hy.2.1 v hv],
    by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2, hy.2.2, sum]⟩

theorem isCompact_simplex : IsCompact (simplex σ) := by
  refine (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_
    fun x hx v _ => ⟨hx.1 v, ?_⟩
  · rw [show simplex σ = (⋂ v, {x | 0 ≤ x v}) ∩
      ((⋂ v ∉ σ, {x | x v = 0}) ∩ {x | ∑ v ∈ σ, x v = 1}) by ext; simp [simplex]]
    exact (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
      ((isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  · by_cases hv : v ∈ σ
    · exact hx.2.2 ▸ Finset.single_le_sum (fun v _ => hx.1 v) hv
    · exact (hx.2.1 v hv).trans_le zero_le_one

theorem eq_sum_vertices (hx : x ∈ simplex σ) : x = ∑ v ∈ σ, x v • barycentre {v} := by
  ext u
  by_cases hu : u ∈ σ <;> simp [barycentre, hu, hx.2.1]

theorem continuousOn_affine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (ℕ → ℝ) →ᵃ[ℝ] F) :
    ContinuousOn A (simplex σ) :=
  (show Continuous fun x : ℕ → ℝ => ∑ v ∈ σ, x v • A.linear (barycentre {v}) + A 0 by fun_prop).continuousOn.congr
    fun x hx => (congrArg A (eq_sum_vertices hx)).trans ((congrFun A.decomp _).trans (by simp))

theorem mem_support (hx : x ∈ simplex σ) : v ∈ support x ↔ 0 < x v := by
  have : {v | 0 < x v}.Finite := σ.finite_toSet.subset fun v pos => by_contra fun hv => ne_of_gt pos (hx.2.1 v hv)
  simp [support, this]

theorem support_subset (hx : x ∈ simplex σ) : support x ⊆ σ :=
  fun v mem => by_contra fun hv => ((mem_support hx).1 mem).ne' (hx.2.1 v hv)

theorem mem_simplex_support (hx : x ∈ K.space) : x ∈ simplex (support x) := by
  obtain ⟨σ, -, hx⟩ := hx
  have zero (v) (hv : v ∉ support x) : x v = 0 := (not_lt.1 (mt (mem_support hx).2 hv)).antisymm (hx.1 v)
  exact ⟨hx.1, zero, (Finset.sum_subset (support_subset hx) fun v _ => zero v).trans hx.2.2⟩

theorem support_mem_faces : x ∈ K.space → support x ∈ K.faces :=
  fun ⟨_, hσ, hx⟩ => K.down_closed _ hσ _ (support_subset hx)

theorem support_nonempty (hx : x ∈ K.space) : (support x).Nonempty :=
  Finset.nonempty_iff_ne_empty.2 fun e => by simpa [e] using (mem_simplex_support hx).2.2

theorem mem_openStar (hx : x ∈ K.space) : x ∈ openStar σ ↔ σ ⊆ support x :=
  forall₂_congr fun _ _ => (mem_support (mem_simplex_support hx)).symm

theorem support_eq (hx : x ∈ simplex σ) (inside : x ∈ openStar σ) : support x = σ :=
  (support_subset hx).antisymm fun v hv => (mem_support hx).2 (inside v hv)

theorem isOpen_openStar : IsOpen (openStar σ) := isOpen_iff_eventually.2 fun _ hx =>
  (Filter.eventually_all_finset σ).2 fun v hv =>
    (isOpen_lt continuous_const (continuous_apply v)).eventually_mem (hx v hv)

theorem convex_openStar : Convex ℝ (openStar σ) := fun _ hx _ hy _ _ hs ht sum v hv =>
  convex_Ioi (0 : ℝ) (hx v hv) (hy v hv) hs ht sum

theorem barycentre_mem_simplex (ne : σ.Nonempty) : barycentre σ ∈ simplex σ := by
  refine ⟨fun v => ?_, fun _ hv => ite_eq_right hv, ?_⟩
  · unfold barycentre
    split_ifs <;> simp
  · rw [Finset.sum_congr rfl fun v hv => show barycentre σ v = (σ.card : ℝ)⁻¹ from ite_eq_left hv]
    simp [ne.ne_empty]

theorem barycentre_mem_openStar (h : τ ⊆ σ) : barycentre σ ∈ openStar τ := fun v hv => by
  rw [barycentre, ite_eq_left (h hv)]
  exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, h hv⟩))

theorem support_barycentre (ne : σ.Nonempty) : support (barycentre σ) = σ :=
  support_eq (barycentre_mem_simplex ne) (barycentre_mem_openStar subset_rfl)

/-- The centre of a face is joined, within its open star, to the centre of any larger simplex. -/
theorem joinedIn_barycentre (ne : τ.Nonempty) (sub : τ ⊆ σ) :
    JoinedIn (openStar τ ∩ simplex σ) (barycentre τ) (barycentre σ) :=
  .of_segment_subset <| (convex_openStar.inter convex_simplex).segment_subset
    ⟨barycentre_mem_openStar subset_rfl, simplex_mono sub (barycentre_mem_simplex ne)⟩
    ⟨barycentre_mem_openStar sub, barycentre_mem_simplex (ne.mono sub)⟩

/-- The interior of a simplex is dense in it. -/
theorem exists_interior_point {V : Set (ℕ → ℝ)} (hV : IsOpen V) (mem : x ∈ V) (hx : x ∈ simplex σ) :
    ∃ y ∈ V, y ∈ simplex σ ∧ support y = σ := by
  have ne : σ.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by simpa [e] using hx.2.2
  obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.1
    (hV.preimage (show Continuous fun t : ℝ => x + t • (barycentre σ - x) by fun_prop)) 0 (by simpa using mem)
  obtain ⟨t, t_pos, small⟩ := exists_between (lt_min pos one_pos)
  rw [lt_min_iff] at small
  have : x + t • (barycentre σ - x) = (1 - t) • x + t • barycentre σ := by module
  have inside := convex_simplex hx (barycentre_mem_simplex ne) (sub_nonneg.2 small.2.le) t_pos.le (sub_add_cancel 1 t)
  refine ⟨_, this ▸ sub (a := t) (by simpa [abs_of_pos t_pos] using small.1), inside, support_eq inside fun v hv => ?_⟩
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 small.2.le) (hx.1 v))
    (mul_pos t_pos (barycentre_mem_openStar subset_rfl v hv))

/-- A function that does not change when the support grows is constant on connected sets. -/
theorem eq_of_isPreconnected {β : Type} {X : Set (ℕ → ℝ)} (f : (ℕ → ℝ) → β) (connected : IsPreconnected X)
    (sub : X ⊆ K.space) (hx : x ∈ X) (hy : y ∈ X) (h : ∀ a ∈ X, ∀ b ∈ X, support a ⊆ support b → f a = f b) :
    f x = f y := by
  refine connected.induction₂ (f · = f ·) (fun a ha => ?_) (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy
  filter_upwards [inter_mem_nhdsWithin X (isOpen_openStar.mem_nhds ((mem_openStar (sub ha)).2 subset_rfl))] with b hb
  exact h a ha b hb.1 ((mem_openStar (sub hb.1)).1 hb.2)

end FourSphere.Homology
