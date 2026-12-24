import FourSphere.Homotopy.Spheres

/-!
# Simple connectivity, read off from the edges

Label the edges of a complex with elements of a group, so that the labels multiply correctly within each face. If every
such labelling comes from labels on the vertices, then a connected complex is simply connected.
-/
namespace FourSphere

/-- Every labelling of the edges that is consistent on each face comes from a labelling of the vertices. -/
def CocyclesTrivial (F : Finset (Finset ℕ)) : Prop :=
  ∀ (G : Type) [Group G] (g : ℕ → ℕ → G), (∀ σ ∈ F, ∀ i ∈ σ, ∀ j ∈ σ, ∀ k ∈ σ, g i j * g j k = g i k) →
    ∃ a : ℕ → G, ∀ σ ∈ F, ∀ i ∈ σ, ∀ j ∈ σ, a i * g i j = a j

namespace SimplicialComplex

variable {K : SimplicialComplex} {σ : Finset ℕ}

/-- The barycentre of a face. -/
theorem exists_mem_openFace (mem : σ ∈ K.faces) (ne : σ.Nonempty) : ∃ c ∈ K.space, ∀ v, 0 < c v ↔ v ∈ σ := by
  have pos : (0 : ℝ) < σ.card := by exact_mod_cast ne.card_pos
  refine ⟨fun v => if v ∈ σ then (σ.card : ℝ)⁻¹ else 0, ⟨σ, mem, fun v => ?_, by simp +contextual, ?_⟩, fun v => ?_⟩
  · by_cases h : v ∈ σ <;> simp [h]
  · simp [pos.ne']
  · by_cases h : v ∈ σ <;> simp [h, ne]

/-- A holonomy has a potential on the open star of each vertex. The differences of the potentials label the edges, and
labels on the vertices join the potentials into one. -/
theorem isSimplyConnected_of_cocyclesTrivial (connected : IsPathConnected K.space) (h : CocyclesTrivial K.faces) :
    IsSimplyConnected K.space := by
  refine connected.isSimplyConnected fun G _ m => ?_
  let star (v : ℕ) : Set (ℕ → ℝ) := {x | 0 < x v} ∩ K.space
  have simple {v w x} (hv : x ∈ star v) (hw : x ∈ star w) : IsSimplyConnected (star v ∩ star w) := by
    obtain ⟨σ, mem, -, zero, -⟩ := hv.2
    obtain ⟨c, hc, support⟩ := exists_mem_openFace (σ := {v, w}) (K.down_closed σ mem _ (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨by_contra fun h => ne_of_gt hv.1 (zero v h), by_contra fun h => ne_of_gt hw.1 (zero w h)⟩)) (by simp)
    rw [show star v ∩ star w = {x | x ∈ K.space ∧ ∀ v, 0 < c v → 0 < x v} by ext; simp [star, support]; tauto]
    exact isSimplyConnected_openStar hc
  have (v : ℕ) : ∃ a : (ℕ → ℝ) → G,
      ∀ (x y : K.space) (p : Path x y), (∀ t, ↑(p t) ∈ star v) → m.hol p = (a x)⁻¹ * a y := by
    obtain ⟨x, hx⟩ | empty := em (star v).Nonempty
    · obtain ⟨a, ha⟩ := (simple hx hx).exists_potential (m.restrict fun _ h => h.1.2)
      exact ⟨a, fun x y p mem => ha _ _ (p.restrict (A := star v ∩ star v) fun t => ⟨mem t, mem t⟩)⟩
    · exact ⟨1, fun _ _ p mem => (empty ⟨_, mem 0⟩).elim⟩
  choose a potential using this
  have (v w : ℕ) : ∃ g : G, ∀ x ∈ star v, x ∈ star w → g = a v x * (a w x)⁻¹ := by
    obtain ⟨x, hx⟩ | empty := em (star v ∩ star w).Nonempty
    · refine ⟨a v x * (a w x)⁻¹, fun y hv hw => ?_⟩
      let p := (simple hx.1 hx.2).isPathConnected.path ⟨x, hx⟩ ⟨y, hv, hw⟩
      have : (a v x)⁻¹ * a v y = (a w x)⁻¹ * a w y :=
        (potential v _ _ (p.mono fun _ h => h.1.2) fun t => (p t).2.1).symm.trans (potential w _ _ _ fun t => (p t).2.2)
      simp [inv_mul_eq_iff_eq_mul.1 this, mul_assoc]
    · exact ⟨1, fun x hv hw => (empty ⟨x, hv, hw⟩).elim⟩
  choose g change using this
  obtain ⟨b, hb⟩ := h G g fun σ mem i hi j hj k hk => by
    obtain ⟨c, hc, support⟩ := exists_mem_openFace mem ⟨i, hi⟩
    have (v w : ℕ) (hv : v ∈ σ) (hw : w ∈ σ) := change v w c ⟨(support v).2 hv, hc⟩ ⟨(support w).2 hw, hc⟩
    simp [this, hi, hj, hk, mul_assoc]
  have cover : ∀ x ∈ K.space, ∃ v, x ∈ star v := fun x hx => by
    have ⟨σ, _, _, _, one⟩ := hx
    by_contra no
    linarith [Finset.sum_nonpos (s := σ) fun v _ => not_lt.1 fun pos : 0 < x v => no ⟨v, pos, hx⟩]
  have (x : ℕ → ℝ) : ∃ c : G, ∀ v, x ∈ star v → c = b v * a v x := by
    obtain ⟨w, hw⟩ | no := em (∃ w, x ∈ star w)
    · obtain ⟨σ, mem, -, zero, -⟩ := hw.2
      have inside {v} (h : x ∈ star v) : v ∈ σ := by_contra fun no => ne_of_gt h.1 (zero v no)
      refine ⟨b w * a w x, fun v hv => ?_⟩
      simp [← hb σ mem v (inside hv) w (inside hw), change v w x hv hw, mul_assoc]
    · exact ⟨1, fun v hv => (no ⟨v, hv⟩).elim⟩
  choose c glued using this
  refine ⟨c, fun _ _ => Path.induction_on_cover (P := fun {x y} p => m.hol p = (c x)⁻¹ * c y)
    (fun v => ⟨_, isOpen_lt continuous_const (continuous_apply v), rfl⟩) cover (fun v x y p mem => ?_)
    (fun p q hp hq => by simp [m.hol_trans, hp, hq, mul_assoc]) fun same hp => (m.hol_homotopic same).symm.trans hp⟩
  rw [potential v x y p mem, glued x v (p.source_mem mem), glued y v (p.target_mem mem)]
  simp [mul_assoc]

end SimplicialComplex

end FourSphere
