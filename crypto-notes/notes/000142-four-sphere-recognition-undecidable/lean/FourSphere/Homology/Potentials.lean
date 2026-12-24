import FourSphere.Homotopy.Gluing
import FourSphere.Homotopy.Marking

/-!
# Spaces on which local potentials glue

If the fundamental group is perfect, then every holonomy with values in an abelian group has a potential. So functions
on open sets that agree up to locally constant differences can be glued. The property survives the removal of a set that
does not disturb simple connectivity on a small scale.
-/
namespace FourSphere.Homology

open Set Filter Topology

variable {E : Type} [TopologicalSpace E] {X Y : Set E}

/-- Every holonomy with values in an abelian group depends only on the ends of the path. -/
def HasPotentials (X : Set E) : Prop :=
  ∀ (A : Type) [CommGroup A] (m : Holonomy X A), ∃ a : E → A, ∀ (x y : X) (p : Path x y), m.hol p = (a x)⁻¹ * a y

theorem hasPotentials_of_perfect {G : Type} [Group G] (marking : Marking X G) (perfect : Group.IsPerfect G) :
    HasPotentials X := by
  intro A _ m
  obtain ⟨f, _, a, ha⟩ := marking.isMarking.exists_induces m (.inclusion Subset.rfl)
  have kills (g : G) : f g = 1 := Abelianization.commutator_subset_ker f Group.IsPerfect.mem_commutator
  exact ⟨a, fun x y p => (ha x y p).trans (by rw [kills, mul_one])⟩

/-- Functions that agree up to locally constant differences can be glued. -/
theorem HasPotentials.glue {ι N : Type} [AddCommGroup N] (h : HasPotentials X) {U : ι → Set E}
    (isOpen : ∀ i, IsOpen (U i)) (cover : ∀ x ∈ X, ∃ i, x ∈ U i) (a : ι → E → N)
    (agree : ∀ i j, ∀ x ∈ X, x ∈ U i → x ∈ U j →
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ X, y ∈ V → a i y - a i x = a j y - a j x) :
    ∃ g : E → N, ∀ i {x y}, JoinedIn (U i ∩ X) x y → g y - g x = a i y - a i x := by
  obtain ⟨m, hm⟩ := Holonomy.exists_of_potentials (X := X) (U := fun i => U i ∩ X) (fun i => ⟨_, isOpen i, rfl⟩)
    (fun x hx => (cover x hx).imp fun _ h => ⟨h, hx⟩) (fun i x => Multiplicative.ofAdd (a i x)) fun i j x hx =>
      (agree i j x hx.1.2 hx.1.1 hx.2.1).imp fun V h => ⟨h.1, h.2.1, fun y near hy => by
        simpa only [inv_mul_eq_div, ← ofAdd_sub] using congrArg Multiplicative.ofAdd (h.2.2 y hy.1.2 near)⟩
  obtain ⟨g, hg⟩ := h _ m
  refine ⟨fun x => (g x).toAdd, fun i x y ⟨p, inside⟩ => ?_⟩
  have := (hg _ _ (p.within fun t => (inside t).2)).symm.trans (hm i _ inside)
  rw [inv_mul_eq_div, inv_mul_eq_div] at this
  exact congrArg Multiplicative.toAdd this

/-- If the open subset `Y` meets arbitrarily small neighbourhoods of each point of `X` in simply connected sets, then
every holonomy extends from `Y` to `X`. -/
theorem HasPotentials.restrict (h : HasPotentials X) (isOpen : IsOpenIn Y X)
    (small : ∀ x ∈ X, ∀ V, IsOpen V → x ∈ V → ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ Y ⊆ V ∧ IsSimplyConnected (W ∩ Y)) :
    HasPotentials Y := by
  intro A _ m
  have sub := isOpen.subset
  have dense {x} (hx : x ∈ X) {P : E → Prop} (near : ∀ᶠ z in 𝓝 x, z ∈ Y → P z) : ∃ z, P z := by
    obtain ⟨V, all, hV, mem⟩ := eventually_nhds_iff.1 near
    obtain ⟨W, -, -, le, simple⟩ := small x hx V hV mem
    obtain ⟨z, hz⟩ := simple.nonempty
    exact ⟨z, all z (le hz) hz.2⟩
  -- Near each point `x`, the holonomy has a potential `a x`.
  have (x) (hx : x ∈ X) : ∃ (W : Set E) (a : E → A), IsOpen W ∧ x ∈ W ∧
      ∀ (u v : Y) (p : Path u v), (∀ t, ↑(p t) ∈ W) → m.hol p = (a u)⁻¹ * a v := by
    obtain ⟨W, hW, mem, -, simple⟩ := small x hx univ isOpen_univ trivial
    obtain ⟨a, ha⟩ := simple.exists_potential (m.restrict inter_subset_right)
    exact ⟨W, a, hW, mem, fun u v p inside => ha _ _ (p.restrict (A := W ∩ Y) fun t => ⟨inside t, (p t).2⟩)⟩
  choose! W a hW mem ha using this
  -- Near a second point `y`, the two potentials differ by a constant `c x y`.
  have (x y) (hx : x ∈ X) (hy : y ∈ W x ∩ X) : ∃ c, ∀ᶠ z in 𝓝 y, z ∈ Y → a x z / a y z = c := by
    obtain ⟨O, hO, inO, le, simple⟩ := small y hy.2 _ ((hW x hx).inter (hW y hy.2)) ⟨hy.1, mem y hy.2⟩
    obtain ⟨u, hu⟩ := simple.nonempty
    refine ⟨a x u / a y u, (hO.eventually_mem inO).mono fun z near hz => ?_⟩
    have p := simple.isPathConnected.path ⟨u, hu⟩ ⟨z, near, hz⟩
    have := (ha x hx _ _ (p.mono inter_subset_right) fun t => (le (p t).2).1).symm.trans
      (ha y hy.2 _ _ _ fun t => (le (p t).2).2)
    rwa [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff_div_eq_div] at this
  choose! c hc using this
  obtain ⟨M, hM⟩ := Holonomy.exists_of_potentials (X := X) (U := fun i : X => W i ∩ X) (fun i => ⟨_, hW i i.2, rfl⟩)
    (fun x hx => ⟨⟨x, hx⟩, mem x hx, hx⟩) (fun i => c i) fun i j x hx => by
      obtain ⟨V, all, hV, inV⟩ := eventually_nhds_iff.1 ((hc i x i.2 hx.1).and (hc j x j.2 hx.2))
      refine ⟨V, hV, inV, fun y near hy => (dense hy.1.2 (P := fun _ => _) ?_).elim fun _ => id⟩
      filter_upwards [hV.eventually_mem near, hc i y i.2 hy.1, hc j y j.2 hy.2] with z inV hi hj hz
      rw [← hi hz, ← hj hz, ← (all z inV).1 hz, ← (all z inV).2 hz, inv_div, inv_div, div_mul_div_cancel,
        div_mul_div_cancel]
  obtain ⟨g, hg⟩ := h A M
  refine ⟨fun x => g x * a x x, fun _ _ => Path.induction_on_cover (U := fun i : X => W i ∩ Y)
    (P := fun {x y} p => m.hol p = (g x * a x x)⁻¹ * (g y * a y y)) (fun i => ⟨_, hW i i.2, rfl⟩)
    (fun x hx => ⟨⟨x, sub hx⟩, mem x (sub hx), hx⟩) (fun i x y p inside => ?_)
    (fun p q hp hq => by rw [m.hol_trans, hp, hq, mul_assoc, mul_inv_cancel_left]) fun e hp => m.hol_homotopic e ▸ hp⟩
  have self {z} (hz : z ∈ W i ∩ Y) : a i z = c i z * a z z :=
    div_eq_iff_eq_mul.1 ((hc i z i.2 ⟨hz.1, sub hz.2⟩).self_of_nhds hz.2)
  rw [ha i i.2 x y p fun t => (inside t).1, self (p.source_mem inside), self (p.target_mem inside),
    mul_inv, mul_inv, mul_mul_mul_comm, ← hM i (p.mono sub) fun t => ⟨(inside t).1, sub (p t).2⟩, hg,
    mul_mul_mul_comm]

end FourSphere.Homology
