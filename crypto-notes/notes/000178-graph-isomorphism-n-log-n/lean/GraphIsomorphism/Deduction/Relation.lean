import GraphIsomorphism.Deduction.Patterns

/-!
# The relation of a pattern

The tuples at which a pattern occurs in a string `z` form the relation `R_z` of equation (7.3). However the pattern was
chosen, every isomorphism takes `R_x` to `R_y`. From here on `Γ` is regarded as a set in its own right, with its own
symmetric group.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Complexity Equiv Finset MulAction PermGroups Pointwise

variable {V Ω X L : Type} [DecidableEq X] {Γ Δ : Finset X} {parts : Finset (Finset X)}

/-- The set `Δ`, as a set of points of `Γ`. -/
def within (Γ Δ : Finset X) : Finset {z // z ∈ Γ} := Δ.subtype (· ∈ Γ)

/-- The parts, as a partition of `Γ`. -/
def partition (parts : Finset (Finset X)) : Finset (Finset {z // z ∈ ground parts}) :=
  parts.image fun Δ => within (ground parts) Δ

@[simp] theorem mem_within {z : {z // z ∈ Γ}} : z ∈ within Γ Δ ↔ z.1 ∈ Δ := mem_subtype

@[ptime] theorem ptime_within {α : Type} {e : α → Complexity.Tree} {X : α → Type} [∀ a, Coded (X a)]
    [∀ a, DecidableEq (X a)] {Γ Δ : ∀ a, Finset (X a)} (hΓ : PTime e Γ) (hΔ : PTime e Δ) :
    PTime e fun a => within (Γ a) (Δ a) :=
  .congr (f := fun a => univ.filter fun z : {z // z ∈ Γ a} => z.1 ∈ Δ a) (by polytime) fun _ => by ext; simp

theorem map_within (sub : Δ ⊆ Γ) : (within Γ Δ).map (.subtype _) = Δ := subtype_map_of_mem sub

theorem card_within (sub : Δ ⊆ Γ) : #(within Γ Δ) = #Δ := by rw [← card_map (.subtype _), map_within sub]

theorem card_partition : #(partition parts) = #parts :=
  card_image_of_injOn (Set.LeftInvOn.injOn fun _ hΔ => map_within (subset_ground hΔ))

theorem forall_card_partition {P : ℕ → Prop} (h : ∀ Δ ∈ parts, P #Δ) : ∀ Δ ∈ partition parts, P #Δ :=
  forall_mem_image.2 fun Δ hΔ => (card_within (subset_ground hΔ)).symm ▸ h Δ hΔ

theorem mem_ground_partition (z : {z // z ∈ ground parts}) : z ∈ ground (partition parts) :=
  let ⟨_, hΔ, hz⟩ := mem_ground.1 z.2
  mem_ground.2 ⟨_, mem_image_of_mem _ hΔ, mem_within.2 hz⟩

theorem Separate.partition (h : Separate parts) : Separate (partition parts) :=
  forall_mem_image.2 fun Δ hΔ => forall_mem_image.2 fun Δ' hΔ' ne => disjoint_left.2 fun z hz hz' =>
    ne (by rw [h.elim_finset hΔ hΔ' z (mem_within.1 hz) (mem_within.1 hz')])

theorem Separate.existsUnique_part (h : Separate parts) (z : {z // z ∈ ground parts}) :
    ∃! Δ, Δ ∈ Deduction.partition parts ∧ z ∈ Δ :=
  let ⟨Δ, hΔ, hz⟩ := mem_ground.1 (mem_ground_partition z)
  ⟨Δ, ⟨hΔ, hz⟩, fun E hE => h.partition.elim_finset hE.1 hΔ z hE.2 hz⟩

variable [MulAction (Perm V) X] {G : Subgroup (Perm V)}

theorem invariant_partition (inv : Invariant G parts) : Invariant (induced G (ground parts)) (partition parts) := by
  intro σ hσ
  obtain ⟨g, hg, eq⟩ := inv_mem hσ
  refine forall_mem_image.2 fun Δ hΔ => mem_image.2 ⟨_, inv _ (inv_mem hg) Δ hΔ, Finset.ext fun z => ?_⟩
  rw [mem_within, ← inv_smul_mem_iff, ← inv_smul_mem_iff, inv_inv, mem_within, ← eq]
  rfl

theorem cycle_mem_induced (giant : IsGiantOn G parts) :
    ∀ Δ ∈ partition parts, ∀ c, IsCycleIn Δ c → c ∈ induced G (ground parts) :=
  forall_mem_image.2 fun Δ hΔ => forall_isCycleIn.2 fun a ha b hb d hd ab ad bd => by
    obtain ⟨g, hg, eq⟩ := giant.threeCycle Δ hΔ a (mem_within.1 ha) b (mem_within.1 hb) d (mem_within.1 hd)
      (Subtype.val_injective.ne ab) (Subtype.val_injective.ne ad) (Subtype.val_injective.ne bd)
    exact ⟨g, hg, fun z => by rw [val_threeCycle, eq z z.2]⟩

variable [Coded X]

/-- The images of the pins `T`, taken in a fixed order, under the listed occurrences. -/
def relation (Γ T : Finset X) (reps : Finset (Perm V)) : Finset (List {z // z ∈ Γ}) :=
  reps.image fun g => restrictTo Γ g • sorted (within Γ T)

theorem length_of_mem_relation {T : Finset X} {reps : Finset (Perm V)} (sub : T ⊆ Γ) :
    ∀ u ∈ relation Γ T reps, u.length = #T :=
  forall_mem_image.2 fun g _ => by rw [smul_list_def, List.length_map, length_sorted, card_within sub]

theorem Lists.mem_relation {T : Finset X} {k S reps} (list : Lists k T S reps) (inv : Invariant G Γ)
    (subset : ∀ g ∈ S, g ∈ G) {u} : u ∈ relation Γ T reps ↔ ∃ g ∈ S, restrictTo Γ g • sorted (within Γ T) = u := by
  refine mem_image.trans ⟨fun ⟨g, hg, eq⟩ => ⟨g, list.sound g hg, eq⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  obtain ⟨r, hr, same⟩ := list.complete g hg
  refine ⟨r, hr, List.map_congr_left fun z hz => Subtype.ext ?_⟩
  exact (restrictTo_apply (inv r (subset r (list.sound r hr))) z).trans
    ((same z (mem_within.1 (mem_sorted.1 hz))).trans (restrictTo_apply (inv g (subset g hg)) z).symm)

variable [MulAction (Perm V) Ω] [DecidableEq Ω] {I : Instance V Ω L} {P : Pattern V Ω X}

/-- Property (a) of Proposition 7.4. -/
theorem Admissible.smul_relation (h : Admissible I parts P) (inv : Invariant I.group I.window) {g : Perm V}
    (hg : g ∈ I.solution) :
    restrictTo (ground parts) g • relation (ground parts) P.pins P.inX = relation (ground parts) P.pins P.inY := by
  have onΓ := invariant_ground h.giant.invariant
  have shift {k} (hk : k ∈ I.group) (p) (hp : p ∈ P.window) : I.y ((g * k) • p) = I.x (k • p) := by
    rw [mul_smul, hg.2 _ (inv k hk p (h.window_subset hp))]
  ext u
  simp only [mem_smul_finset, h.listX.mem_relation onΓ fun _ h => h.1, h.listY.mem_relation onΓ fun _ h => h.1]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨g * k, ⟨I.group.mul_mem hg.1 hk.1, fun p hp => (shift hk.1 p hp).trans (hk.2 p hp)⟩,
      by rw [onΓ.restrictTo_mul hg.1 hk.1, mul_smul]⟩
  · rintro ⟨k, hk, rfl⟩
    have mem := I.group.mul_mem (I.group.inv_mem hg.1) hk.1
    exact ⟨_, ⟨g⁻¹ * k, ⟨mem, fun p hp => by rw [← shift mem p hp, mul_inv_cancel_left, hk.2 p hp]⟩, rfl⟩,
      by rw [← mul_smul, ← onΓ.restrictTo_mul hg.1 mem, mul_inv_cancel_left]⟩

/-- Property (b) of Proposition 7.4. -/
theorem Admissible.asymmetric (h : Admissible I parts P) (fails : ¬P.Everywhere parts) :
    Asymmetric (partition parts) (relation (ground parts) P.pins P.inX) := by
  have onΓ := invariant_ground h.giant.invariant
  by_contra symmetric
  refine fails fun Δ hΔ => forall_isCycleIn.2 fun a ha b hb d hd ab ad bd => ?_
  have pins : sorted (within (ground parts) P.pins) ∈ relation (ground parts) P.pins P.inX :=
    (h.listX.mem_relation onΓ fun _ h => h.1).2 ⟨1, ⟨I.group.one_mem, by simp⟩, by
      rw [(onΓ.restrictTo_eq_iff (σ := 1) (one_mem _)).2 (by simp), one_smul]⟩
  obtain ⟨g, hg, eq⟩ := mem_image.1 (not_not.1 fun no => symmetric ⟨_, mem_image_of_mem _ hΔ,
    ⟨a, subset_ground hΔ ha⟩, mem_within.2 ha, ⟨b, subset_ground hΔ hb⟩, mem_within.2 hb,
    ⟨d, subset_ground hΔ hd⟩, mem_within.2 hd, by simpa, by simpa, by simpa, _, pins, no⟩)
  refine ⟨g, hg, fun z hz => ?_⟩
  have := congrArg Subtype.val (List.map_inj_left.1 eq ⟨z, h.pins_subset hz⟩ (mem_sorted.2 (mem_within.2 hz)))
  exact (restrictTo_apply (onΓ g (h.listX.sound g hg).1) ⟨z, h.pins_subset hz⟩).symm.trans
    (this.trans (val_threeCycle ..))

end GraphIsomorphism.Deduction
