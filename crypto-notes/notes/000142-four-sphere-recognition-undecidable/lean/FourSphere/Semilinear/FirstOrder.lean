import FourSphere.Semilinear.Arithmetic
import FourSphere.Topology.OpenEmbedding

/-!
# Notions that are first order

The operations on sets, inverse maps, and, with `ε` and `δ`, the basic notions of topology.
-/
noncomputable section

namespace FourSphere

open Complexity Set Metric

variable {α X Y E F : Type} [Coded α] [RealTuple X] [RealTuple Y] [NormedAddCommGroup E] [NormedAddCommGroup F]

attribute [semilinear] Set.mem_union Set.mem_inter_iff Set.mem_compl_iff Set.mem_sdiff Set.mem_image Set.mem_preimage
  Set.mem_range Set.mem_prod Set.mem_singleton_iff Set.mem_insert_iff Set.mem_empty_iff_false Set.mem_iUnion
  Set.mem_iInter Set.subset_def Set.ext_iff Set.disjoint_left funext_iff Prod.le_def Pi.add_apply Pi.sub_apply
  Pi.neg_apply Equiv.Perm.mul_apply Equiv.Perm.one_apply Equiv.trans_apply

/-! ## Topology -/

attribute [semilinear] Metric.continuousOn_iff Metric.continuous_iff Metric.mem_nhds_iff Metric.eventually_nhds_iff
  Metric.mem_closure_iff mem_interior_iff_mem_nhds Metric.isOpen_iff Metric.isCompact_iff_isClosed_bounded
  isBounded_iff_forall_norm_le

section
variable {f : E → F} {A U : Set E}

@[semilinear] theorem isOpenIn_firstOrder : IsOpenIn U A ↔ U ⊆ A ∧ ∀ x ∈ U, ∃ ε > 0, ball x ε ∩ A ⊆ U := by
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact ⟨inter_subset_right, fun x hx =>
      let ⟨ε, pos, sub⟩ := Metric.isOpen_iff.1 hV x hx.1
      ⟨ε, pos, fun y hy => ⟨sub hy.1, hy.2⟩⟩⟩
  · exact fun ⟨sub, h⟩ => .of_local sub fun x hx =>
      let ⟨ε, pos, le⟩ := h x hx
      ⟨_, isOpen_ball, mem_ball_self pos, le⟩

@[semilinear] theorem isOpenEmb_firstOrder {N : Set F} :
    IsOpenEmb f A N ↔ ContinuousOn f A ∧ InjOn f A ∧ ∀ x ε, IsOpenIn (f '' (ball x ε ∩ A)) N := by
  refine ⟨fun h => ⟨h.continuousOn, h.injOn, fun _ _ => h.isOpenIn _ ⟨_, isOpen_ball, rfl⟩⟩,
    fun ⟨cont, inj, h⟩ => ⟨cont, inj, fun U hU => ?_⟩⟩
  choose ε pos le using (isOpenIn_firstOrder.1 hU).2
  have : f '' U = ⋃ x : U, f '' (ball x.1 (ε x.1 x.2) ∩ A) := by
    refine Subset.antisymm ?_ (iUnion_subset fun x => image_mono (le _ _))
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.2 ⟨⟨x, hx⟩, x, ⟨mem_ball_self (pos _ _), hU.subset hx⟩, rfl⟩
  exact this ▸ .iUnion fun _ => h _ _

end

/-! ## Maps that are defined implicitly -/

open Classical in
/-- The point with the property `P`, if there is exactly one, and otherwise zero. -/
def theUnique (P : E → Prop) : E := if h : ∃! x, P x then h.exists.choose else 0

theorem theUnique_eq {P : E → Prop} {x : E} (hx : P x) (unique : ∀ y, P y → y = x) : theUnique P = x := by
  have h : ∃! x, P x := ⟨x, hx, unique⟩
  rw [theUnique, dite_eq_left h]
  exact unique _ h.exists.choose_spec

theorem theUnique_spec {P : E → Prop} (h : ∃! x, P x) : P (theUnique P) :=
  let ⟨_, hx, unique⟩ := h
  theUnique_eq hx unique ▸ hx

/-- The inverse of a map that is injective on `A`. It is semilinear if the map and the set are. -/
def inverseOn (f : E → F) (A : Set E) (y : F) : E := theUnique fun x => x ∈ A ∧ f x = y

omit [NormedAddCommGroup F] in
theorem inverseOn_apply {f : E → F} {A : Set E} (inj : InjOn f A) {x : E} (hx : x ∈ A) : inverseOn f A (f x) = x :=
  theUnique_eq ⟨hx, rfl⟩ fun _ hy => inj hy.1 hx hy.2

variable [NormedSpace ℝ E] [Coords E] [NormedSpace ℝ F] [Coords F]

namespace DefinableMap

@[semilinear] theorem theUnique {P : α → X → E → Prop} (h : Definable fun a (p : X × E) => P a p.1 p.2) :
    DefinableMap fun a x => theUnique fun y => P a x y := by
  have unique : Definable fun a x => ∃! y, P a x y :=
    .ex <| h.and <| .all (P := fun a (p : X × E) z => P a p.1 z → z = p.2) <|
    (h.comp (id.fst.fst.pair id.snd)).imp (id.snd.eq id.fst.snd)
  refine (((unique.comp id.fst).and h).or ((unique.comp id.fst).not.and (zero.eq id.snd))).congr fun a p => ?_
  by_cases e : ∃! y, P a p.1 y
  · exact ⟨fun eq => .inl ⟨e, eq ▸ theUnique_spec e⟩,
      fun hp => e.unique (theUnique_spec e) (hp.resolve_right fun h => h.1 e).2⟩
  · simp only [FourSphere.theUnique, e, dite_false, false_and, not_false_eq_true, true_and, false_or]

@[semilinear] theorem coord {f : α → X → E} (hf : DefinableMap f) : DefinableMap fun a x => Coords.coord (f a x) :=
  pi hf.entry

@[semilinear] theorem coord_symm {f : α → X → R (RealTuple.dim E)} (hf : DefinableMap f) :
    DefinableMap fun a x => (Coords.coord (E := E)).symm (f a x) :=
  (hf.weaken.eq id.snd.coord).congr fun _ _ => Coords.coord.toEquiv.symm_apply_eq

@[semilinear] theorem symm {h : α → E ≃ F} {f : α → X → F} (hh : DefinableMap fun a x => h a x) (hf : DefinableMap f) :
    DefinableMap fun a x => (h a).symm (f a x) := (hf.weaken.eq (hh.comp id.snd)).congr fun _ _ => Equiv.symm_apply_eq _

@[semilinear] theorem perm_inv {h : α → Equiv.Perm E} {f : α → X → E} (hh : DefinableMap fun a x => h a x)
    (hf : DefinableMap f) : DefinableMap fun a x => (h a)⁻¹ (f a x) := hh.symm hf

/-! The members of an effective family are semilinear, so that there is nothing to test. -/

@[semilinear] theorem isSemilinearMap {f : α → E → F} (h : DefinableMap fun a x => f a x) :
    Definable fun a (_ : X) => IsSemilinearMap (f a) :=
  (Definable.const True).congr fun a _ => iff_true_intro (EffectiveMap.isSemilinear h a)

end DefinableMap

@[semilinear] theorem Definable.isSemilinear {S : α → Set E} (h : Definable fun a x => x ∈ S a) :
    Definable fun a (_ : X) => IsSemilinear (S a) :=
  (Definable.const True).congr fun a _ => iff_true_intro (Effective.isSemilinear h a)

end FourSphere
