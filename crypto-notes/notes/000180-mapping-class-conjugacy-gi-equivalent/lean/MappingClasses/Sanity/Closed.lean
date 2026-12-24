import GraphIsomorphism.Classification
import MappingClasses.Sanity.Group
import MappingClasses.Sanity.Surfaces

/-!
# Closed surfaces

`Definitions` reaches the classes of a closed surface through the surface with one puncture, and identifies two of them
if they differ by an inner automorphism. Here we check that none is missing and that none is a mirror image. The
fundamental group has the familiar presentation, and the classes form a subgroup of index two in its outer
automorphism group.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation Branched Orbifold Orbifold.Shape
open scoped commutatorElement

variable {S S' : Surface} {φ ψ : Perm Cusp}

instance : (S.contractible.subgroupOf S.T.deck).Normal where
  conj_mem γ mem δ := by
    have le : S.contractible ≤ S.contractible.comap (MulAut.conj δ.1).toMonoidHom :=
      (Subgroup.closure_le _).2 fun _ ⟨closed, mem, x, fixed⟩ => Subgroup.subset_closure
        ⟨closed, mul_mem (mul_mem δ.2 mem) (inv_mem δ.2), δ.1 x, by simp [fixed]⟩
    exact le mem

/-- The fundamental group. -/
abbrev Surface.π₁ (S : Surface) : Type := S.T.deck ⧸ S.contractible.subgroupOf S.T.deck

namespace Sanity

/-- Conjugation by `φ` takes one deck group to the other, and acts on the fundamental groups as `α`. -/
structure Induces (φ : Perm Cusp) (α : S.π₁ ≃* S'.π₁) : Prop where
  conj_mem_iff : ∀ γ, φ * γ * φ⁻¹ ∈ S'.T.deck ↔ γ ∈ S.T.deck
  apply_eq : ∀ (γ : S.T.deck) (γ' : S'.T.deck), φ * γ * φ⁻¹ = γ' → α γ = γ'

private theorem fillsIn (closed : S.closed) : FillsIn (QuotientGroup.mk' _ : S.T.deck →* S.π₁) := by
  refine ⟨QuotientGroup.mk'_surjective _, fun p => (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_closure ⟨closed, S.T.loop_mem p, p, S.T.loop_apply_self p⟩), fun γ one => ?_⟩
  have le : S.contractible ≤ (Subgroup.closure (Set.range (around S.T))).map S.T.deck.subtype :=
    (Subgroup.closure_le _).2 fun γ ⟨_, mem, x, fixed⟩ =>
      let ⟨k, eq⟩ := exists_eq_zpow_around (γ := ⟨γ, mem⟩) fixed
      ⟨⟨γ, mem⟩, eq ▸ zpow_mem (Subgroup.subset_closure (Set.mem_range_self x)) k, rfl⟩
  obtain ⟨δ, mem, eq⟩ := le ((QuotientGroup.eq_one_iff γ).1 one)
  exact Subtype.ext eq ▸ mem

/-- The fundamental group has the generators `a₁, b₁, …, a_g, b_g` and the one relation `∏ [aᵢ, bᵢ] = 1`. -/
theorem fundamental_group_closed (closed : S.closed) :
    Nonempty (PresentedGroup {((List.finRange S.T.genus).map fun i =>
      ⁅(.of (.inl i) : FreeGroup (Fin S.T.genus ⊕ Fin S.T.genus)),
        (.of (.inr i) : FreeGroup (Fin S.T.genus ⊕ Fin S.T.genus))⁆).prod} ≃* S.π₁) := by
  have := S.isClosed closed
  obtain ⟨T, e, vertices, genus, loop⟩ := fundamental_group (Nat.zero_lt_of_lt (S.of_closed closed).2)
  obtain ⟨φ, lift⟩ := (classification_of_surfaces (T := T) (T' := S.T)).2 <| by
    have := And.intro (euler_formula T) (euler_formula S.T)
    have := (S.of_closed closed).1
    omega
  generalize hr : List.prod (α := FreeGroup _) _ = r
  have image : (e.trans lift.deckEquiv) r = around S.T (φ ⊤) := by
    rw [← deckEquiv_around lift, ← hr]
    refine congrArg lift.deckEquiv (Subtype.ext (.trans (congrArg Subtype.val ?_) loop.loop_eq.symm))
    simp [map_list_prod, Function.comp_def, commutatorElement_def]
  refine ⟨QuotientGroup.congr _ _ (e.trans lift.deckEquiv) ?_⟩
  rw [Subgroup.map_normalClosure _ _ (e.trans lift.deckEquiv).surjective, Set.image_singleton,
    ← QuotientGroup.ker_mk' (Subgroup.subgroupOf ..)]
  refine le_antisymm (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_))
    ((fillsIn closed).ker_le.trans ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun p => ?_)))
  · exact image ▸ (fillsIn closed).map_around _
  · obtain ⟨γ, mem, rfl⟩ := S.T.exists_deck_apply (φ ⊤) p
    exact around_apply ⟨γ, mem⟩ (φ ⊤) ▸ Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton_iff.2 image.symm)) _

/-- Kneser's theorem gives a map that keeps or reverses the orientation. -/
private theorem exists_induces (closed : S.closed) (closed' : S'.closed) (α : S.π₁ ≃* S'.π₁) : ∃ φ, Induces φ α ∧
    ((∀ x y z, Ccw x y z → Ccw (φ x) (φ y) (φ z)) ∨ ∀ x y z, Ccw x y z → Ccw (φ x) (φ z) (φ y)) := by
  have := S.isClosed closed
  have := S'.isClosed closed'
  have fills := fillsIn closed
  obtain ⟨ε, sign, keeps⟩ := FillsIn.exists_keeps (P := α.toMonoidHom.comp (QuotientGroup.mk' _))
    ⟨α.surjective.comp fills.surjective, fun p => (congrArg α (fills.map_around p)).trans α.map_one,
      fun γ one => fills.ker_le (α.map_eq_one_iff.1 one)⟩ (fillsIn closed') ⊤
  suffices ∀ {r U} (h : IsSignedLift r ε U S.T), ∃ ψ, IsLift U S'.T ψ ∧ Induces (ψ * r⁻¹) α by
    obtain rfl | rfl := sign
    · obtain ⟨ψ, lift, induces⟩ := this (r := 1) (U := S.T) ⟨by simp, by simp⟩
      exact ⟨_, induces, .inl fun _ _ _ => lift.ccw⟩
    · obtain ⟨r, inv, reverses, mirror⟩ := exists_mirror
      obtain ⟨U, h⟩ := mirror S.T
      obtain ⟨ψ, lift, induces⟩ := this h
      exact ⟨_, induces, .inr fun x y z ccw => lift.ccw (inv.symm ▸ reverses x y z ccw)⟩
  intro r U h
  obtain ⟨m, keeps, agrees⟩ := keeps h
  have one (x y : Cusp) : U.puncture x = U.puncture y :=
    h.puncture_eq_iff.1 (Triangulation.puncture_eq_iff.2 (S.T.exists_deck_apply _ _))
  have injective : Function.Injective m := m.ker_eq_bot_iff.1 (by simp [keeps.ker, one _ (r⁻¹ ⊤)])
  obtain ⟨ψ, lift, conj⟩ := exists_isLift_of_mulEquiv (.ofBijective m ⟨injective, keeps.surjective⟩) fun γ p eq =>
    (keeps.congr (one _ p)).loop.imp fun _ loop => congrArg Subtype.val ((congrArg m (Subtype.ext eq)).trans loop)
  have split (γ : Perm Cusp) : ψ * r⁻¹ * (r * γ * r⁻¹) * (ψ * r⁻¹)⁻¹ = ψ * γ * ψ⁻¹ := by group
  refine ⟨ψ, lift, fun γ => ?_, fun γ γ' eq => ?_⟩
  · obtain ⟨γ, rfl⟩ := (MulAut.conj r).surjective γ
    rw [MulAut.conj_apply, split, lift.conj_mem_iff, h.mem_iff]
  · obtain ⟨γ, rfl⟩ := h.equiv.surjective γ
    obtain rfl : m γ = γ' := Subtype.ext ((conj γ).symm.trans ((split γ).symm.trans eq))
    exact (agrees γ).symm

/-- A mirror image does not act trivially. For the deck group has a quotient in which the loop around the vertex is
central and differs from its inverse, and there the commutators depend only on the classes in the fundamental group. -/
private theorem not_induces_refl (closed : S.closed) (induces : Induces φ (.refl S.π₁)) :
    ¬ ∀ x y z, Ccw x y z → Ccw (φ x) (φ z) (φ y) := fun reverses => by
  have := S.isClosed closed
  let θ : S.T.deck ≃* S.T.deck :=
    { __ := (MulAut.conj φ).subtypeEquiv fun γ => (induces.conj_mem_iff γ).symm
      map_mul' _ _ := Subtype.ext conj_mul.symm }
  have loops (p : Cusp) : θ (around S.T p) = (around S.T (φ p))⁻¹ := by
    have loop := S.T.isLoop_loop p
    suffices S.T.IsLoop (φ p) (θ (around S.T p))⁻¹.1 from inv_eq_iff_eq_inv.1 (Subtype.ext this.loop_eq.symm)
    change S.T.IsLoop (φ p) (φ * S.T.loop p * φ⁻¹)⁻¹
    refine ⟨inv_mem ((induces.conj_mem_iff _).2 loop.mem), by simp [Equiv.symm_apply_eq, loop.apply_eq], fun x ne => ?_,
      fun δ mem fixed => ?_⟩
    · obtain ⟨y, rfl⟩ := (φ * S.T.loop p).surjective x
      simpa using reverses _ _ _ (loop.ccw y (by rintro rfl; simp [loop.apply_eq] at ne))
    · obtain ⟨δ, rfl⟩ := (MulAut.conj φ).surjective δ
      obtain ⟨k, rfl⟩ := loop.generates δ ((induces.conj_mem_iff δ).1 mem) (by simpa using fixed)
      exact ⟨-k, by rw [inv_zpow', neg_neg, conj_zpow]; rfl⟩
  obtain ⟨⟨g, holes, nodup⟩, B, d, h⟩ := exists_isStandard S.T
  obtain ⟨k, rfl : holes = _⟩ := List.length_eq_one_iff.1 (h.vertices_eq_length.symm.trans IsClosed.vertices_eq)
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt (IsClosed.two_le_genus.trans h.genus_eq_genus.le)).ne'
  -- The quotient is the Heisenberg group of order `27`.
  obtain ⟨a, b, z, relator, ha, hb, ne⟩ : ∃ a b z : Perm (ZMod 3 × ZMod 3),
      z * ⁅a, b⁆ = 1 ∧ z * a = a * z ∧ z * b = b * z ∧ z⁻¹ ≠ z :=
    ⟨⟨fun p => (p.1 + 1, p.2), fun p => (p.1 - 1, p.2), by decide, by decide⟩,
      ⟨fun p => (p.1, p.2 + p.1), fun p => (p.1, p.2 - p.1), by decide, by decide⟩,
      ⟨fun p => (p.1, p.2 + 1), fun p => (p.1, p.2 - 1), by decide, by decide⟩, by decide⟩
  obtain ⟨f, values⟩ := h.exists_hom_of_relator (Y := fun | .a 0 => a | .b 0 => b | .x _ => z | _ => 1)
    (by simpa [Shape.relator, List.range_succ_eq_map, Function.comp_def] using relator)
  have hole : f (B (.x k)) = z := values (.x k) (.head _)
  have central (γ) : Commute z (f γ) := h.mem (K := (Subgroup.centralizer {z}).comap f) (fun l hl _ eq => by
    rw [values l hl, eq]
    obtain (_ | _) | (_ | _) | _ := l <;> simp [ha, hb]) γ z rfl
  have value (p : Cusp) : f (around S.T p) = z := by
    obtain ⟨j, hj, γ, rfl⟩ := h.exists_hole p
    obtain rfl := List.mem_singleton.1 hj
    simp [around_apply, ← h.hole_eq_around hj, hole, ← (central γ).eq]
  have le : (QuotientGroup.mk' _ : S.T.deck →* S.π₁).ker ≤ (Subgroup.zpowers z).comap f :=
    (fillsIn closed).ker_le.trans <| (Subgroup.closure_le _).2 <| Set.range_subset_iff.2 fun p => ⟨1, by simp [value]⟩
  have left (γ δ) : ⁅f (θ γ), f δ⁆ = ⁅f γ, f δ⁆ := by
    obtain ⟨n, eq⟩ := le ((QuotientGroup.mk' _).eq_iff.1 (induces.apply_eq γ (θ γ) rfl).symm)
    rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq] at eq
    rw [← eq, commutatorElement_def, mul_assoc (f γ), ((central δ).zpow_left n).eq]
    group
  have handles : commutators (g + 1) (fun l => f (θ (B l))) = commutators (g + 1) fun l => f (B l) :=
    congrArg List.prod (List.map_congr_left fun i _ => (left ..).trans
      (inv_injective (by simpa using left (B (.b i)) (B (.a i)))))
  have relators : f (θ.toMonoidHom (Shape.relator ⟨g + 1, [k], nodup⟩ B)) =
      f (Shape.relator ⟨g + 1, [k], nodup⟩ B) := by simp [h.relator]
  simp only [map_relator, MulEquiv.coe_toMonoidHom] at relators
  rw [relator_eq_mul, relator_eq_mul, handles] at relators
  exact ne (by simpa [h.hole_eq_around (.head _), loops, value] using relators)

/-- **Dehn and Nielsen.** An isomorphism between the fundamental groups of closed surfaces comes from a lift, or from a
map that reverses the cyclic order, and not from both. -/
theorem dehn_nielsen (closed : S.closed) (closed' : S'.closed) (α : S.π₁ ≃* S'.π₁) :
    Xor (∃ φ, IsLift S.T S'.T φ ∧ Induces φ α) (∃ φ, (∀ x y z, Ccw x y z → Ccw (φ x) (φ z) (φ y)) ∧ Induces φ α) := by
  rw [xor_iff_or_and_not_and]
  constructor
  · obtain ⟨φ, induces, keeps | reverses⟩ := exists_induces closed closed' α
    exacts [.inl ⟨φ, ⟨keeps _ _ _, induces.conj_mem_iff⟩, induces⟩, .inr ⟨φ, reverses, induces⟩]
  rintro ⟨⟨φ, lift, induces⟩, ψ, reverses, induces'⟩
  have split (γ : Perm Cusp) : φ * (φ⁻¹ * ψ * γ * (φ⁻¹ * ψ)⁻¹) * φ⁻¹ = ψ * γ * ψ⁻¹ := by group
  refine not_induces_refl (φ := φ⁻¹ * ψ) closed ⟨fun γ => ?_, fun γ γ' eq => α.injective ?_⟩
    fun x y z ccw => lift.inv.ccw (reverses x y z ccw)
  · rw [← lift.conj_mem_iff, split, induces'.conj_mem_iff]
  · exact (induces'.apply_eq γ ⟨_, (induces'.conj_mem_iff _).2 γ.2⟩ rfl).trans
      (induces.apply_eq γ' _ (eq ▸ split γ)).symm

private theorem isotopic_one_iff {α : S.π₁ ≃* S.π₁} (induces : Induces φ α) :
    S.Isotopic φ 1 ↔ α ∈ (MulAut.conj : S.π₁ →* MulAut S.π₁).range := by
  have key (δ γ : S.T.deck) : φ * 1⁻¹ * γ * (φ * 1⁻¹)⁻¹ * (δ * γ * δ.1⁻¹)⁻¹ ∈ S.contractible ↔
      MulAut.conj (δ : S.π₁) (γ : S.π₁) = α γ := by
    rw [induces.apply_eq γ ⟨_, (induces.conj_mem_iff _).2 γ.2⟩ rfl, eq_comm, MulAut.conj_apply, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, inv_one, mul_one]
    rfl
  refine ⟨fun ⟨δ, mem, inner⟩ => ⟨(⟨δ, mem⟩ : S.T.deck), MulEquiv.ext fun g => ?_⟩, fun ⟨d, eq⟩ => ?_⟩
  · obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    exact (key ⟨δ, mem⟩ γ).1 (inner γ γ.2)
  · obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective d
    exact ⟨δ, δ.2, fun γ mem => (key δ ⟨γ, mem⟩).2 (eq ▸ rfl)⟩

private theorem Induces.mul {α β : MulAut S.π₁} (h : Induces φ α) (h' : Induces ψ β) : Induces (φ * ψ) (α * β) := by
  have split (γ : Perm Cusp) : φ * ψ * γ * (φ * ψ)⁻¹ = φ * (ψ * γ * ψ⁻¹) * φ⁻¹ := by group
  refine ⟨fun γ => by rw [split, h.conj_mem_iff, h'.conj_mem_iff], fun γ γ' eq => ?_⟩
  exact (congrArg α (h'.apply_eq γ ⟨_, (h'.conj_mem_iff _).2 γ.2⟩ rfl)).trans (h.apply_eq _ γ' (split γ ▸ eq))

private theorem Induces.unique {α β : S.π₁ ≃* S'.π₁} (h : Induces φ α) (h' : Induces φ β) : α = β :=
  MulEquiv.ext fun g => QuotientGroup.induction_on g fun γ =>
    (h.apply_eq γ ⟨_, (h.conj_mem_iff _).2 γ.2⟩ rfl).trans (h'.apply_eq γ _ rfl).symm

private theorem exists_induced (normal : ∀ γ, φ * γ * φ⁻¹ ∈ S.T.deck ↔ γ ∈ S.T.deck) :
    ∃ α : MulAut S.π₁, Induces φ α := by
  let θ : S.T.deck ≃* S.T.deck :=
    { __ := (MulAut.conj φ).subtypeEquiv fun γ => (normal γ).symm
      map_mul' _ _ := Subtype.ext conj_mul.symm }
  have le {φ : Perm Cusp} (normal : ∀ γ ∈ S.T.deck, φ * γ * φ⁻¹ ∈ S.T.deck) :
      S.contractible ≤ S.contractible.comap (MulAut.conj φ).toMonoidHom :=
    (Subgroup.closure_le _).2 fun _ ⟨closed, mem, x, fixed⟩ =>
      Subgroup.subset_closure ⟨closed, normal _ mem, φ x, by simp [fixed]⟩
  refine ⟨QuotientGroup.congr _ _ θ (le_antisymm ?_ fun γ mem => ⟨θ.symm γ, ?_, θ.apply_symm_apply γ⟩), normal,
    fun γ γ' eq => congrArg QuotientGroup.mk (Subtype.ext eq)⟩
  · rintro _ ⟨γ, mem, rfl⟩
    exact le (fun γ => (normal γ).2) mem
  · exact le (φ := φ⁻¹) (fun γ mem => (normal _).1 (by simpa [mul_assoc] using mem)) mem

/-- A surface with one vertex is homeomorphic to its mirror image. -/
private theorem exists_reversing (closed : S.closed) : ∃ φ : Perm Cusp,
    (∀ x y z, Ccw x y z → Ccw (φ x) (φ z) (φ y)) ∧ ∀ γ, φ * γ * φ⁻¹ ∈ S.T.deck ↔ γ ∈ S.T.deck := by
  have := S.isClosed closed
  obtain ⟨r, inv, reverses, mirror⟩ := exists_mirror
  obtain ⟨U, h⟩ := mirror S.T
  have vertices : U.vertices = S.T.vertices := by
    rw [(S.of_closed closed).1, ← ncard_range_puncture]
    exact Set.ncard_eq_one.2 ⟨U.puncture ⊤, Set.eq_singleton_iff_unique_mem.2 ⟨⟨⊤, rfl⟩, Set.forall_mem_range.2 fun x =>
      h.puncture_eq_iff.1 (Triangulation.puncture_eq_iff.2 (S.T.exists_deck_apply _ _))⟩⟩
  have size : U.size = S.T.size := by
    have := Nat.pow_right_injective le_rfl
      (U.card_hom_deck.symm.trans ((Nat.card_congr h.equiv.monoidHomCongrLeftEquiv).trans S.T.card_hom_deck))
    have := six_dvd_size U
    have := six_dvd_size S.T
    omega
  obtain ⟨ψ, lift⟩ := classification_of_surfaces.2 ⟨size, vertices⟩
  refine ⟨ψ * r⁻¹, fun x y z ccw => lift.ccw (inv.symm ▸ reverses x y z ccw), fun γ => ?_⟩
  obtain ⟨γ, rfl⟩ := (MulAut.conj r).surjective γ
  rw [MulAut.conj_apply, h.mem_iff, ← lift.conj_mem_iff]
  simp [mul_assoc]

/-- **The mapping class group of a closed surface is a subgroup of index two in `Out(π₁)`.** -/
theorem mod_closed (closed : S.closed) :
    ∃ ρ : S.Mod →* MulAut S.π₁ ⧸ (MulAut.conj : S.π₁ →* MulAut S.π₁).range, Function.Injective ρ ∧ ρ.range.index = 2 ∧
      ∀ φ (lift : IsLift S.T S.T φ) (α : MulAut S.π₁), Induces φ α → ρ (S.classOf lift) = α := by
  choose act acts using fun φ : S.maps => exists_induced (S := S) (IsLift.conj_mem_iff φ.2)
  let σ : S.maps →* _ ⧸ (MulAut.conj : S.π₁ →* MulAut S.π₁).range := (QuotientGroup.mk' _).comp
    (.mk' act fun φ ψ => (acts (φ * ψ)).unique ((acts φ).mul (acts ψ)))
  have ker : S.trivialMaps = σ.ker :=
    Subgroup.ext fun φ => (isotopic_one_iff (acts φ)).trans (QuotientGroup.eq_one_iff _).symm
  refine ⟨QuotientGroup.lift _ σ ker.le, (QuotientGroup.injective_lift_iff ..).2 ker, ?_,
    fun φ lift α induces => congrArg QuotientGroup.mk ((acts ⟨φ, lift⟩).unique induces)⟩
  have mem (α : MulAut S.π₁) : (α : _ ⧸ _) ∈ (QuotientGroup.lift _ σ ker.le).range ↔
      ∃ φ, IsLift S.T S.T φ ∧ Induces φ α := by
    refine ⟨fun ⟨g, eq⟩ => ?_, fun ⟨φ, lift, induces⟩ =>
      ⟨S.classOf lift, congrArg QuotientGroup.mk ((acts ⟨φ, lift⟩).unique induces)⟩⟩
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨d, eq⟩ := (QuotientGroup.eq (a := act φ) (b := α)).1 eq
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective d
    have inner := IsLift.of_mem δ.2
    refine ⟨φ * δ, IsLift.mul φ.2 inner,
      eq_inv_mul_iff_mul_eq.1 eq ▸ (acts φ).mul ⟨inner.conj_mem_iff, fun γ γ' eq => ?_⟩⟩
    exact congrArg QuotientGroup.mk (Subtype.ext eq : δ * γ * δ⁻¹ = γ')
  obtain ⟨ψ, reverses, normal⟩ := exists_reversing closed
  obtain ⟨β, induces⟩ := exists_induced normal
  refine Subgroup.index_eq_two_iff.2 ⟨β, fun a => ?_⟩
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective a
  rw [← QuotientGroup.mk_mul, mem, mem]
  obtain ⟨⟨φ, lift, h⟩, -⟩ | ⟨⟨φ, back, h⟩, no⟩ := dehn_nielsen closed closed α
  · exact .inr ⟨⟨φ, lift, h⟩, fun keeps => (dehn_nielsen closed closed (α * β)).elim
      (·.2 ⟨φ * ψ, fun x y z ccw => lift.ccw (reverses x y z ccw), h.mul induces⟩) (·.2 keeps)⟩
  · exact .inl ⟨⟨φ * ψ, ⟨fun ccw => back _ _ _ (reverses _ _ _ ccw), (h.mul induces).conj_mem_iff⟩, h.mul induces⟩, no⟩

end Sanity

end MappingClasses
