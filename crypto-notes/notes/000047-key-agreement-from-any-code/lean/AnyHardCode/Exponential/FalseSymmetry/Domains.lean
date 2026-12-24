import AnyHardCode.Exponential.Columns
import AnyHardCode.Exponential.FalseSymmetry.Blocks
import AnyHardCode.Exponential.FalseSymmetry.Colors
import AnyHardCode.Exponential.FalseSymmetry.Definition

/-! # Many domains make a false symmetry, or else a true one

In a class with many domains, each domain consists of a few whole columns. If one true symmetry on three domains takes a
point to another domain, then the local symmetries carry it to any three domains, and the class is free (Proposition 16.5).
Otherwise the domains are a false symmetry. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv Finset MulAction

variable {F : Type} [Field F] {n : ℕ}

/-- A mask that preserves some columns has a part that acts only on them. -/
theorem Mask.exists_part_on (g : Mask F n) {Z : Finset (Fin n)} (maps : ∀ i ∈ Z, g.perm i ∈ Z) :
    ∃ g' ∈ Mask.on (F := F) Z, ∀ p : Point F n, p.1 ∈ Z → g' • p = g • p :=
  ⟨⟨Perm.ofSubtype (g.perm.subtypePermOfFintype maps), Z.piecewise g.scale 1⟩,
    mem_on.2 fun p hp => Prod.ext (Perm.ofSubtype_apply_of_not_mem _ hp) (by simp [hp]),
    fun p hp => Prod.ext (Perm.ofSubtype_apply_of_mem _ hp) (by simp [hp])⟩

/-- The symmetries of a code, as permutations of the points. -/
def pointSymmetries (x : Code F n) : Subgroup (Perm (Point F n)) :=
  (stabilizer (Mask F n) x).map (toPermHom (Mask F n) (Point F n))

variable [Fintype F] [Coded F]

variable (F n) in
/-- Circuits of size `S` can test whether a given mask is a symmetry of a code. -/
def TestsSymmetries (S : ℕ) (γ : ℝ) : Prop :=
  ∀ (a : Mask F n) (μ ν : Law (Code F n)), Alike S γ μ ν → (∀ y ∈ μ.support, a • y = y) → ∃ y ∈ ν.support, a • y = y

/-- What looks like a symmetry on some columns preserves the true symmetries on these columns. -/
theorem LooksSymmetric.keeps_symmetry {x : Code F n} {S : ℕ} {γ : ℝ} {Z : Finset (Fin n)} {g a : Mask F n}
    (looks : LooksSymmetric x S γ Z g) (tests : TestsSymmetries F n S γ) (ha : a ∈ Mask.on Z) (fixes : a • x = x) :
    a • g • x = g • x := by
  have same {h : Mask F n} (hh : h ∈ Mask.on Zᶜ) (y : Code F n) : a • h • y = h • y ↔ a • y = y := by
    rw [← mul_smul, Mask.commute_of_on ha hh (by simp), mul_smul, smul_left_cancel_iff]
  obtain ⟨y, hy, fixed⟩ := tests a _ _ looks fun y hy => by
    obtain ⟨h, hh, rfl⟩ := mem_support_masked.1 hy
    exact (same hh x).2 fixes
  obtain ⟨h, hh, rfl⟩ := mem_support_masked.1 hy
  exact (same hh _).1 fixed

variable [DecidableEq F] {x : Code F n} {L : LocalMaps (Point F n)} {C M : Finset (Point F n)}
  {D : Point F n → Finset (Point F n)} {k ℓ d S : ℕ} {γ : ℝ} {u v w : Point F n}

/-- The class `C` has more than `n / ℓ` disjoint domains, those of the points of `M`. -/
structure ManyDomains (x : Code F n) (L : LocalMaps (Point F n)) (C M : Finset (Point F n))
    (D : Point F n → Finset (Point F n)) (k ℓ d S : ℕ) (γ : ℝ) : Prop where
  unrefuted : L.Unrefuted (Mask F n) x k S γ
  stable : L.Stable k
  room : (d + 3 * ℓ) * Fintype.card Fˣ + 2 ≤ k
  domains : L.HasDomains C (d * Fintype.card Fˣ + 2) D
  sub : M ⊆ C
  apart : ∀ v ∈ M, ∀ w ∈ M, v ≠ w → v ∉ D w
  many : n < ℓ * #M

namespace ManyDomains

/-- The columns of a domain. -/
def columns (D : Point F n → Finset (Point F n)) (u : Point F n) : Finset (Fin n) := {i | (i, 1) ∈ D u}

/-- The columns of three domains. -/
abbrev three (D : Point F n → Finset (Point F n)) (u v w : Point F n) : Finset (Fin n) :=
  columns D u ∪ columns D v ∪ columns D w

variable (h : ManyDomains x L C M D k ℓ d S γ)
include h

/-- A domain consists of whole columns. -/
theorem mem_domain {p : Point F n} : p ∈ D u ↔ p.1 ∈ columns D u := by
  have tied (c c' : Fˣ) : (p.1, c') ∈ D u → (p.1, c) ∈ D u := h.domains.closed u _ _ fun σ holds fixes => by
    obtain ⟨g, agree, -⟩ := h.unrefuted _ σ holds
    rw [agree _ (by simp)] at fixes ⊢
    simpa [Prod.ext_iff] using fixes
  simp only [columns, mem_filter, mem_univ, true_and]
  exact ⟨tied 1 p.2, tied p.2 1⟩

theorem self_mem (hu : u ∈ C) : u.1 ∈ columns D u := h.mem_domain.1 (h.domains.self_mem u hu)

theorem card_columns_lt (hu : u ∈ C) : #(columns D u) < ℓ := by
  have total : #M * #(D u) ≤ #(univ : Finset (Point F n)) :=
    SymmetricActions.LocalSymmetries.card_mul_le_of_disjoint (D := D)
      (fun v hv w hw ne => h.domains.disjoint v (h.sub hv) w (h.sub hw) (h.apart v hv w hw ne))
      (fun v hv => h.domains.card_le u hu v (h.sub hv)) fun _ _ => subset_univ _
  have whole : D u = columns D u ×ˢ univ := Finset.ext fun p => by simp [h.mem_domain]
  rw [whole, card_product, card_univ, card_univ, Fintype.card_prod, Fintype.card_fin, ← mul_assoc] at total
  have := Nat.le_of_mul_le_mul_right total Fintype.card_pos
  have := h.many
  by_contra large
  nlinarith

theorem card_three_le (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C) : #(three D u v w) ≤ 3 * ℓ := by
  grw [card_union_le, card_union_le, h.card_columns_lt hu, h.card_columns_lt hv, h.card_columns_lt hw]
  omega

/-- A partial map has room for the points of three domains and of `d` more columns. -/
theorem card_points_le {Z : Finset (Fin n)} (small : #Z ≤ d + 3 * ℓ) : #(Z ×ˢ (univ : Finset Fˣ)) ≤ k := by
  grw [card_product, card_univ, small, ← h.room, ← Nat.le_add_right _ 2]

theorem looksSymmetric {Z : Finset (Fin n)} {g : Mask F n} (holds : L.Holds (Z ×ˢ univ) (toPerm g))
    (small : #Z ≤ d + 3 * ℓ) : LooksSymmetric x S γ Z g⁻¹ := by
  obtain ⟨g', agree, alike⟩ := h.unrefuted _ _ holds
  have group : fixingSubgroup (Mask F n) ((Z ×ˢ univ : Finset (Point F n)) : Set (Point F n)) = Mask.on Zᶜ :=
    Subgroup.ext fun g => by simp [mem_fixingSubgroup_iff, Mask.mem_on]
  have := alike (h.card_points_le small)
  rwa [← pinned_congr (g := g) agree, pinned, pinned, group, inv_one, one_smul] at this

/-- Some mask moves any three domains onto any three, fixes `d` other columns, and is a local symmetry there. -/
theorem exchange {u' v' w' : Point F n} {Z : Finset (Fin n)} (mem : ∀ p ∈ [u, v, w, u', v', w'], p ∈ C)
    (apart : u ∉ D v ∧ u ∉ D w ∧ v ∉ D w) (apart' : u' ∉ D v' ∧ u' ∉ D w' ∧ v' ∉ D w')
    (outside : ∀ i ∈ Z, ∀ z ∈ [u, v, w, u', v', w'], i ∉ columns D z) (small : #Z ≤ d) :
    ∃ g : Mask F n, L.Holds ((Z ∪ three D u v w) ×ˢ univ) (toPerm g) ∧ (∀ p : Point F n, p.1 ∈ Z → g • p = p) ∧
      g • u = u' ∧ g • v = v' ∧ g • w = w' := by
  have points : Z ×ˢ univ ∪ (D u ∪ D v ∪ D w) = (Z ∪ three D u v w) ×ˢ univ :=
    Finset.ext fun p => by simp only [mem_union, mem_product, mem_univ, and_true, h.mem_domain]
  have hu := mem u (by simp)
  have hv := mem v (by simp)
  have hw := mem w (by simp)
  obtain ⟨σ, holds, fixes, σu, σv, σw⟩ := h.domains.exchange (F := Z ×ˢ univ) h.stable mem apart apart'
    (fun p hp z hz => mt h.mem_domain.1 (outside _ (mem_product.1 hp).1 z hz)) (by grw [card_product, card_univ, small])
    (points ▸ h.card_points_le (by grw [card_union_le, small, h.card_three_le hu hv hw]))
  obtain ⟨g, agree, -⟩ := h.unrefuted _ σ holds
  exact ⟨g, points ▸ holds.restrict fun p hp => ⟨hp, (agree p hp).symm⟩,
    fun p hp => (agree p (by simp [hp])).symm.trans (fixes p (by simp [hp])),
    (agree u (by simp [h.domains.self_mem u hu])).symm.trans σu, (agree v (by simp [h.domains.self_mem v hv])).symm.trans σv,
    (agree w (by simp [h.domains.self_mem w hw])).symm.trans σw⟩

/-- Any three of the domains seem to be cycled by a symmetry. -/
theorem cycle (hu : u ∈ M) (hv : v ∈ M) (hw : w ∈ M) (uv : u ≠ v) (vw : v ≠ w) (wu : w ≠ u) (Z : Finset (Fin n))
    (small : #Z ≤ d) : ∃ g ∈ Mask.on (three D u v w),
      Moves (columns D) g u v ∧ Moves (columns D) g v w ∧ Moves (columns D) g w u ∧ LooksSymmetric x S γ Z g := by
  -- Some mask `g₀` cycles the three domains and fixes the rest of `Z`.
  obtain ⟨g₀, holds, fixes, gu, gv, gw⟩ := h.exchange (u := u) (v := v) (w := w) (u' := v) (v' := w) (w' := u)
    (Z := Z \ three D u v w) (by simp only [List.forall_mem_cons]; simp [h.sub hu, h.sub hv, h.sub hw])
    ⟨h.apart u hu v hv uv, h.apart u hu w hw wu.symm, h.apart v hv w hw vw⟩
    ⟨h.apart v hv w hw vw, h.apart v hv u hu uv.symm, h.apart w hw u hu wu⟩
    (by simp only [List.forall_mem_cons]; simp +contextual) ((card_le_card sdiff_subset).trans small)
  rw [sdiff_union_self_eq_union] at holds
  have along {z} (hz : z ∈ M) (sub : columns D z ⊆ three D u v w) (i) (hi : i ∈ three D u v w) :
      g₀.perm i ∈ columns D (g₀ • z) ↔ i ∈ columns D z := by
    have own := sub (h.self_mem (h.sub hz))
    simpa [h.mem_domain] using h.domains.invariant holds z (by grind) (i, 1) (by grind)
  -- We take its part `g` on the three domains.
  obtain ⟨g, support, agree⟩ := g₀.exists_part_on (Z := three D u v w) fun i hi => by
    have first := along hu (by grind) i hi
    have second := along hv (by grind) i hi
    have third := along hw (by grind) i hi
    grind
  have moves {z z'} (hz : z ∈ M) (sub : columns D z ∪ columns D z' ⊆ three D u v w) (eq : g₀ • z = z') :
      Moves (columns D) g z z' := by
    obtain ⟨sub, sub'⟩ := union_subset_iff.1 sub
    refine ⟨(agree z (sub (h.self_mem (h.sub hz)))).trans eq, fun i => ?_⟩
    by_cases hi : i ∈ three D u v w
    · rw [show g.perm i = g₀.perm i from congrArg Prod.fst (agree (i, 1) hi), ← eq, along hz sub i hi]
    · rw [Mask.perm_outside support hi]
      exact iff_of_false (fun mem => hi (sub' mem)) fun mem => hi (sub mem)
  refine ⟨g, support, moves hu (by grind) gu, moves hv (by grind) gv, moves hw (by grind) gw, ?_⟩
  -- On `Z` it agrees with `g₀`, so it looks like a symmetry there.
  rw [Mask.mem_on] at support
  have forth : L.Holds ((Z ∪ three D u v w) ×ˢ univ) (toPerm g) := holds.restrict fun p hp => ⟨hp, by
    by_cases inside : p.1 ∈ three D u v w
    exacts [agree p inside, (support p inside).trans (fixes p (by grind)).symm]⟩
  have back := forth.inv (F' := Z ×ˢ univ) fun p (hp : g • p ∈ _) => by have := support p; grind
  exact inv_inv g ▸ h.looksSymmetric (g := g⁻¹) (back.restrict fun p hp => ⟨hp, rfl⟩) (by omega)

/-- One true symmetry on three domains makes the class free. -/
theorem isFree {b : ℕ} {u₀ : Point F n} (isClass : C = L.classOf u₀) (tests : TestsSymmetries F n S γ) (two : 2 ≤ b)
    (more : b < #M) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C) (apart : u ∉ D v ∧ u ∉ D w ∧ v ∉ D w) {a : Mask F n}
    (support : a ∈ Mask.on (three D u v w)) (fixes : a • x = x) (moves : a • u = v) :
    L.IsFree (pointSymmetries x) b u₀ := by
  -- Its conjugates by local symmetries are true as well, and they join any two points in different domains.
  have across {u' v'} (hu' : u' ∈ C) (hv' : v' ∈ C) (uv : u' ∉ D v') :
      ∃ σ ∈ pointSymmetries x, σ u' = v' ∧ L.FixesSmall b σ := by
    obtain ⟨w', hw', uw, vw⟩ := h.domains.exists_third h.sub h.apart (by omega) u' v'
    obtain ⟨g, holds, -, rfl, rfl, -⟩ := h.exchange (Z := ∅) (u' := u') (v' := v') (w' := w')
      (by simp only [List.forall_mem_cons]; simp [hu, hv, hw, hu', hv', hw']) apart ⟨uv, uw, vw⟩ (by simp) (Nat.zero_le d)
    rw [empty_union] at holds
    have := (h.looksSymmetric holds ((h.card_three_le hu hv hw).trans (by omega))).keeps_symmetry tests support fixes
    have conj (p : Point F n) : toPerm (g * a * g⁻¹) (g • p) = g • a • p := by simp [mul_smul]
    refine ⟨toPerm (g * a * g⁻¹), ⟨g * a * g⁻¹, by simp [mul_smul, this], rfl⟩, by rw [conj, moves], fun p small => ?_⟩
    obtain ⟨p, rfl⟩ := MulAction.surjective g p
    rw [conj, Mask.mem_on.1 support p fun inside => ?_]
    -- A point of a domain has a large class.
    rw [show L.classOf (g • p) = _ from LocalMaps.classOf_eq (holds.mem_classOf (mem_product.2 ⟨inside, mem_univ _⟩))] at small
    obtain ⟨z, hz, hp⟩ : ∃ z ∈ C, p.1 ∈ columns D z := by grind
    have := h.domains.card_le_classOf h.stable ((Nat.le_add_left 2 _).trans h.room) h.sub h.apart hz (h.mem_domain.2 hp)
    omega
  -- Two points of one domain are joined by way of another domain.
  intro v₀ hv₀
  have hu₀ : u₀ ∈ C := isClass ▸ L.self_mem_classOf u₀
  rw [← isClass] at hv₀
  obtain ⟨z, hz, uz, vz⟩ := h.domains.exists_third h.sub h.apart (by omega) u₀ v₀
  obtain ⟨σ, hσ, rfl, σ_fixes⟩ := across hu₀ hz uz
  obtain ⟨τ, hτ, eq, τ_fixes⟩ := across hz hv₀ (mt (h.domains.symm hz hv₀) vz)
  exact ⟨τ * σ, Subgroup.mul_mem _ hτ hσ, eq, fun p small => (congrArg τ (σ_fixes p small)).trans (τ_fixes p small)⟩

end ManyDomains

/-- **In a code without a false symmetry, every class is free or splits.** -/
theorem free_or_splits {b r N : ℕ} (none : IsEmpty (FalseSymmetry x ℓ d S γ)) (tests : TestsSymmetries F n S γ)
    (unrefuted : L.Unrefuted (Mask F n) x k S γ) (stable : L.Stable k) (large : 1 < #(L.classOf u))
    (root : 2 * Fintype.card (Point F n) ≤ r * r) (room : r + (d + 3 * ℓ) * Fintype.card Fˣ + 6 ≤ k) (hb : k ≤ b)
    (hℓ : n < ℓ * (b + 1)) (maps : Fintype.card (FewPairs (Point F n) k) ≤ N)
    (sets : Fintype.card {M : Finset (Point F n) // #M ≤ b} ≤ N) : L.IsFree (pointSymmetries x) b u ∨ L.Splits k b N u := by
  obtain splits | ⟨D, domains⟩ :=
    stable.splits_or_hasDomains (e := d * Fintype.card Fˣ + 2) large root (by rw [add_mul] at room; omega) hb maps
  · exact .inr splits
  obtain splits | ⟨M, sub, more, apart⟩ := domains.splits_or_many (k := k) (by omega) sets
  · exact .inr splits
  have h : ManyDomains x L (L.classOf u) M D k ℓ d S γ :=
    ⟨unrefuted, stable, by omega, domains, sub, apart, hℓ.trans_le (Nat.mul_le_mul_left ℓ more)⟩
  refine .inl <| by_contra fun notFree => none.false
    { points := M
      domain := ManyDomains.columns D
      many := h.many
      mem_domain := fun v hv => h.self_mem (sub hv)
      small := fun v hv => h.card_columns_lt (sub hv)
      disjoint := fun v hv w hw ne => disjoint_left.2 fun i iv iw =>
        disjoint_left.1 (domains.disjoint v (sub hv) w (sub hw) (apart v hv w hw ne)) (mem_filter.1 iv).2 (mem_filter.1 iw).2
      cycle := fun _ hu _ hv _ hw => h.cycle hu hv hw
      rigid := fun u hu v hv w hw uv vw wu a support fixes moves => notFree <|
        h.isFree rfl tests (by omega) more (sub hu) (sub hv) (sub hw)
          ⟨apart u hu v hv uv, apart u hu w hw wu.symm, apart v hv w hw vw⟩ support fixes moves }

end AnyHardCode
