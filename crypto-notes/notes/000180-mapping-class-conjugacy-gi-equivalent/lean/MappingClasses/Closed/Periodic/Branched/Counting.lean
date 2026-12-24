import MappingClasses.Closed.Periodic.Branched.Vertices
import MappingClasses.Periodic.Classification

/-!
# The invariants determine the cover

The *monodromy* `ρ` takes a loop of the quotient to the power of the class that it represents, as in the proof of Lemma
7.3. Each centre of rotation is a vertex (`Branched/Vertices`). So the numbers of centres are sums over the branch
points, as on a punctured surface, and they determine the monodromies of the branch points. This matches the vertices of
two covers with the same invariants, and Lemma 7.3 turns the matching into a conjugator.
-/

noncomputable section

namespace MappingClasses.Branched

open Equiv Subgroup Triangulation

/-- Two functions with the same fibres differ by a bijection between their ranges. -/
private theorem exists_bijOn_range {Z α β : Type} [Nonempty β] (u : Z → α) (v : Z → β)
    (same : ∀ z z', u z = u z' ↔ v z = v z') : ∃ ω, Set.BijOn ω (Set.range u) (Set.range v) ∧ ∀ z, ω (u z) = v z := by
  have eq := Function.FactorsThrough.extend_apply (fun z z' => (same z z').1) fun _ => Classical.arbitrary β
  refine ⟨_, ⟨?_, ?_, fun _ ⟨z, h⟩ => ⟨_, ⟨z, rfl⟩, (eq z).trans h⟩⟩, eq⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨z, (eq z).symm⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
    simp only [eq, same, imp_self]

namespace Cover

variable {T T' : Triangulation} [T.IsClosed] [T'.IsClosed] {F : Perm T.Circle} {F' : Perm T'.Circle} {B : Cover T F}
  {B' : Cover T' F'} {q : ℕ} {ρ : B.G →* Multiplicative (ZMod q)} {ρ' : B'.G →* Multiplicative (ZMod q)}
  {s s' : Finset Cusp} {x x' : Cusp}

private theorem exists_apply_eq_cusp (hs : B.Q.IsTransversal s) (x : Cusp) : ∃ (p : s) (γ : B.G), γ.1 p = x :=
  have ⟨p, hp, same⟩ := (hs x).exists
  have ⟨γ, hγ, eq⟩ := puncture_eq_iff.1 same
  ⟨⟨p, hp⟩, ⟨γ, B.covers.le hγ⟩, eq⟩

/-- The vertices over a point of the quotient correspond to the cosets of its monodromy. -/
private theorem puncture_apply_eq_iff (hρ : IsMonodromy ρ) (hs : B.Q.IsTransversal s) {p p' : s} {γ δ : B.G} :
    B.S.puncture (γ.1 p) = B.S.puncture (δ.1 p') ↔ p = p' ∧ (ρ δ)⁻¹ * ρ γ ∈ zpowers (ρ (B.root p)) := by
  rw [puncture_eq_iff]
  constructor
  · rintro ⟨β, deck, eq⟩
    obtain ⟨β, rfl⟩ : ∃ β' : B.G, β'.1 = β := ⟨⟨β, deck_le_overgroup deck⟩, rfl⟩
    have moves : (δ⁻¹ * β * γ).1 p = p' := Perm.inv_eq_iff_eq.2 eq
    obtain rfl : p = p' :=
      Subtype.ext ((hs p').unique ⟨p.2, puncture_eq_iff.2 ⟨_, B.covers.ge (Subtype.prop _), moves⟩⟩ ⟨p'.2, rfl⟩)
    obtain ⟨i, power⟩ := (B.isRootOfLoop p).generates _ moves
    exact ⟨rfl, i, by simpa [(hρ.eq_one_iff β).2 deck] using congrArg ρ power.symm⟩
  · rintro ⟨rfl, i, eq⟩
    refine ⟨(δ * B.root p ^ i * γ⁻¹).1, (hρ.eq_one_iff _).1 (by simp [eq]), congrArg δ.1 ?_⟩
    simpa using (B.isRootOfLoop p).zpow_apply_eq i

open Classical in
/-- The number of vertices whose monodromy has the property `P`, as a sum over the vertices of the quotient. -/
theorem ncard_vertices [NeZero q] (hρ : IsMonodromy ρ) (hs : B.Q.IsTransversal s)
    (P : Multiplicative (ZMod q) → Prop) :
    (B.S.puncture '' {x | P (ρ (B.root x))}).ncard =
      ∑ p : s, if P (ρ (B.root p)) then (zpowers (ρ (B.root p))).index else 0 := by
  choose lift spec using hρ.surjective
  let vertex (c : Σ p : {p : s // P (ρ (B.root p))}, _ ⧸ zpowers (ρ (B.root p))) : ℕ :=
    B.S.puncture ((lift c.2.out).1 c.1.1)
  have injective : vertex.Injective := by
    rintro ⟨p, c⟩ ⟨⟨p', _⟩, c'⟩ eq
    obtain ⟨rfl, mem⟩ := (puncture_apply_eq_iff hρ hs).1 eq
    rw [spec, spec, ← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at mem
    exact congrArg (Sigma.mk p) mem.symm
  have range : B.S.puncture '' {x | P (ρ (B.root x))} = Set.range vertex := by
    refine Set.ext fun _ => ⟨?_, fun ⟨⟨p, c⟩, eq⟩ => ⟨_, by simpa [root_apply] using p.2, eq⟩⟩
    rintro ⟨x, hx, rfl⟩
    obtain ⟨p, γ, rfl⟩ := exists_apply_eq_cusp hs x
    refine ⟨⟨⟨p, by simpa [root_apply] using hx⟩, QuotientGroup.mk (ρ γ)⟩, (puncture_apply_eq_iff hρ hs).2 ⟨rfl, ?_⟩⟩
    rw [spec, ← QuotientGroup.eq, QuotientGroup.out_eq']
  rw [range, Set.ncard_range_of_injective injective, Nat.card_sigma, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) fun p : s => (zpowers (ρ (B.root p))).index).symm

/-- The powers of the class that turn about a vertex by their least angle. -/
private theorem isLeastTurnOf_iff [NeZero q] (hρ : IsMonodromy ρ) {b : Multiplicative (ZMod q)} (ne : b ≠ 1) :
    IsLeastTurnOf (ρ (B.root x)) b ↔ ∃ κ : B.G, κ.1 x = x ∧ ρ κ = b ∧ ∃ n, IsRotation (B.Φ κ) n := by
  have root := B.isRootOfLoop x
  have order := preservesOrder_of_mem_mod (B.mem_mod (B.root x))
  have rotation {i : ℤ} (eq : ρ (B.root x) ^ i = b) := B.isRotation_root (n := orderOf (ρ (B.root x)))
    (lt_of_le_of_ne (orderOf_pos _) fun one : 1 = orderOf (ρ (B.root x)) =>
      ne (by rw [← eq, orderOf_eq_one_iff.1 one.symm, one_zpow])) (root.pow_orderOf hρ)
  constructor
  · rintro ⟨k, n, product, power⟩
    refine ⟨B.root x ^ k, root.zpow_apply_eq k, by simpa using power, n, ?_⟩
    rwa [map_pow, (rotation ((zpow_natCast _ k).trans power)).pow_iff order, Nat.mod_eq_of_lt
      ((Nat.le_of_dvd (orderOf_pos _) ⟨n, product.symm⟩).lt_of_ne fun eq =>
        ne (by rw [← power, eq, pow_orderOf_eq_one]))]
  · rintro ⟨κ, fixed, power, n, r⟩
    obtain ⟨i, rfl⟩ := root.generates κ fixed
    rw [map_zpow] at power r
    obtain ⟨k, eq⟩ := Int.eq_ofNat_of_zero_le
      (Int.emod_nonneg i (Int.natCast_ne_zero.2 (orderOf_pos (ρ (B.root x))).ne'))
    rw [zpow_eq_zpow_emod' i (rotation power).pow_eq_one, eq, zpow_natCast, (rotation power).pow_iff order] at r
    exact ⟨_, n, r, by rw [pow_mod_orderOf, ← zpow_natCast, ← eq, zpow_mod_orderOf, power]⟩

/-- The centres of a power of the class, counted by the points of the quotient. -/
theorem closedCentres_eq_sum [NeZero q] (hρ : IsMonodromy ρ) (hs : B.Q.IsTransversal s) {f : Perm Cusp}
    (acts : T.act f = F) {j : ℕ} (ne : Multiplicative.ofAdd (j : ZMod q) ≠ 1) :
    T.closedCentres f j = ∑ p : s, centresOver (ρ (B.root p)) (.ofAdd (j : ZMod q)) := by
  have coset {κ : B.G} : B.Φ κ * (T.act f ^ j)⁻¹ ∈ T.pi ↔ ρ κ = .ofAdd (j : ZMod q) := by
    rw [acts, map_mul_inv_pow_mem_iff, hρ.eq_natCast_iff]
  obtain ⟨ω, bij, -⟩ := exists_bijOn_range (Z := {z : Cusp × B.G // z.2.1 z.1 = z.1 ∧ B.Φ z.2 ∈ T.rotations f j})
    (fun z => B.S.puncture z.1.1) (fun z => T.centre (B.Φ z.1.2)) fun ⟨_, v, a, _⟩ ⟨_, w, b, _, r⟩ =>
      (mem_centre_iff v w (by simpa [mul_assoc] using mul_mem b (inv_mem a)) r.ne_one).symm.trans
        centre_eq_centre_iff.symm
  refine .trans (congrArg Set.ncard ?_) (bij.ncard_eq.symm.trans
    (.trans (congrArg Set.ncard ?_) (ncard_vertices hρ hs (IsLeastTurnOf · (.ofAdd (j : ZMod q))))))
  · refine Set.ext fun _ => ⟨?_, fun ⟨z, eq⟩ => ⟨_, z.2.2, eq⟩⟩
    rintro ⟨ψ, ⟨mem, n, r⟩, rfl⟩
    obtain ⟨v, κ, fixed, rfl⟩ := B.exists_vertex (acts ▸ mem)
      (fun mem => ne ((coset (κ := 1)).1 (by simpa [acts] using mem) ▸ map_one ρ))
      (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.zero_lt_of_lt r.two_le, r.pow_eq_one⟩)
    exact ⟨⟨(v, κ), fixed, mem, n, r⟩, rfl⟩
  · refine Set.ext fun _ => ⟨fun ⟨z, eq⟩ => ⟨_, (isLeastTurnOf_iff hρ ne).2 ⟨_, z.2.1, coset.1 z.2.2.1, z.2.2.2⟩, eq⟩,
      ?_⟩
    rintro ⟨x, hx, rfl⟩
    obtain ⟨κ, fixed, mem, r⟩ := (isLeastTurnOf_iff hρ ne).1 hx
    exact ⟨⟨(x, κ), fixed, coset.2 mem, r⟩, rfl⟩

/-- The monodromy of a branch point determines the rotation type of the vertices over it. -/
private theorem rotationType_eq [NeZero q] (hρ : IsMonodromy ρ) (hρ' : IsMonodromy ρ')
    (same : ρ' (B'.root x') = ρ (B.root x)) : B'.S.rotationType B'.g x' = B.S.rotationType B.g x := by
  classical
  obtain ⟨j, least⟩ : ∃ j, IsLeast {j : ℕ | 0 < j ∧ Multiplicative.ofAdd (j : ZMod q) ∈ zpowers (ρ (B.root x))} j :=
    ⟨_, isLeast_csInf ⟨q, NeZero.pos q, by simp⟩⟩
  obtain ⟨k, lt, power⟩ : ∃ k < orderOf (ρ (B.root x)), ρ (B.root x) ^ k = .ofAdd (j : ZMod q) := by
    simpa using mem_zpowers_iff_mem_range_orderOf.1 least.1.2
  have type {T : Triangulation} [T.IsClosed] {F} {C : Cover T F} {σ : C.G →* Multiplicative (ZMod q)}
      (hσ : IsMonodromy σ) {y} (same : σ (C.root y) = ρ (B.root x)) :
      C.S.rotationType C.g y = (j, ((k : ℤ) : ℚ) / orderOf (ρ (B.root x))) := by
    have root := C.isRootOfLoop y
    obtain ⟨z, edge⟩ := exists_farey y
    have pos : (0 : ℚ) < orderOf (ρ (B.root x)) := by exact_mod_cast orderOf_pos _
    refine HasRotationType.rotationType_eq ⟨by simpa only [root.puncture_pow_eq_iff hσ, same] using least,
      div_nonneg (by simp) pos.le, (div_lt_one pos).2 (by exact_mod_cast lt), _,
      (hσ.eq_natCast_iff (C.root y ^ k) j).1 (by rw [map_pow, same, power]), ?_⟩ C.isLift
    rw [inv_mul_cancel_right]
    exact .of_pow_apply (isLift_of_mem_overgroup C.isLift (C.root y ^ k).2) (root.zpow_apply_eq k) edge.ne.symm
      (orderOf_pos _) (by rw [← same, Subgroup.coe_pow, pow_right_comm, root.pow_orderOf hσ, zpow_natCast])
  rw [type hρ' same, type hρ rfl]

/-- Covers with the same numbers of centres have the same monodromies. Each has one point with trivial monodromy. -/
private theorem exists_equiv [NeZero q] (hρ : IsMonodromy ρ) (hρ' : IsMonodromy ρ') (hs : B.Q.IsTransversal s)
    (hs' : B'.Q.IsTransversal s')
    (sums : ∀ b ≠ 1, ∑ p : s, centresOver (ρ (B.root p)) b = ∑ p : s', centresOver (ρ' (B'.root p)) b) :
    ∃ e : s ≃ s', ∀ p, ρ' (B'.root (e p)) = ρ (B.root p) := by
  classical
  have one {T : Triangulation} [T.IsClosed] {F} {C : Cover T F} {σ : C.G →* Multiplicative (ZMod q)}
      (hσ : IsMonodromy σ) {s} (hs : C.Q.IsTransversal s) : Nonempty (Unique {p : s // σ (C.root p) = 1}) := by
    have iff (p) : σ (C.root p) = 1 ↔ _ := (hσ.eq_one_iff _).trans ((C.unbranched p).trans eq_comm)
    obtain ⟨p, ⟨hp, eq⟩, only⟩ := hs C.vertex
    exact ⟨⟨⟨p, hp⟩, (iff p).2 eq⟩, fun a => Subtype.ext (Subtype.ext (only _ ⟨a.1.2, (iff _).1 a.2⟩))⟩
  have branched {ι : Type} [Fintype ι] (a : ι → Multiplicative (ZMod q)) {b} (ne : b ≠ 1) :
      ∑ i : {i // ¬ a i = 1}, centresOver (a i) b = ∑ i, centresOver (a i) b := by
    rw [← Finset.sum_subtype (Finset.univ.filter (¬ a · = 1)) (by simp) fun i => centresOver (a i) b]
    exact Finset.sum_filter_of_ne fun i _ some one => some (ite_eq_right fun ⟨k, _, _, eq⟩ => ne (by rw [← eq, one, one_pow]))
  obtain ⟨e, same⟩ := exists_equiv_of_sum_centresOver (a := fun p : {p : s // ¬ ρ (B.root p) = 1} => ρ (B.root p))
    (a' := fun p : {p : s' // ¬ ρ' (B'.root p) = 1} => ρ' (B'.root p)) (·.2) (·.2) fun b ne =>
      (branched (fun p : s => ρ (B.root p)) ne).trans
        ((sums b ne).trans (branched (fun p : s' => ρ' (B'.root p)) ne).symm)
  obtain ⟨_⟩ := one hρ hs
  obtain ⟨_⟩ := one hρ' hs'
  let u := Equiv.ofUnique {p : s // ρ (B.root p) = 1} {p : s' // ρ' (B'.root p) = 1}
  refine ⟨(sumCompl _).symm.trans ((u.sumCongr e).trans (sumCompl _)),
    (sumCompl fun p : s => ρ (B.root p) = 1).surjective.forall.2 fun p => ?_⟩
  rw [trans_apply, symm_apply_apply]
  obtain p | p := p
  exacts [(u p).2.trans p.2.symm, same p]

/-- Covers of the same order and genus, with the same numbers of centres, are conjugate. -/
theorem exists_conjugates {f f' : Perm Cusp} (B : Cover T (T.act f)) (B' : Cover T' (T'.act f'))
    (same : T.closedInvariants f = T'.closedInvariants f') : ∃ ψ, Conjugates B.S B'.S ψ B.g B'.g := by
  obtain ⟨size, centres⟩ := Prod.mk.inj same
  have orders : T'.closedOrder f' = T.closedOrder f := by simpa using congrArg List.length centres.symm
  have order : B.S.order B.g = T.closedOrder f := orderMod_congr B.order
  have order' : B'.S.order B'.g = T.closedOrder f := (orderMod_congr B'.order).trans orders
  rw [orders, List.map_inj_left] at centres
  generalize T.closedOrder f = q at order order' centres
  have : NeZero q := ⟨order ▸ B.isPeriodic.order_pos.ne'⟩
  obtain ⟨ρ, hρ⟩ := exists_isMonodromy B.isLift order
  obtain ⟨ρ', hρ'⟩ := exists_isMonodromy B'.isLift order'
  obtain ⟨s, hs⟩ := B.Q.exists_isTransversal
  obtain ⟨s', hs'⟩ := B'.Q.exists_isTransversal
  -- Match the vertices of the quotients by their monodromies.
  obtain ⟨e, monodromy⟩ := exists_equiv hρ hρ' hs hs' fun b ne => by
    obtain ⟨j, lt, rfl⟩ : ∃ j < q, Multiplicative.ofAdd (j : ZMod q) = b := ⟨b.toAdd.val, ZMod.val_lt _, by simp⟩
    rw [← closedCentres_eq_sum hρ hs rfl ne, ← closedCentres_eq_sum hρ' hs' rfl ne, centres j (List.mem_range.2 lt)]
  -- Match the vertices that lie over matched points and on the same sheet.
  choose lift spec using fun γ : B.G => hρ'.surjective (ρ γ)
  obtain ⟨ω, bij, sends⟩ := exists_bijOn_range (fun z : s × B.G => B.S.puncture (z.2.1 z.1))
    (fun z => B'.S.puncture ((lift z.2).1 (e z.1))) fun z z' => by
      simp only [puncture_apply_eq_iff hρ hs, puncture_apply_eq_iff hρ' hs', spec, monodromy, e.injective.eq_iff]
  have partner {γ : B.G} {γ' : B'.G} (same : ρ' γ' = ρ γ) (p : s) :
      B'.S.puncture (γ'.1 (e p)) = ω (B.S.puncture (γ.1 p)) :=
    ((puncture_apply_eq_iff hρ' hs').2 ⟨rfl, by simp [spec, same]⟩).trans (sends (p, γ)).symm
  replace bij : Set.BijOn ω (Set.range B.S.puncture) (Set.range B'.S.puncture) := by
    convert bij using 1 <;>
      refine (Set.range_subset_iff.2 fun x => ?_).antisymm (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)
    · obtain ⟨p, γ, rfl⟩ := exists_apply_eq_cusp hs x
      exact ⟨(p, γ), rfl⟩
    · obtain ⟨p, γ', rfl⟩ := exists_apply_eq_cusp hs' x
      obtain ⟨p, rfl⟩ := e.surjective p
      obtain ⟨γ, eq⟩ := hρ.surjective (ρ' γ')
      exact ⟨(p, γ), (sends (p, γ)).symm.trans (partner eq.symm p).symm⟩
  -- With their vertices removed, the covers have no centres, and they have equally many edges.
  have none {T : Triangulation} [T.IsClosed] {F} (C : Cover T F) : C.S.centres C.g = 0 := funext fun j => by
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (Set.ncard_empty _)
    rintro _ ⟨ψ, k, hψ, r, -⟩
    exact r.ne_one (eq_one_of_pow_eq_one (C.covers.ge ((mem_overgroup C.isLift).2 ⟨j, hψ⟩))
      (Nat.zero_lt_of_lt r.two_le) r.pow_eq_one)
  have sizes : B.S.size = B'.S.size := by
    have vertices := bij.ncard_eq
    rw [ncard_range_puncture, ncard_range_puncture] at vertices
    have := B.keeps.choose_spec.1.size_eq
    have := B'.keeps.choose_spec.1.size_eq
    have := six_dvd_size B.S
    have := six_dvd_size B'.S
    omega
  -- Lemma 7.3 applies, since the matching is equivariant and preserves rotation types.
  refine ((exists_conjugates_iff_of_isPeriodic B.isLift B'.isLift B.isPeriodic B'.isPeriodic bij).2
    ⟨by simp only [invariants, sizes, order, order', none], fun x x' matched => ?_⟩).imp fun _ => And.left
  obtain ⟨p, γ, rfl⟩ := exists_apply_eq_cusp hs x
  obtain ⟨γ', same, rfl⟩ : ∃ γ' : B'.G, ρ' γ' = ρ γ ∧ γ'.1 (e p) = x' :=
    have ⟨δ, hδ, eq⟩ := puncture_eq_iff.1 ((partner (spec γ) p).trans matched.symm)
    let β : B'.G := ⟨δ, deck_le_overgroup hδ⟩
    ⟨β * lift γ, by rw [map_mul, spec, (hρ'.eq_one_iff β).2 hδ, one_mul], eq⟩
  let g : B.G := ⟨B.g, self_mem_overgroup⟩
  let g' : B'.G := ⟨B'.g, self_mem_overgroup⟩
  refine ⟨partner (γ := g * γ) (γ' := g' * γ') ?_ p, rotationType_eq hρ hρ' (by simp [root_apply, monodromy])⟩
  rw [map_mul, map_mul, same, (hρ g 1).2 (by simp [g]), (hρ' g' 1).2 (by simp [g'])]

end Cover

end MappingClasses.Branched
