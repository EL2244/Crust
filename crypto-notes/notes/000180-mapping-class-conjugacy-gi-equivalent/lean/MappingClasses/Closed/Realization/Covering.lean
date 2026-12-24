import MappingClasses.Closed.Realization.Model
import MappingClasses.Closed.Realization.RegularCovers
import MappingClasses.Closed.Periodic.Branched.Vertices
import MappingClasses.Closed.Periodic.Boundary
import MappingClasses.Closed.Periodic.Orbit

/-!
# From a presentation to a branched covering

Suppose that the lifts of the powers of a periodic class form the fundamental group of an orbifold. The fundamental
group of the surface is a normal subgroup of finite index, and so defines a branched covering of the orbifold. As it has
no torsion, the cover has no cone points, and by the theorem of Dehn and Nielsen the cover is the given surface.

From this covering we also read off that the orbifold is hyperbolic, and that its cone points account for all lifts of
finite order. `Descent` needs these facts.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation Branched

namespace Orbifold

variable {T U : Triangulation} [T.IsClosed] {f : Perm Cusp} {σ : Shape} {S : Letter → T.extended f}

/-- The fundamental group `T.pi` of the closed surface arises by filling in the puncture. -/
private theorem exists_fillsIn_pi (T : Triangulation) [T.IsClosed] :
    ∃ η : T.deck →* T.pi, FillsIn η ∧ ∀ γ, (η γ).1 = closeUp T γ := by
  refine ⟨(closeUp T).codRestrict T.pi fun γ => push_mem_pi γ.2,
    ⟨fun p => ?_, fun p => Subtype.ext (push_loop p), fun γ one => ?_⟩, fun _ => rfl⟩
  · obtain ⟨γ, hγ, eq⟩ := mem_pi_iff.1 p.2
    exact ⟨⟨γ, hγ⟩, Subtype.ext eq⟩
  have le : T.contractible ≤ (Subgroup.closure (Set.range (around T))).map T.deck.subtype :=
    (Subgroup.closure_le _).2 fun δ ⟨hδ, p, fixed⟩ => (exists_eq_zpow_loop hδ fixed).elim fun k eq =>
      ⟨around T p ^ k, zpow_mem (Subgroup.subset_closure (Set.mem_range_self p)) k, eq.symm⟩
  obtain ⟨δ, mem, eq⟩ := le ((push_eq_one_iff γ.2).1 (congrArg Subtype.val one))
  exact Subtype.ext eq ▸ mem

/-- The cyclic group that a periodic class generates. -/
private theorem exists_finite_quotient (hf : IsLift T T f) (periodic : T.ClosedPeriodic f) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (ρ : T.extended f →* H),
      Function.Surjective ρ ∧ ∀ ψ, ρ ψ = 1 ↔ ψ.1 ∈ T.pi := by
  obtain ⟨q, pos, mem⟩ := periodic
  have period : Lines.HasPeriod T f q := ⟨hf, pos, mem⟩
  let N := T.pi.subgroupOf (T.extended f)
  have : N.Normal := ⟨fun _ hp ψ => conj_mem_pi (period.le_mod ψ.2) hp⟩
  refine ⟨_, _, .of_surjective (fun j : Fin q => QuotientGroup.mk' N ⟨_, Lines.pow_mem_extended j⟩) ?_,
    QuotientGroup.mk' N, QuotientGroup.mk'_surjective N, QuotientGroup.eq_one_iff⟩
  refine (QuotientGroup.mk'_surjective N).forall.2 fun ψ => ?_
  obtain ⟨j, lt, p, hp, eq⟩ := period.exists_eq_mul_pow ψ.2
  have one : QuotientGroup.mk' N ⟨p, Lines.pi_le_extended hp⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hp
  exact ⟨⟨j, lt⟩, by rw [show ψ = ⟨p, Lines.pi_le_extended hp⟩ * ⟨_, Lines.pow_mem_extended j⟩ from Subtype.ext eq,
    map_mul, one, one_mul]⟩

/-- A covering that is defined by a map onto the lifts of the powers of `f`, and whose total space is the given surface,
realizes `f`. -/
private theorem exists_cover_of_keeps {Q : Triangulation} (hf : IsLift T T f) (periodic : T.ClosedPeriodic f)
    {η : Q.deck →* T.extended f} (onto : Function.Surjective η) (le : U.deck ≤ Q.deck)
    (mem_iff : ∀ γ : Q.deck, γ.1 ∈ U.deck ↔ (η γ).1 ∈ T.pi) {m : U.deck →* T.deck} {v : Cusp} (keeps : Keeps m v)
    (agrees : ∀ γ, closeUp T (m γ) = (η ⟨γ.1, le γ.2⟩).1)
    (unbranched : ∀ x, Q.loop x ∈ U.deck ↔ Q.puncture v = Q.puncture x) :
    ∃ (B : Cover T (T.act f)) (same : B.G = Q.deck), ∀ κ, B.Φ κ = (η ⟨κ.1, same.le κ.2⟩).1 := by
  obtain ⟨q, pos, mem⟩ := periodic
  have period : Lines.HasPeriod T f q := ⟨hf, pos, mem⟩
  obtain ⟨g, lies⟩ : ∃ g, (η g).1 = T.act f :=
    (onto ⟨_, Subgroup.subset_closure (.inl rfl)⟩).imp fun _ => congrArg Subtype.val
  have hg : IsLift U U g.1 := by
    have conj (δ : Q.deck) {γ} (hγ : γ ∈ U.deck) : δ.1 * γ * δ.1⁻¹ ∈ U.deck := (mem_iff (δ * ⟨γ, le hγ⟩ * δ⁻¹)).2 <| by
      simpa using conj_mem_pi (period.le_mod (η δ).2) ((mem_iff ⟨γ, le hγ⟩).1 hγ)
    exact ⟨fun ccw => preservesOrder_of_mem g.2 ccw, fun γ => ⟨fun h => by simpa [mul_assoc] using conj g⁻¹ h, conj g⟩⟩
  have same : U.overgroup g.1 = Q.deck := le_antisymm (sup_le le (Subgroup.zpowers_le.2 g.2)) fun γ hγ => by
    obtain ⟨j, -, p, hp, eq⟩ := period.exists_eq_mul_pow (η ⟨γ, hγ⟩).2
    exact (mem_overgroup hg).2 ⟨j, (mem_iff (⟨γ, hγ⟩ * (g ^ j)⁻¹)).2 (by simpa [eq, lies] using hp)⟩
  exact ⟨⟨U, Q, g.1, hg, same.symm, (T.extended f).subtype.comp (η.comp (Subgroup.inclusion same.le)),
    fun _ => period.le_mod (η _).2, lies, v, ⟨m, keeps, agrees⟩, fun n => by simpa [lies] using mem_iff (g ^ n),
    unbranched⟩, same, fun _ => rfl⟩

namespace Shape.Triangulated

variable (M : σ.Triangulated S) (h : σ.PresentsClosed S)
include h

/-- A rotation about a cone point that lies in the fundamental group of the surface is trivial. -/
theorem map_mem_pi_iff {γ : M.Q.deck} {p : Cusp} (fixed : γ.1 p = p) : (M.η γ).1 ∈ T.pi ↔ M.η γ = 1 :=
  let ⟨_, pos, one⟩ := isOfFinOrder_iff_pow_eq_one.1 (M.isOfFinOrder h fixed)
  ⟨fun mem => Subtype.ext (Lines.eq_one_of_pow_eq_one mem pos (congrArg Subtype.val one)), fun one => one ▸ one_mem _⟩

/-- So the cover has no cone points. With its vertices put back, it has the fundamental group of the surface. -/
theorem exists_fillsIn (le : U.deck ≤ M.Q.deck) (mem_iff : ∀ γ : M.Q.deck, γ.1 ∈ U.deck ↔ (M.η γ).1 ∈ T.pi) :
    ∃ P : U.deck →* T.pi, FillsIn P ∧ ∀ γ, (P γ).1 = (M.η ⟨γ.1, le γ.2⟩).1 := by
  refine ⟨((T.extended f).subtype.comp (M.η.comp (Subgroup.inclusion le))).codRestrict T.pi fun γ => (mem_iff _).1 γ.2,
    ⟨fun p => ?_, fun p => Subtype.ext ?_, fun γ one => ?_⟩, fun _ => rfl⟩
  · obtain ⟨γ, eq⟩ := M.surjective ⟨p.1, Lines.pi_le_extended p.2⟩
    exact ⟨⟨γ.1, (mem_iff γ).2 (eq ▸ p.2)⟩, Subtype.ext (congrArg Subtype.val eq :)⟩
  · exact (congrArg Subtype.val ((M.map_mem_pi_iff h (γ := ⟨_, le (U.loop_mem p)⟩) (U.loop_apply_self p)).1
      ((mem_iff _).1 (U.loop_mem p))) :)
  have loops : M.η.ker ≤ (Subgroup.closure (Set.range (around U))).map (Subgroup.inclusion le) :=
    M.ker_le.trans <| (Subgroup.closure_le _).2 fun δ ⟨one, p, fixed⟩ =>
      (exists_eq_zpow_loop ((mem_iff δ).2 (one ▸ one_mem _)) fixed).elim fun k eq =>
        ⟨around U p ^ k, zpow_mem (Subgroup.subset_closure (Set.mem_range_self p)) k, Subtype.ext eq.symm⟩
  obtain ⟨δ, mem, eq⟩ := loops (x := Subgroup.inclusion le γ) (Subtype.ext (congrArg Subtype.val one :))
  exact Subgroup.inclusion_injective le eq ▸ mem

/-- The realization. Its quotient is the triangulated orbifold, or its mirror image under `r`. -/
theorem exists_cover (hf : IsLift T T f) (periodic : T.ClosedPeriodic f) :
    ∃ (B : Cover T (T.act f)) (r : Perm Cusp) (μ : B.G ≃* M.Q.deck),
      (∀ κ x, (μ κ).1 (r x) = r (κ.1 x)) ∧ ∀ κ, B.Φ κ = (M.η (μ κ)).1 := by
  obtain ⟨H, _, _, ρ, onto, ker⟩ := exists_finite_quotient hf periodic
  obtain ⟨U, cover, -⟩ := exists_isRegularCover (ρ := ρ.comp M.η) (onto.comp M.surjective)
  have mem_iff (γ) := (cover.mem_iff γ).trans (ker _)
  obtain ⟨P, hP, values⟩ := M.exists_fillsIn h cover.le mem_iff
  obtain ⟨η, hη, closes⟩ := exists_fillsIn_pi T
  -- By the theorem of Dehn and Nielsen, the cover `U` or its mirror image is the given surface.
  obtain ⟨ε, sign, fills⟩ := hP.exists_keeps hη (M.cusp M.extra)
  obtain ⟨r, mirror⟩ := exists_isSignedLift sign
  obtain ⟨⟨U', hU⟩, Q', hQ⟩ := And.intro (mirror U) (mirror M.Q)
  obtain ⟨m, keeps, agrees⟩ := fills hU
  have mem_iff' (γ : Q'.deck) := (hU.mem_iff γ.1).symm.trans (mem_iff (hQ.equiv γ))
  obtain ⟨B, same, acts⟩ := exists_cover_of_keeps hf periodic (η := M.η.comp hQ.equiv.toMonoidHom)
    (M.surjective.comp hQ.equiv.surjective) (fun γ hγ => (hQ.mem_iff γ).1 (cover.le ((hU.mem_iff γ).2 hγ)))
    mem_iff' keeps (fun γ => by rw [← closes, agrees, values]; rfl) fun x => by
      refine (mem_iff' (around Q' x)).trans ?_
      rw [hQ.equiv_around, M.map_mem_pi_iff h (γ := _ ^ ε) (M.Q.zpow_loop_apply_self (r x) ε), ← hQ.puncture_eq_iff]
      obtain rfl | rfl := sign <;> simp [M.map_around_eq_one_iff]
  exact ⟨B, r, (MulEquiv.subgroupCongr same).trans hQ.equiv, fun _ => hQ.equiv_apply _, acts⟩

end Shape.Triangulated

private theorem nonempty_triangulated_extended (h : σ.PresentsClosed S) : Nonempty (σ.Triangulated S) := by
  have x : T.Circle := default
  obtain ⟨y, hy⟩ := x.side_nonempty
  refine h.nonempty_triangulated (g := ⟨x.push, Lines.pi_le_extended x.push_mem_pi⟩) fun one => ?_
  simpa [show x.push = 1 from congrArg Subtype.val one] using Circle.ccw_push hy

/-- If the lifts of the powers of a periodic class form the group of an orbifold, then the class is realized by a
branched covering. -/
theorem IsOrbifoldGroup.nonempty_cover (h : IsOrbifoldGroup (T.extended f)) (hf : IsLift T T f)
    (periodic : T.ClosedPeriodic f) : Nonempty (Branched.Cover T (T.act f)) :=
  let ⟨_, _, h⟩ := h
  let ⟨M⟩ := nonempty_triangulated_extended h
  (M.exists_cover h hf periodic).nonempty

namespace Shape.PresentsClosed

variable (h : σ.PresentsClosed S) (hf : IsLift T T f) (periodic : T.ClosedPeriodic f)
include h hf periodic

/-- The orbifold is hyperbolic, by the formula of Riemann and Hurwitz. -/
theorem isHyperbolic : σ.IsHyperbolic S := by
  obtain ⟨M⟩ := nonempty_triangulated_extended h
  obtain ⟨H, _, _, ρ, onto, ker⟩ := exists_finite_quotient hf periodic
  obtain ⟨U, cover, edges⟩ := exists_isRegularCover (ρ := ρ.comp M.η) (onto.comp M.surjective)
  obtain ⟨P, hP, -⟩ := M.exists_fillsIn h cover.le fun γ => (cover.mem_iff γ).trans (ker _)
  obtain ⟨η, hη, -⟩ := exists_fillsIn_pi T
  have negative : 6 * U.vertices < Nat.card H * M.Q.size := by
    have : 2 ≤ (2 + U.size / 6 - U.vertices) / 2 := IsClosed.two_le_genus.trans (hP.genus_eq hη).ge
    omega
  have vertices := cover.sum_le_vertices (s := (M.extra :: σ.properHoles S).toFinset) (p := M.cusp)
    (n := fun j => orderOf (M.η (around M.Q (M.cusp j))))
    (fun i hi j hj eq => (M.existsUnique _).unique ⟨List.mem_toFinset.1 hi, eq⟩ ⟨List.mem_toFinset.1 hj, rfl⟩)
    fun j _ => ⟨orderOf_pos_iff.2 (M.isOfFinOrder h (M.Q.loop_apply_self _)), by
      rw [MonoidHom.comp_apply, ← map_pow, pow_orderOf_eq_one, map_one]⟩
  have new : M.extra ∉ (σ.properHoles S).toFinset := fun mem =>
    (mem_properHoles.1 (List.mem_toFinset.1 mem)).2 ((M.map_cone _ (List.mem_toFinset.1 mem)).symm.trans M.map_extra)
  rw [List.toFinset_cons, Finset.sum_insert new, M.map_extra, orderOf_one, Nat.cast_one, div_one,
    Finset.sum_congr rfl (g := fun j => (Nat.card H : ℚ) * (1 / orderOf (S (.x j)))) fun j hj => by
      rw [M.map_cone j (List.mem_toFinset.1 hj), mul_one_div], ← Finset.mul_sum] at vertices
  rw [IsHyperbolic, ← List.sum_toFinset _ σ.nodup, ← Finset.sum_subset (s₁ := (σ.properHoles S).toFinset)
    (fun j => by simp +contextual [mem_properHoles]) (by simp +contextual [mem_properHoles]), Finset.sum_sub_distrib,
    Finset.sum_const, List.toFinset_card_of_nodup (l := σ.properHoles S) (σ.nodup.filter _), nsmul_one]
  have euler : (M.Q.size : ℚ) + 6 = 6 * (2 * σ.genus + (σ.properHoles S).length) := mod_cast M.euler
  replace negative : (6 : ℚ) * U.vertices < Nat.card H * M.Q.size := mod_cast negative
  generalize ∑ j ∈ (σ.properHoles S).toFinset, 1 / (orderOf (S (.x j)) : ℚ) = s at vertices ⊢
  have : 6 * (1 + s) < M.Q.size := lt_of_mul_lt_mul_left (by linarith) (Nat.cast_nonneg (Nat.card H))
  linarith

/-- Every lift of finite order is a rotation about a cone point. -/
theorem exists_isConj_pow {ψ : T.extended f} (finite : IsOfFinOrder ψ) (ne : ψ ≠ 1) :
    ∃ j ∈ σ.holes, ∃ m : ℕ, IsConj (S (.x j) ^ m) ψ := by
  obtain ⟨M⟩ := nonempty_triangulated_extended h
  obtain ⟨B, r, μ, moves, acts⟩ := M.exists_cover h hf periodic
  obtain ⟨κ, rfl⟩ := M.surjective.comp μ.surjective ψ
  replace finite := (T.extended f).subtype.isOfFinOrder finite
  obtain ⟨n, pos, one⟩ := isOfFinOrder_iff_pow_eq_one.1 finite
  obtain ⟨v, κ', fixed, same⟩ := Cover.exists_apply_eq (κ := κ) (acts κ ▸ finite) fun mem =>
    ne (Subtype.ext (Lines.eq_one_of_pow_eq_one (acts κ ▸ mem) pos one))
  obtain ⟨k, power⟩ := exists_eq_zpow_around ((moves κ' v).trans (congrArg r fixed))
  rw [acts, acts, power, map_zpow] at same
  rw [Function.comp_apply, ← Subtype.ext same] at ne ⊢
  obtain ⟨j, hj, g, eq⟩ := (M.cusp_cases (r v)).resolve_left fun h => ne (by simp [h.2])
  obtain ⟨m, natural : _ ^ m = _ ^ k⟩ := (h.finite j (mem_properHoles.1 hj).1).mem_powers_iff_mem_zpowers.2 ⟨k, rfl⟩
  exact ⟨j, (mem_properHoles.1 hj).1, m, isConj_iff.2 ⟨g, by rw [eq, conj_zpow, ← natural]⟩⟩

/-- A rotation has only one centre. -/
theorem malnormal {i j k l : ℕ} (hi : i ∈ σ.holes) (hj : j ∈ σ.holes) {γ : T.extended f} (ne : S (.x i) ^ k ≠ 1)
    (conj : γ * S (.x i) ^ k * γ⁻¹ = S (.x j) ^ l) : i = j ∧ ∃ m : ℤ, γ = S (.x i) ^ m := by
  replace hi : i ∈ σ.properHoles S := mem_properHoles.2 ⟨hi, fun one => ne (by simp [one])⟩
  replace hj : j ∈ σ.properHoles S := mem_properHoles.2 ⟨hj, fun one => ne (by simpa [one] using conj)⟩
  obtain ⟨M⟩ := nonempty_triangulated_extended h
  obtain ⟨B, r, μ, moves, acts⟩ := M.exists_cover h hf periodic
  have centre : ∀ (α β : M.Q.deck) (v w), α.1 v = v → β.1 w = w → M.η α = M.η β → M.η α ≠ 1 →
      ∃ ν, M.η ν = 1 ∧ ν.1 v = w := by
    refine μ.surjective.forall₂.2 fun α β => r.surjective.forall₂.2 fun v w hv hw same ne => ?_
    obtain ⟨ν, one, rfl⟩ := Cover.exists_apply_eq_of_map_eq (r.injective ((moves α v).symm.trans hv))
      (r.injective ((moves β w).symm.trans hw)) (by rw [acts, acts, same]) fun one => ne (Subtype.ext (acts α ▸ one))
    exact ⟨μ ν, Subtype.ext (acts ν ▸ one), moves ν v⟩
  obtain ⟨γ, rfl⟩ := M.surjective γ
  obtain ⟨ν, one, meets⟩ := centre (around M.Q (γ.1 (M.cusp i)) ^ k) (around M.Q (M.cusp j) ^ l) _ _
    (M.Q.zpow_loop_apply_self _ k) (M.Q.zpow_loop_apply_self _ l)
    (by simpa [around_apply, M.map_cone, hi, hj] using conj) (by simpa [around_apply, M.map_cone, hi] using ne)
  obtain rfl : i = j := (M.existsUnique (M.cusp j)).unique
    ⟨.tail _ hi, puncture_eq_iff.2 ⟨_, (ν * γ).2, meets⟩⟩ ⟨.tail _ hj, rfl⟩
  exact ⟨rfl, (exists_eq_zpow_around (γ := ν * γ) meets).imp fun m eq => by
    simpa [one, M.map_cone i hi] using congrArg M.η eq⟩

end Shape.PresentsClosed

end Orbifold

end MappingClasses
