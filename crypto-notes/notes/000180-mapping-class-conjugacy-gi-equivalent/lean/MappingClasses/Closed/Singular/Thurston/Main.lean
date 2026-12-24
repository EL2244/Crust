import MappingClasses.Closed.Singular.Thurston.Completion
import MappingClasses.Closed.Singular.Thurston.Gaps
import MappingClasses.Closed.Singular.Thurston.Lamination
import MappingClasses.Closed.Singular.Stabilization
import MappingClasses.Closed.Singular.Spun
import MappingClasses.Closed.Singular.Powers
import MappingClasses.Circle.Rotation
import MappingClasses.Growth.Main

/-!
# A pseudo-Anosov class has a singular point

The paper cites the flat metric of a pseudo-Anosov class (Fact 8.7). We prove the one consequence that we need: if no
curve has a finite orbit, then a small power of the class has a principal lift. The proof follows Nielsen, Casson and
Bleiler. On the completed circle, limits of the images of a curve give an invariant lamination (`Lamination`), and a
lift that fixes a side of one of its gaps has six fixed points (`Gaps`). Here we check that the closed surface has the
properties that those files ask for.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Filter Triangulation

variable {T : Triangulation} [T.IsClosed] {f : Perm Cusp} {g p : Perm T.Circle} {k : ℕ}

/-- A deck transformation that commutes with a lift of a power of a pseudo-Anosov class has finite order. For on the
punctured surface, the centralizer of the lift consists of finitely many cosets of its powers, and no non-trivial power
is a push. -/
theorem isOfFinOrder_of_commute (hf : IsLift T T f) (pA : T.ClosedPseudoAnosov f) (pos : 0 < k) (hp : p ∈ T.pi)
    (hg : g ∈ T.pi) (commute : Commute (p * T.act f ^ k) g) : IsOfFinOrder g := by
  obtain ⟨φ, hφ, -, eq⟩ := mem_mod_iff.1 (mul_mem (pi_le_mod hp) (pow_mem (act_mem_mod hf) k))
  obtain ⟨P, hP, -, rfl⟩ := mem_mod_iff.1 (pi_le_mod hg)
  have power : T.IsClosedPower φ f := ⟨hφ, k, pos, p, hp, eq⟩
  rw [← eq] at commute
  obtain ⟨L, all⟩ : ∃ L : List Lift, ∀ ψ, Conjugates T T ψ φ φ → ∃ χ ∈ L, ∃ t : ℤ, ψ * (χ.1 * φ ^ t)⁻¹ ∈ T.deck :=
    ⟨_, (canFind_conjugators.spec (T, ⟨φ, hφ.mem_lifts⟩, T, ⟨φ, hφ.mem_lifts⟩) ⟨hφ, hφ, power.isPseudoAnosov hf pA⟩).2⟩
  have coset (n : ℕ) : ∃ χ ∈ L, ∃ t : ℤ, T.act P ^ n = T.act χ.1 * T.act φ ^ t := by
    have hn := hP.pow n
    obtain ⟨χ, mem, t, same⟩ := all (P ^ n) ⟨hn, by
      rw [mul_assoc _ _ φ⁻¹, ← mul_inv_rev, ← act_eq_act_iff (hn.mul hφ) (hφ.mul hn), act_mul hn hφ, act_mul hφ hn,
        act_pow hP, (commute.pow_right n).eq]⟩
    have hχ : IsLift T T χ.1 := by simpa [mul_assoc] using ((IsLift.of_mem same).inv.mul hn).mul (hφ.zpow t).inv
    exact ⟨χ, mem, t, by rw [← act_pow hP, (act_eq_act_iff hn (hχ.mul (hφ.zpow t))).2 same, act_mul hχ (hφ.zpow t),
      act_zpow hφ]⟩
  choose χ listed t coset using coset
  obtain ⟨i, j, lt, same⟩ := L.finite_toSet.exists_lt_map_eq_of_forall_mem listed
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  obtain ⟨s, eq⟩ : ∃ s : ℤ, T.act P ^ n = T.act φ ^ s := ⟨-t i + t (i + n), mul_left_cancel (a := T.act P ^ i) <| by
    rw [← pow_add, coset, coset, same, mul_assoc, ← zpow_add, add_neg_cancel_left]⟩
  have mem : T.act φ ^ s ∈ T.pi := eq ▸ pow_mem hg n
  obtain rfl : s = 0 := by_contra fun ne => pA.1 <| power.closedPeriodic hf ⟨s.natAbs, by omega, by
    obtain e | e := Int.natAbs_eq s <;> rw [e] at mem
    · rwa [zpow_natCast] at mem
    · rwa [zpow_neg, zpow_natCast, inv_mem_iff] at mem⟩
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, by omega, eq⟩

/-! ## The completed circle -/

variable (T) in
/-- The circle of simple arcs lies densely in a compact circle. -/
theorem exists_completed_circle :
    ∃ (β : Type) (_ : LinearOrder β) (_ : CompactCircle β) (ι : T.Circle → β), IsDense ι := by
  have least (x : T.Circle) : ¬ x < default := x.2.elim (fun h => h.not_lt) fun h => h.2.1.not_gt
  have : DenselyOrdered T.Circle := ⟨fun x y lt => (Circle.exists_ccw lt.ne).imp fun z h => by by_picture [lt, h]⟩
  suffices NoMaxOrder T.Circle from exists_completion
  refine ⟨fun x => ?_⟩
  obtain rfl | ne := eq_or_ne x default
  · exact ⟨_, (not_lt.1 (least _)).lt_of_ne' (Circle.rev_ne _)⟩
  · exact (Circle.exists_ccw ne).imp fun z h => by by_picture [h, least x, least z]

section Completed

variable {β : Type} [LinearOrder β] [CompactCircle β] {ι : T.Circle → β} (d : IsDense ι)
include d

/-- On the completed circle too, a push draws all points but one to the end of its wall. -/
theorem converges_pow_push {x : T.Circle} {P : Perm β} (e : Extends ι x.push P) {z : β} (ne : z ≠ ι x.rev) :
    Converges atTop (fun n : ℕ => (P ^ n) z) (ι x) := fun a b around => by
  obtain ⟨a', b', around', alone⟩ := exists_isolating (ι x) (Set.toFinite {a, b, ι x.rev})
  obtain ⟨p, q, hp, hq, near⟩ := d.exists_around around'
  obtain ⟨u, hu⟩ := d.dense ne.symm
  obtain ⟨v, hv⟩ := d.dense ne
  have drawn {y : T.Circle} (ne : ι y ≠ ι x.rev) : ∀ᶠ n : ℕ in atTop, Ccw a' ((P ^ n) (ι y)) b' :=
    (Circle.eventually_ccw_pow_push (d.preservesOrder.ccw_iff.1 near) (mt (congrArg ι) ne)).mono
      fun n h => by rw [(e.pow n).2]; by_picture [around', hp, hq, d.preservesOrder h]
  refine ((drawn hu.ne₁₂.symm).and (drawn hv.ne₂₃)).mono fun n h => ?_
  have fixed : (P ^ n) (ι x.rev) = ι x.rev := Perm.pow_apply_eq_self_of_apply_eq_self (by simp [e.2]) n
  have : Ccw a' ((P ^ n) z) b' := by
    by_picture [(alone (ι x.rev) (by simp)).resolve_left (d.injective.ne x.rev_ne), h, fixed ▸ (e.pow n).1 hu,
      fixed ▸ (e.pow n).1 hv]
  by_picture [around, around', alone a (by simp), alone b (by simp), this]

/-- The end of a wall is the repelling point of a push. -/
theorem repels (x : T.Circle) : Repels (extensions ι T.pi) (ι x) := by
  obtain ⟨P, e⟩ := d.exists_extends (preservesOrder_of_mem_mod (pi_le_mod x.rev.push_mem_pi))
  obtain ⟨b, hb⟩ := CompactCircle.dense (d.injective.ne x.rev_ne.symm)
  refine ⟨P, ⟨_, x.rev.push_mem_pi, e⟩, by simpa only [e.2, Circle.rev_rev] using congrArg ι x.rev.push_apply_rev, b,
    hb.ne₁₂.symm, fun v => ?_⟩
  obtain rfl | ne := eq_or_ne v (ι x)
  · exact ⟨0, not_ccw_self_left⟩
  · exact (converges_pow_push d e (z := v) (by rwa [Circle.rev_rev]) b (ι x) hb.rotate).exists.imp fun _ h =>
      h.rotate.rotate.asymm

/-- Every chord has a translate in every arc. -/
theorem exists_translate_inside (u v : β) {a b : β} (ne : a ≠ b) :
    ∃ γ ∈ extensions ι T.pi, Ccw a (γ u) b ∧ Ccw a (γ v) b := by
  obtain ⟨a', b', around, alone⟩ := exists_isolating a
    ((((Set.toFinite {u, v}).preimage d.injective.injOn).image fun x => ι x.rev).insert b)
  obtain ⟨x, hx⟩ := d.dense around.ne₂₃
  obtain ⟨P, e⟩ := d.exists_extends (preservesOrder_of_mem_mod (pi_le_mod x.push_mem_pi))
  have drawn (z : β) (hz : z ∈ ({u, v} : Set β)) := converges_pow_push d e (z := z)
    (fun eq => by by_picture [around, hx, alone (ι x) (.inr ⟨x.rev, show ι x.rev ∈ ({u, v} : Set β) from eq ▸ hz,
      congrArg ι x.rev_rev⟩)])
    a b (by by_picture [ne, around, hx, alone b (.inl rfl)])
  obtain ⟨n, h⟩ := ((drawn u (by simp)).and (drawn v (by simp))).exists
  exact ⟨P ^ n, ⟨_, pow_mem x.push_mem_pi n, e.pow n⟩, h⟩

/-- The curves `fⁿ x` cross their images under a power of `f` boundedly often, because intersection numbers are finite
and classes preserve them. -/
theorem fewCrossings (hf : IsLift T T f) (x : T.Circle) {g : Perm β} (hg : g ∈ extensions ι (liftsOfPowers hf)) :
    FewCrossings (extensions ι T.pi) g (fun n => ι ((T.act f ^ n) x)) fun n => ι ((T.act f ^ n) x.rev) := by
  obtain ⟨_, ⟨p, hp, r, rfl⟩, eg⟩ := hg
  have hF := act_mem_mod hf
  obtain ⟨s, all⟩ := Circle.finite_transverse ((T.act f ^ r) x) x
  refine ⟨s.card, fun n δ' ⟨δ, hδ, eδ⟩ => ?_⟩
  -- The lift `h` of `f ^ n` carries the crossings of `c₀` and `cᵣ` to those in question.
  obtain ⟨q, hq, eq⟩ : ∃ q ∈ T.pi, p * T.act f ^ r * δ * T.act f ^ n = q * T.act f ^ n * T.act f ^ r :=
    ⟨_, mul_mem hp (conj_mem_pi (zpow_mem hF r) hδ), by
      rw [mul_assoc _ (T.act f ^ n), ((Commute.refl _).zpow_right r).pow_left n |>.eq]; simp [mul_assoc]⟩
  obtain ⟨h, hh, def_h⟩ : ∃ h ∈ T.mod, h = q * T.act f ^ n := ⟨_, mul_mem (pi_le_mod hq) (pow_mem hF n), rfl⟩
  have ends (y : T.Circle) : g (δ' (ι ((T.act f ^ n) y))) = ι (h ((T.act f ^ r) y)) := by
    rw [eδ.2, eg.2, def_h]
    exact congrArg (fun g : Perm T.Circle => ι (g y)) eq
  refine ⟨s.image fun z => ι (h z), Finset.card_image_le, fun γ' ⟨γ, hγ, eγ⟩ linked => ?_⟩
  simp only [ends, eγ.2, d.preservesOrder.linked_iff] at linked ⊢
  have mem : h⁻¹ * γ * T.act f ^ n ∈ T.pi := by
    simpa [def_h, mul_assoc] using conj_mem_pi (inv_mem (pow_mem hF n)) (mul_mem (inv_mem hq) hγ)
  obtain ⟨k, listed⟩ := all _ (Circle.apply_mem_walls mem x.self_mem_walls) <| by
    rw [Circle.Transverse, Circle.rev_apply (pi_le_mod mem), Circle.rev_apply (zpow_mem hF r)]
    simpa using (preservesOrder_of_mem_mod hh).inv.linked linked.symm
  have hε := conj_mem_pi hh (zpow_mem ((T.act f ^ r) x).push_mem_pi k)
  obtain ⟨ε, e⟩ := d.exists_extends (preservesOrder_of_mem_mod (pi_le_mod hε))
  refine ⟨ε, ⟨_, hε, e⟩, by simp [e.2], by simp [e.2, ← Circle.rev_apply (zpow_mem hF r)], ?_⟩
  rw [e.2]
  exact Finset.mem_image_of_mem _ listed

/-- For every point there is a tiling of which it is not a corner: the spun one, or its image under the pseudo-Anosov
class. -/
theorem exists_tiling (hf : IsLift T T f) (pA : T.ClosedPseudoAnosov f) (z : β) :
    ∃ Tile, IsTiling (extensions ι T.pi) Tile T.size ∧ (∀ p, Corner Tile p → Repels (extensions ι T.pi) p) ∧
      ¬ Corner Tile z := by
  have hℓ := farey_baseEdge
  by_cases corner : Corner (imageTile ι (spun T baseEdge)) z
  · obtain ⟨_, _, a, _, _, tile, rfl, -⟩ := corner
    have hF := act_mem_mod hf
    have d' : IsDense (ι ∘ T.act f) := ⟨d.injective.comp (T.act f).injective,
      d.preservesOrder.comp (preservesOrder_of_mem_mod hF), fun ne => (T.act f).surjective.exists.1 (d.dense ne)⟩
    have same : extensions (ι ∘ T.act f) T.pi = extensions ι T.pi := le_antisymm
      (fun _ ⟨γ, hγ, e⟩ => ⟨_, conj_mem_pi hF hγ, e.1, fun x => by simpa using e.2 ((T.act f)⁻¹ x)⟩)
      fun _ ⟨γ, hγ, e⟩ => ⟨_, conj_mem_pi (inv_mem hF) hγ, e.1, fun x => by simp [e.2]⟩
    refine ⟨imageTile (ι ∘ T.act f) (spun T baseEdge), same ▸ (isTiling_spun hℓ).image d',
      fun _ ⟨_, _, _, _, _, _, eq, _⟩ => eq ▸ repels d _, fun ⟨_, _, a', _, _, tile', eq, _⟩ => ?_⟩
    exact Nat.one_ne_zero (eq_of_pow_apply_eq_pow_apply hf (pA.2 _) (mem_walls_of_corner hℓ ⟨_, _, tile'⟩)
      (mem_walls_of_corner hℓ ⟨_, _, tile⟩) (by simpa using d.injective eq))
  · exact ⟨_, (isTiling_spun hℓ).image d, fun _ ⟨_, _, _, _, _, _, eq, _⟩ => eq ▸ repels d _, corner⟩

/-- A pseudo-Anosov class preserves a lamination, which has leaves in every arc. -/
theorem exists_lamination (hf : IsLift T T f) (pA : T.ClosedPseudoAnosov f) :
    ∃ L, IsLamination (extensions ι (liftsOfPowers hf)) L ∧
      ∀ p q, p ≠ q → ∃ u v, Limit L u v ∧ Ccw p u v ∧ Ccw p v q := by
  let x : T.Circle := default
  obtain ⟨a, b, ne, simple⟩ := exists_leaf (u := fun n => ι ((T.act f ^ n) x)) (v := fun n => ι ((T.act f ^ n) x.rev))
    (exists_tiling d hf pA) (fun n => d.injective.ne ((T.act f ^ n).injective.ne x.rev_ne.symm))
    fun _ ⟨γ, hγ, e⟩ m n eq => eq_of_pow_apply_eq_pow_apply hf (pA.2 x)
      (Circle.apply_mem_walls (conj_mem_pi (inv_mem (pow_mem (act_mem_mod hf) m)) hγ) x.self_mem_walls) x.self_mem_walls
      (by simpa using d.injective ((e.2 _).symm.trans eq))
  refine ⟨fun u v => ∃ g ∈ extensions ι (liftsOfPowers hf), g a = u ∧ g b = v, ⟨fun _ ⟨_, _, e⟩ => e.1, ?_, ?_⟩,
    fun p q pq => ?_⟩
  · rintro _ _ ⟨g, hg, rfl, rfl⟩ _ _ ⟨h, hh, rfl, rfl⟩ linked
    have mem := mul_mem (inv_mem hg) hh
    exact simple _ mem.choose_spec.2.1 (fewCrossings d hf x mem) (by simpa using hg.choose_spec.2.1.inv.linked linked)
  · rintro g _ _ hg ⟨h, hh, rfl, rfl⟩
    exact ⟨_, mul_mem hg hh, rfl, rfl⟩
  · obtain ⟨γ', ⟨γ, hγ, e⟩, ha, hb⟩ := exists_translate_inside d a b pq
    have mem : γ' ∈ extensions ι (liftsOfPowers hf) := ⟨γ, ⟨γ, hγ, 0, rfl⟩, e⟩
    obtain h | h : Ccw p (γ' a) (γ' b) ∨ Ccw p (γ' b) (γ' a) := by by_picture [ha, hb, γ'.injective.ne ne]
    · exact ⟨_, _, limit_of_mem ⟨γ', mem, rfl, rfl⟩, h, hb⟩
    · exact ⟨_, _, .symm (limit_of_mem ⟨γ', mem, rfl, rfl⟩), h, ha⟩

omit [CompactCircle β] [T.IsClosed] in
/-- A map whose extension has six fixed points is principal, because they bound three disjoint invariant arcs. -/
theorem isPrincipal_of_six_fixed {g' : Perm β} (e : Extends ι g g') {a a' b b' c c' : β}
    (order : Ccw a b c ∧ Ccw a a' b ∧ Ccw b b' c ∧ Ccw c c' a) (fixed : ∀ z ∈ [a, a', b, b', c, c'], g' z = z) :
    IsPrincipal g := by
  have traps {a a' : β} {u v : T.Circle} (fa : g' a = a) (fa' : g' a' = a') (h : Ccw (ι u) a a' ∧ Ccw (ι u) a' (ι v)) :
      Traps g u v := by
    obtain ⟨x, hx⟩ := d.dense h.1.ne₂₃
    obtain ⟨y, hy⟩ := d.dense hx.ne₂₃
    refine ⟨x, y, mt (congrArg ι) hy.ne₁₂, fun z hz n => d.preservesOrder.ccw_iff.1 ?_⟩
    have := (e.pow n).1 (show Ccw a (ι z) a' by by_picture [hx, hy, d.preservesOrder hz])
    rw [(e.pow n).2, Perm.pow_apply_eq_self_of_apply_eq_self fa, Perm.pow_apply_eq_self_of_apply_eq_self fa'] at this
    by_picture [h, this]
  have two {a a' b : β} (h : Ccw a a' b) : ∃ x y, (Ccw a a' (ι x) ∧ Ccw a (ι x) (ι y)) ∧ Ccw a (ι y) b := by
    obtain ⟨x, hx⟩ := d.dense h.ne₂₃
    obtain ⟨y, hy⟩ := d.dense hx.ne₂₃
    exact ⟨x, y, by by_picture [h, hx, hy]⟩
  obtain ⟨abc, ha, hb, hc⟩ := order
  obtain ⟨A', B, hA', hB⟩ := two ha
  obtain ⟨B', C, hB', hC⟩ := two hb
  obtain ⟨C', A, hC', hA⟩ := two hc
  obtain ⟨ABC, h₁, h₂, h₃⟩ : Ccw (ι A) (ι B) (ι C) ∧ Ccw (ι A) a (ι B) ∧ Ccw (ι B) b (ι C) ∧ Ccw (ι C) c (ι A) := by
    by_picture [abc, hA, hB, hC]
  have arc {a a' : β} {A A' B : T.Circle} (fa : g' a = a) (fa' : g' a' = a') (h : Ccw (ι A) a (ι B))
      (h' : Ccw a a' (ι A') ∧ Ccw a (ι A') (ι B)) : Ccw A A' B ∧ Traps g A A' :=
    ⟨d.preservesOrder.ccw_iff.1 (by by_picture [h, h'.2]), traps fa fa' (by by_picture [h, h'])⟩
  replace h₁ := arc (fixed _ (by simp)) (fixed _ (by simp)) h₁ hA'
  replace h₂ := arc (fixed _ (by simp)) (fixed _ (by simp)) h₂ hB'
  replace h₃ := arc (fixed _ (by simp)) (fixed _ (by simp)) h₃ hC'
  exact ⟨A, A', B, B', C, C', ⟨d.preservesOrder.ccw_iff.1 ABC, h₁.1, h₂.1, h₃.1⟩, h₁.2, h₂.2, h₃.2⟩

end Completed

/-- **A small power of a pseudo-Anosov class has a principal lift.** This takes the place of Fact 8.7. -/
theorem exists_principal_of_pseudoAnosov (hf : IsLift T T f) (pA : T.ClosedPseudoAnosov f) :
    ∃ k, 0 < k ∧ k ≤ T.size ∧ ∃ p ∈ T.pi, IsPrincipal (p * T.act f ^ k) := by
  -- Extend the tiling, the class and the deck group to the completed circle.
  obtain ⟨β, _, _, ι, d⟩ := exists_completed_circle T
  have t := (isTiling_spun (T := T) farey_baseEdge).image d
  have hF := act_mem_mod hf
  obtain ⟨φ, eφ⟩ := d.exists_extends (preservesOrder_of_mem_mod hF)
  have le : extensions ι T.pi ≤ extensions ι (liftsOfPowers hf) := fun _ ⟨γ, hγ, e⟩ => ⟨γ, ⟨γ, hγ, 0, rfl⟩, e⟩
  have hφ : φ ∈ extensions ι (liftsOfPowers hf) := ⟨_, ⟨1, one_mem _, 1, by simp⟩, eφ⟩
  have normal : ∀ g ∈ extensions ι (liftsOfPowers hf), ∀ γ ∈ extensions ι T.pi, g * γ * g⁻¹ ∈ extensions ι T.pi := by
    rintro _ ⟨_, ⟨p, hp, r, rfl⟩, eg⟩ _ ⟨γ, hγ, e⟩
    exact ⟨_, conj_mem_pi (mul_mem (pi_le_mod hp) (zpow_mem hF r)) hγ, (eg.mul e).mul eg.inv⟩
  -- An invariant lamination, one of its gaps, and a lift that fixes a side of the gap.
  obtain ⟨L, l, everywhere⟩ := exists_lamination d hf pA
  obtain ⟨_, _, _, o, side, free, free'⟩ := exists_gap l everywhere
  obtain ⟨k, pos, small, γ, hγ, a, z, a', o, side, free, fa, fa'⟩ :=
    exists_fixed_side t l le hφ (fun γ hγ n => normal _ (pow_mem hφ n) γ hγ) o side free free'
  have hψ := mul_mem (le hγ) (pow_mem hφ k)
  obtain ⟨p, hp, eγ⟩ := hγ
  have eψ := eγ.mul (eφ.pow k)
  -- The lift fixes no corner, since that would be a curve with a finite orbit.
  have moves : ∀ z, Corner (imageTile ι (spun T baseEdge)) z → (γ * φ ^ k) z ≠ z := by
    rintro _ ⟨_, _, x, _, _, -, rfl, -⟩ fixed
    exact pA.2 x (closedFiniteOrbit_of_apply_mem_walls hf pos hp x.self_mem_walls
      ((d.injective ((eψ.2 x).symm.trans fixed)).symm ▸ x.self_mem_walls))
  -- A deck transformation that shares a fixed point with it commutes with it, and so is trivial.
  have alone (δ') (hδ' : δ' ∈ extensions ι T.pi) (z) (fψ : (γ * φ ^ k) z = z) (fδ : δ' z = z) : δ' = 1 := by
    have commute := t.commute_of_fixes eψ.1 (fun γ hγ n => normal _ (zpow_mem hψ n) γ hγ) hδ' (moves z · fψ) fψ fδ
    obtain ⟨δ, hδ, e⟩ := hδ'
    obtain ⟨n, pos, one⟩ :=
      (isOfFinOrder_of_commute hf pA pos hp hδ ((d.eq_iff (eψ.mul e) (e.mul eψ)).1 commute)).exists_pow_eq_one
    exact e.1.eq_one_of_apply_eq pos ((d.eq_iff (e.pow n) .one).2 one) fδ
  obtain ⟨_, _, _, _, _, _, order, fixed⟩ := exists_six_fixed t l le hψ moves alone side fa fa' o free
  exact ⟨k, pos, small, p, hp, isPrincipal_of_six_fixed d eψ order fixed⟩

end MappingClasses.Singular
