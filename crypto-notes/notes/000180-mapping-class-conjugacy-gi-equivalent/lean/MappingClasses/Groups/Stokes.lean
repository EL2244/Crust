import MappingClasses.Groups.Domain

/-!
# Summing over the triangles

To compare areas without a metric, we write the orientation of a triangle as a sum over its sides. Cut the circle open
at `∞`, and let the *ascent* of a chord be `1` if it leads upwards and `-1` if it leads downwards. The ascents of the
sides of a triangle add up to its orientation.

A deck transformation changes the ascent of a chord by a contribution from each end, which we call a *charge*. Because
the deck group is free, its Euler class vanishes, which means that the charges can be chosen to add up under
composition. Then, by a form of Stokes's theorem, the sum over the sides of all triangles is concentrated at the
punctures.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset

variable {T : Triangulation} {k : Perm Cusp → Cusp → ℤ} {γ : Perm Cusp} {p q x y z : Cusp} {s : Finset Cusp}

/-- `k γ x` is a charge for moving the cusp `x` by `γ`, and the charges for successive moves add up. In other words, `k`
is a crossed homomorphism from the deck group to the functions on the cusps. -/
def Triangulation.IsCharge (T : Triangulation) (k : Perm Cusp → Cusp → ℤ) : Prop :=
  ∀ γ ∈ T.deck, ∀ δ ∈ T.deck, ∀ x, k (γ * δ) x = k γ (δ x) + k δ x

namespace Triangulation.IsCharge

theorem one (hk : T.IsCharge k) (x : Cusp) : k 1 x = 0 := by
  have := hk 1 (one_mem _) 1 (one_mem _) x
  simp only [mul_one, Perm.one_apply] at this
  omega

theorem inv (hk : T.IsCharge k) (hγ : γ ∈ T.deck) (x : Cusp) : k γ⁻¹ (γ x) = -k γ x := by
  have := hk _ (inv_mem hγ) _ hγ x
  rw [inv_mul_cancel, hk.one] at this
  omega

/-- The charge for a peripheral loop depends only on the puncture. -/
theorem loop_eq (hk : T.IsCharge k) (same : T.puncture p = T.puncture q) : k (T.loop p) p = k (T.loop q) q := by
  obtain ⟨γ, hγ, rfl⟩ := puncture_eq_iff.1 same
  have := hk _ (T.loop_mem (γ p)) _ hγ p
  rw [show T.loop (γ p) * γ = γ * T.loop p by simp [loop_deck_apply hγ], hk _ hγ _ (T.loop_mem p),
    T.loop_apply_self] at this
  omega

/-- The charges for the pairings around a puncture add up to that for the clockwise loop. -/
theorem sum_edgesAt (hk : T.IsCharge k) (D : Domain T) (p : Cusp) :
    ∑ e ∈ T.edgesAt p, k (D.pairing e) (D.corner (T.next (T.rev e))) = -k (T.loop p) p := by
  obtain ⟨y, hy⟩ := exists_farey p
  obtain ⟨e, h⟩ : ∃ e, T.Over p y e := ⟨_, T.over_under hy⟩
  have returns : ((T.next * T.rev) ^ MulAction.period (T.next * T.rev) e) e = e :=
    MulAction.pow_period_smul (T.next * T.rev) e
  have read (n : ℕ) : T.readAround D.pairing e n ∈ T.deck ∧
      ∑ i ∈ range n, k (D.pairing (((T.next * T.rev) ^ i) e)) (D.corner (T.next (T.rev (((T.next * T.rev) ^ i) e)))) =
        k (T.readAround D.pairing e n) (D.corner (((T.next * T.rev) ^ n) e)) := by
    induction n with
    | zero => exact ⟨one_mem _, (hk.one _).symm⟩
    | succ n ih =>
      rw [readAround_succ, sum_range_succ, ih.2, hk _ ih.1 _ (D.pairing_mem _), pow_succ']
      exact ⟨mul_mem ih.1 (D.pairing_mem _), by simp only [Perm.mul_apply, D.pairing_corner_next]⟩
  rw [h.sum_edgesAt rfl, (read _).2, returns, hk.loop_eq ((h.puncture_eq_iff (D.lies_over e)).2 (.refl _ _)),
    ← hk.inv (T.loop_mem _), T.loop_apply_self, D.loop_corner rfl, inv_inv]

/-- **Stokes's theorem.** The two sides of an edge cancel, apart from the charges for carrying one to the other. -/
theorem stokes (hk : T.IsCharge k) (D : Domain T) (hs : T.IsTransversal s) {ρ : Cusp → Cusp → ℤ}
    (odd : ∀ x y, ρ y x = -ρ x y) (change : ∀ γ ∈ T.deck, ∀ x y, ρ (γ x) (γ y) = ρ x y + k γ x - k γ y) :
    ∑ e, ρ (D.corner e) (D.corner (T.next e)) = -∑ p ∈ s, k (T.loop p) p := by
  let d (e : Fin T.size) := ρ (D.corner e) (D.corner (T.next e)) - k (D.pairing e) (D.corner (T.next (T.rev e)))
  have cancel (e : Fin T.size) : d (T.rev e) = -d e := by
    have moved := change _ (D.pairing_mem e) (D.corner (T.rev e)) (D.corner (T.next (T.rev e)))
    have back := hk.inv (D.pairing_mem e) (D.corner (T.rev e))
    rw [D.pairing_corner_rev] at moved back
    rw [D.pairing_corner_next, odd] at moved
    simp only [d, T.rev_rev, D.isCocycle e]
    omega
  have := Equiv.sum_comp T.rev d
  simp only [cancel, sum_neg_distrib] at this
  have zero : ∑ e, d e = 0 := by omega
  rw [sum_sub_distrib, sub_eq_zero] at zero
  rw [zero, ← hs.sum_edgesAt, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ => hk.sum_edgesAt D p

end Triangulation.IsCharge

/-- The peripheral loops add up to zero in homology. -/
theorem Triangulation.IsTransversal.sum_loop_eq_zero (hs : T.IsTransversal s) {χ : Perm Cusp → ℤ}
    (mul : ∀ γ ∈ T.deck, ∀ δ ∈ T.deck, χ (γ * δ) = χ γ + χ δ) : ∑ p ∈ s, χ (T.loop p) = 0 := by
  obtain ⟨D, -⟩ := T.exists_isPolygon
  have hk : T.IsCharge fun γ _ => χ γ := fun γ hγ δ hδ _ => mul γ hγ δ hδ
  simpa using (hk.stokes D hs (ρ := fun _ _ => 0) (by simp) (by simp)).symm

/-- Counting the crossings with an edge tells the loops at its two ends from all others. -/
theorem Triangulation.exists_count_crossings (T : Triangulation) (h : Farey x y) : ∃ χ : Perm Cusp → ℤ,
    (∀ γ ∈ T.deck, ∀ δ ∈ T.deck, χ (γ * δ) = χ γ + χ δ) ∧ ∀ p, χ (T.loop p) =
      (if T.puncture p = T.puncture y then 1 else 0) - if T.puncture p = T.puncture x then 1 else 0 := by
  obtain ⟨e, h⟩ : ∃ e, T.Over x y e := ⟨_, T.over_under h⟩
  obtain ⟨c, eq⟩ : ∃ c : Fin T.size → ℤ, c = fun a => (if a = e then 1 else 0) - if a = T.rev e then 1 else 0 :=
    ⟨_, rfl⟩
  have hc : T.IsCocycle fun a => Multiplicative.ofAdd (c a) := fun a => by
    have : T.rev a = e ↔ a = T.rev e := by rw [← T.rev.injective.eq_iff, T.rev_rev]
    exact congrArg Multiplicative.ofAdd (by simp [eq, this] : c (T.rev a) = -c a)
  refine ⟨fun γ => (T.holonomy (fun a => Multiplicative.ofAdd (c a)) γ).toAdd,
    fun γ hγ δ hδ => congrArg Multiplicative.toAdd (hc.holonomy_mul hγ hδ), fun p => ?_⟩
  refine (hc.toAdd_holonomy_loop p).trans ?_
  simp [eq, sum_sub_distrib, h.mem_edgesAt_iff, h.rev.mem_edgesAt_iff]

/-! ## The Euler class -/

/-- The direction of a chord, on the circle cut open at `∞`. -/
def ascent (x y : Cusp) : ℤ := if x < y then 1 else if y < x then -1 else 0

theorem ascent_swap (x y : Cusp) : ascent y x = -ascent x y := by
  obtain h | rfl | h := lt_trichotomy x y <;> simp [ascent, *, not_lt_of_gt]

open Classical in
/-- The directions of the sides of a triangle add up to its orientation. -/
theorem sum_ascent (x y z : Cusp) :
    ascent x y + ascent y z + ascent z x = if Ccw x y z then 1 else if Ccw y x z then -1 else 0 := by
  simp only [ascent, ccw_def]
  grind (splits := 30)

/-- A map of the circle, with a choice of charges. This amounts to lifting the map to the universal cover of the circle,
and such pairs form a central extension by `ℤ`. -/
@[ext] private structure Unrolled where
  map : Perm Cusp
  charge : Cusp → ℤ
  change : ∀ x y, ascent (map x) (map y) = ascent x y + charge x - charge y

private instance : Group Unrolled where
  mul f g := ⟨f.map * g.map, fun x => f.charge (g.map x) + g.charge x, fun x y => by
    simp only [Perm.mul_apply, f.change, g.change]; omega⟩
  one := ⟨1, fun _ => 0, by simp⟩
  inv f := ⟨f.map⁻¹, fun x => -f.charge (f.map⁻¹ x), fun x y => by
    have := f.change (f.map⁻¹ x) (f.map⁻¹ y)
    simp only [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
    omega⟩
  mul_assoc _ _ _ := Unrolled.ext (mul_assoc ..) (funext fun _ => add_assoc ..)
  one_mul _ := Unrolled.ext (one_mul _) (funext fun _ => zero_add _)
  mul_one _ := Unrolled.ext (mul_one _) (funext fun _ => add_zero _)
  inv_mul_cancel f := Unrolled.ext (inv_mul_cancel _) (funext fun x =>
    show -f.charge (f.map⁻¹ (f.map x)) + f.charge x = 0 by simp)

/-- The action of the deck group lifts to the universal cover of the circle. -/
theorem Triangulation.exists_isCharge_ascent (T : Triangulation) :
    ∃ k, T.IsCharge k ∧ ∀ γ ∈ T.deck, ∀ x y, ascent (γ x) (γ y) = ascent x y + k γ x - k γ y := by
  classical
  obtain ⟨g, hg⟩ := T.exists_hom_lift T.deck.subtype (MonoidHom.mk' Unrolled.map fun _ _ => rfl) fun γ =>
    ⟨⟨γ.1, fun x => ascent (γ.1 x) (γ.1 ⊤) - ascent x ⊤, fun x y => by
      have := sum_ascent (γ.1 x) (γ.1 y) (γ.1 ⊤)
      simp only [ccw_apply_iff γ.2] at this
      rw [← sum_ascent, ascent_swap x ⊤, ascent_swap (γ.1 x) (γ.1 ⊤)] at this
      omega⟩, rfl⟩
  replace hg : ∀ γ, (g γ).map = γ.1 := hg
  refine ⟨fun γ x => if h : γ ∈ T.deck then (g ⟨γ, h⟩).charge x else 0, fun γ hγ δ hδ x => ?_, fun γ hγ x y => ?_⟩
  · have : (g ⟨γ * δ, mul_mem hγ hδ⟩).charge x = (g ⟨γ, hγ⟩).charge ((g ⟨δ, hδ⟩).map x) + (g ⟨δ, hδ⟩).charge x :=
      congrArg (·.charge x) (map_mul g ⟨γ, hγ⟩ ⟨δ, hδ⟩)
    simpa only [dite_eq_left hγ, dite_eq_left hδ, dite_eq_left (mul_mem hγ hδ), hg] using this
  · simpa only [dite_eq_left hγ, hg] using (g ⟨γ, hγ⟩).change x y

end MappingClasses
