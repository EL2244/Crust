import MappingClasses.Leaf.Basins
import MappingClasses.Leaf.Wide

/-!
# Consecutive images of a return

This is the counting argument behind `Axis`. Let `u₀, u₁, u₂, u₃` be consecutive images of a crossing under `g`, whose
arcs move up, and let all four be closest returns of an arc `r` that moves up too. At `u₁`, the arc `r` also crosses a
lift of the arc of `u₀`. We show that the upper end of this lift, its *far end*, does not move up. So it lies beyond the
attracting leaf, and all later iterates of `r` cross that lift as well. The proof compares the numbers of crossings on
the stretches of `r` from `u₁` to `u₂` and from `u₂` to `u₃`.
-/

noncomputable section

namespace MappingClasses.Leaf

open Equiv

variable {T : Triangulation} {p r s t x y : Cusp} {g u v u₁ u₂ u₃ : Perm Cusp}

/-- The rising crossings of `r` with `t` whose arcs lie from `x` to `y`. -/
def stretch (T : Triangulation) (p r t x y : Cusp) : Set (Perm Cusp) :=
  {z | z ∈ T.deck ∧ Rises p r t z ∧ ¬ Ccw p (z p) x ∧ ¬ Ccw p y (z p)}

theorem finite_stretch : (stretch T p r t x y).Finite := (finite_meets T p r t).subset fun _ h => h.2.1.mem h.1

/-- The lifts of `t` that cross `r` are nested. -/
theorem nested (hr : T.IsArc (p, r)) (ht : T.IsArc (p, t)) (du : u ∈ T.deck) (dv : v ∈ T.deck) (hu : Rises p r t u)
    (hv : Rises p r t v) (le : ¬ Ccw p (v p) (u p)) : ¬ Ccw p (u t) (v t) := by
  by_cases same : u p = v p
  · rw [eq_of_mem_meets hr (hu.mem du) (hv.mem dv) same]
    exact not_ccw_self_right
  have apart : ¬ Linked (u p) (u t) (v p) (v t) := (ht.apart.congr ⟨u, du, rfl, rfl⟩ ⟨v, dv, rfl, rfl⟩ :
    T.Apart (u p, u t) (v p, v t)).not_linked
  by_picture [hu, hv, le, same, apart]

/-- Move `r` by the step from `u₂` to `u₃`. If this lift of `r` begins above the one that belongs to the previous step,
then it runs beside the stretch from `u₂` to `u₃`. So the stretch from `u₁` to `u₂` properly contains a copy of that
stretch. -/
theorem ncard_stretch_lt (hr : T.IsArc (p, r)) (ht : T.IsArc (p, t)) (simple : T.IsArc (p, u₁ p)) (d₁ : u₁ ∈ T.deck)
    (d₂ : u₂ ∈ T.deck) (d₃ : u₃ ∈ T.deck) (h₁ : Rises p r t u₁) (h₂ : Rises p r t u₂) (h₃ : Rises p r t u₃)
    (i₁₂ : Ccw p (u₁⁻¹ p) (u₂⁻¹ p)) (i₂₃ : Ccw p (u₂⁻¹ p) (u₃⁻¹ p)) (h₁₂ : Ccw p (u₁ p) (u₂ p))
    (h₂₃ : Ccw p (u₂ p) (u₃ p)) (early : Ccw p (u₂ (u₁⁻¹ p)) (u₃ (u₂⁻¹ p))) :
    (stretch T p r t (u₂ p) (u₃ p)).ncard < (stretch T p r t (u₁ p) (u₂ p)).ncard := by
  obtain ⟨w, dw, rfl⟩ : ∃ w ∈ T.deck, u₃ = w * u₂ := ⟨u₃ * u₂⁻¹, mul_mem d₃ (inv_mem d₂), by simp⟩
  rw [show (w * u₂) (u₂⁻¹ p) = w p by simp] at early
  obtain ⟨p₁, p₂⟩ := (rises_iff d₂).1 h₂
  have beyond : Ccw p (u₂ t) (u₂ (u₁⁻¹ p)) := by
    simpa using (IsLift.of_mem d₂).ccw (by by_picture [((rises_iff d₁).1 h₁).2, i₁₂] : Ccw (u₂⁻¹ p) t (u₁⁻¹ p))
  have w₁ : Ccw p (w (u₂ p)) (w r) := by
    simpa using (IsLift.of_mem d₃).ccw ((p₁.trans p₂).trans i₂₃).rotate.rotate
  have w₂ : Ccw p (w r) ((w * u₂) t) := by
    simpa using (IsLift.of_mem d₃).ccw (by by_picture [p₁, p₂.trans i₂₃] : Ccw ((w * u₂)⁻¹ p) (u₂⁻¹ r) t)
  -- The deck transformation `w⁻¹` keeps the order of this stretch, and takes its crossings to crossings.
  have last := beyond.trans early
  have turn {x y : Cusp} (hx : Ccw p x (w p)) (hy : Ccw p y (w p)) : Ccw p (w⁻¹ x) (w⁻¹ y) ↔ Ccw p x y := by
    have : Ccw p (w⁻¹ x) (w⁻¹ y) ↔ Ccw (w p) x y := by simpa using (IsLift.of_mem (inv_mem dw)).ccw_iff (x := w p)
    rw [this]
    by_picture [hx, hy]
  have low {z : Perm Cusp} (hz : Rises p r t z) : Ccw p (z p) (w p) := (hz.1.trans h₂.2).trans last
  have copy {z : Perm Cusp} (hz : z ∈ stretch T p r t (u₂ p) (w (u₂ p))) : Rises p r t (w⁻¹ * z) := by
    obtain ⟨dz, hz, z₂, z₃⟩ := hz
    have e₁ : Ccw p (z p) (w r) := by by_picture [w₁, z₃, hz.1.ne₁₂]
    have e₂ : Ccw p (w r) (z t) := by by_picture [w₂, nested hr ht dz d₃ hz h₃ z₃, hz.2.ne₁₃]
    have e₃ : Ccw p (z t) (w p) := by by_picture [last, nested hr ht d₂ dz h₂ hz z₂, hz.2.ne₁₃]
    exact ⟨by simpa using (turn (low hz) (e₂.trans e₃)).2 e₁, by simpa using (turn (e₂.trans e₃) e₃).2 e₂⟩
  -- Even the copy of `u₂` comes after `u₁`, since it is closer and `u₁` is a closest return.
  have d₀ := mul_mem (inv_mem dw) d₂
  have h₀ := copy ⟨d₂, h₂, not_ccw_self_right, h₂₃.asymm⟩
  have closer : Ccw p (u₁⁻¹ p) ((w⁻¹ * u₂)⁻¹ p) := by
    simpa using (IsLift.of_mem (inv_mem d₂)).ccw
      (by by_picture [(h₂.1.trans h₂.2).trans beyond, early] : Ccw (u₂ p) (u₂ (u₁⁻¹ p)) (w p))
  have start : Ccw p (u₁ p) (w⁻¹ (u₂ p)) := by
    obtain h | h | h := ccw_trichotomy h₁.1.ne₁₂.symm h₀.1.ne₁₂.symm
    · exact h
    · exact absurd (by rw [eq_of_mem_meets hr (h₁.mem d₁) (h₀.mem d₀) h]) closer.ne₂₃
    · exact absurd (h₀.ccw_inv h₁ d₀ d₁ ht simple h) closer.asymm
  have after {z : Perm Cusp} (hz : z ∈ stretch T p r t (u₂ p) (w (u₂ p))) : Ccw p (u₁ p) (w⁻¹ (z p)) := by
    have ne : p ≠ w⁻¹ (z p) := (copy hz).1.ne₁₂
    by_picture [start, mt (turn (low hz.2.1) (low h₂)).1 hz.2.2.1, ne]
  refine lt_of_le_of_lt (Set.ncard_le_ncard_of_injOn (t := stretch T p r t (u₁ p) (u₂ p) \ {u₁}) (w⁻¹ * ·)
    (fun z hz => ?_) (mul_right_injective _).injOn finite_stretch.sdiff)
    (Set.ncard_sdiff_singleton_lt_of_mem ⟨d₁, h₁, not_ccw_self_right, h₁₂.asymm⟩ finite_stretch)
  exact ⟨⟨mul_mem (inv_mem dw) hz.1, copy hz, (after hz).asymm,
      by simpa using mt (turn (low h₃) (low hz.2.1)).1 hz.2.2.2⟩,
    fun (e : w⁻¹ * z = u₁) => (after hz).ne₂₃ (e ▸ rfl)⟩

/-- **The far end does not move up.** Otherwise the second stretch would be shorter than the first, which `g` maps into
it. -/
theorem far_end_not_up (hg : Fixes T p g) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) (du : u ∈ T.deck)
    (hu : T.IsArc (p, u p)) (up : Ccw p r (g r)) (up' : Ccw p (u p) (g (u p)))
    (h : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → Rises p r s (shift g k u)) :
    ¬ Ccw p (shift g 1 u (u⁻¹ p)) (g (shift g 1 u (u⁻¹ p))) := by
  intro early
  have d := hg.shift_mem du
  have lt (i j : ℤ) (hij : i < j := by omega) : Ccw p (shift g i u p) (shift g j u p) := by
    rwa [hg.shift_base, hg.shift_base, hg.ccw_zpow_iff up']
  have inv_lt (i j : ℤ) (hij : 0 ≤ i ∧ i < j ∧ j ≤ 3 := by omega) : Ccw p ((shift g i u)⁻¹ p) ((shift g j u)⁻¹ p) :=
    (h i (by omega) (by omega)).ccw_inv (h j (by omega) (by omega)) (d i) (d j) hs
      (hg.shift_base ▸ (hg.zpow j).isArc hu) (lt i j)
  -- The later images also cross the shorter transversal `u⁻¹ p`.
  have l (k : ℤ) (hk : 0 < k ∧ k ≤ 3 := by omega) : Rises p r (u⁻¹ p) (shift g k u) :=
    (h k hk.1.le hk.2).mono (d k) (h k hk.1.le hk.2).1 not_ccw_self_right
      ((rises_iff du).1 (shift_zero (g := g) (u := u) ▸ h 0 le_rfl (by omega))).2.asymm
      (by simpa only [shift_zero] using inv_lt 0 k)
  have far (k : ℤ) : (g ^ k) (shift g 1 u (u⁻¹ p)) = shift g (k + 1) u ((shift g k u)⁻¹ p) := by
    rw [hg.shift_inv_base, ← shift_shift, shift_apply]
  refine (ncard_stretch_lt hr (hu.inv du) (hg.shift_base ▸ (hg.zpow 1).isArc hu) (d 1) (d 2) (d 3) (l 1) (l 2) (l 3)
    (inv_lt 1 2) (inv_lt 2 3) (lt 1 2) (lt 2 3) ?_).not_ge
    (Set.ncard_le_ncard_of_injOn (shift g 1) ?_ (fun _ _ _ _ e => by simpa [shift] using e) finite_stretch)
  · have := (hg.ccw_zpow_iff early).2 (show (1 : ℤ) < 2 by omega)
    rwa [far, far] at this
  rintro z ⟨dz, hz, z₁, z₂⟩
  simp only [← (hg.zpow 1).ccw_iff (x := z p), ← (hg.zpow 1).ccw_iff (y := z p), ← hg.shift_base, shift_shift,
    Int.reduceAdd] at z₁ z₂
  have dz' := hg.shift_mem dz 1
  have image := hg.rises_shift hz 1
  rw [← hg.shift_inv_base] at image
  have below : Ccw p (shift g 1 z p) r := by by_picture [(l 3).1, z₂, image.1.ne₁₂]
  exact ⟨dz', rises_of_mem_meets (meets_inv_subset hr ((l 1).mem (d 1))
    (Rises.mem ⟨below, up.trans (by simpa only [zpow_one] using image.2)⟩ dz')) below, z₁, z₂⟩

end MappingClasses.Leaf
