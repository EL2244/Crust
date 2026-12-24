import AESIndependence.Angles.Cosine
import AESIndependence.Rounds.Mixes
import AESIndependence.Word.Field

/-!
# Möbius transformations

Key additions, scalings and the map `z ↦ 1 / z` of the projective line generate the group `PGL₂ = SL₂`. One relation
between these generators gives everything that we need about its representations, so we take the relation as a
definition. It then applies both to the projective line and to linear maps of a plane.
-/

noncomputable section
namespace AESIndependence.Word
open Finset
open scoped RealInnerProductSpace

/-- Elements of `G` that multiply like `z ↦ z + u`, `z ↦ c² z` and `z ↦ 1 / z` in characteristic two. -/
structure Moebius (F G : Type) [Field F] [Group G] where
  shift : F → G
  torus : Fˣ →* G
  flip : G
  shift_add : ∀ u v, shift (u + v) = shift u * shift v
  flip_mul_flip : flip * flip = 1
  torus_mul_shift : ∀ (c : Fˣ) u, torus c * shift u = shift (c * c * u) * torus c
  bruhat : ∀ c : Fˣ, flip * shift c * flip = shift (c : F)⁻¹ * flip * torus c * shift (c : F)⁻¹

namespace Moebius

variable {F G H E : Type} [Field F] [Group G] [Group H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (m : Moebius F G)

/-- The images under a homomorphism. -/
def map (φ : G →* H) : Moebius F H where
  shift u := φ (m.shift u)
  torus := φ.comp m.torus
  flip := φ m.flip
  shift_add u v := by rw [m.shift_add, map_mul]
  flip_mul_flip := by rw [← map_mul, m.flip_mul_flip, map_one]
  torus_mul_shift c u := by simpa using congrArg φ (m.torus_mul_shift c u)
  bruhat c := by simpa using congrArg φ (m.bruhat c)

@[simp] theorem shift_zero : m.shift 0 = 1 := by simpa using m.shift_add 0 0

@[simp] theorem flip_inv : m.flip⁻¹ = m.flip := inv_eq_of_mul_eq_one_right m.flip_mul_flip

@[simp] theorem flip_mul_flip_mul (g : G) : m.flip * (m.flip * g) = g := by rw [← mul_assoc, m.flip_mul_flip, one_mul]

theorem shift_neg (u : F) : m.shift (-u) = (m.shift u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← m.shift_add, neg_add_cancel, shift_zero])

/-! ## The group -/

/-- The subgroup `T` of the shifts. -/
def shifts : Subgroup G where
  carrier := Set.range m.shift
  one_mem' := ⟨0, m.shift_zero⟩
  mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨_, m.shift_add u v⟩
  inv_mem' := by rintro _ ⟨u, rfl⟩; exact ⟨_, m.shift_neg u⟩

theorem shift_mem_shifts (u : F) : m.shift u ∈ m.shifts := ⟨u, rfl⟩

/-- The group of all Möbius transformations. -/
def group : Subgroup G := Subgroup.closure (insert m.flip (Set.range m.shift))

theorem flip_mem : m.flip ∈ m.group := Subgroup.subset_closure (.inl rfl)

theorem shift_mem (u : F) : m.shift u ∈ m.group := Subgroup.subset_closure (.inr ⟨u, rfl⟩)

theorem torus_mem (c : Fˣ) : m.torus c ∈ m.group := by
  have := mul_mem (mul_mem m.flip_mem (m.shift_mem c)) m.flip_mem
  rwa [m.bruhat, Subgroup.mul_mem_cancel_right _ (m.shift_mem _),
    Subgroup.mul_mem_cancel_left _ (mul_mem (m.shift_mem _) m.flip_mem)] at this

theorem group_le {K : Subgroup G} (flip : m.flip ∈ K) (shift : ∀ u, m.shift u ∈ K) : m.group ≤ K :=
  (Subgroup.closure_le K).2 (by rintro _ (rfl | ⟨u, rfl⟩); exacts [flip, shift u])

/-- The shifts and their conjugates by the flip generate the group. -/
theorem sup_eq_group : m.shifts ⊔ after m.flip m.shifts = m.group := by
  refine le_antisymm (sup_le (by rintro _ ⟨u, rfl⟩; exact m.shift_mem u) fun g hg => ?_) ?_
  · obtain ⟨u, hu⟩ := mem_after.1 hg
    simpa [hu, mul_assoc, m.flip_mul_flip] using mul_mem (mul_mem m.flip_mem (m.shift_mem u)) m.flip_mem
  have shift (u : F) : m.shift u ∈ m.shifts ⊔ after m.flip m.shifts := Subgroup.mem_sup_left ⟨u, rfl⟩
  have opposite : m.flip * m.shift ((1 : Fˣ) : F) * m.flip ∈ m.shifts ⊔ after m.flip m.shifts :=
    Subgroup.mem_sup_right (mem_after.2 ⟨1, by simp [mul_assoc, m.flip_mul_flip]⟩)
  rw [m.bruhat, map_one, mul_one, Subgroup.mul_mem_cancel_right _ (shift _),
    Subgroup.mul_mem_cancel_left _ (shift _)] at opposite
  exact m.group_le opposite shift

/-- A scaling and a shift, and then possibly the flip and another shift. -/
def normalForm : Option F × F × Fˣ → G
  | (none, u, c) => m.shift u * m.torus c
  | (some v, u, c) => m.shift v * (m.flip * (m.shift u * m.torus c))

/-- The Bruhat decomposition. -/
theorem exists_normalForm {g : G} (hg : g ∈ m.group) : ∃ p, m.normalForm p = g := by
  let Keeps (g : G) := ∀ p, ∃ p', m.normalForm p' = g * m.normalForm p
  have shift (w : F) : Keeps (m.shift w)
    | (none, u, c) => ⟨(none, w + u, c), by simp [normalForm, m.shift_add, mul_assoc]⟩
    | (some v, u, c) => ⟨(some (w + v), u, c), by simp [normalForm, m.shift_add, mul_assoc]⟩
  have flip : Keeps m.flip := by
    rintro ⟨_ | v, u, c⟩
    · exact ⟨(some 0, u, c), by simp [normalForm]⟩
    by_cases hv : v = 0
    · exact ⟨(none, u, c), by simp [normalForm, hv]⟩
    obtain ⟨v, rfl⟩ : ∃ w : Fˣ, (w : F) = v := ⟨Units.mk0 v hv, rfl⟩
    refine ⟨(some (v : F)⁻¹, v * v * ((v : F)⁻¹ + u), v * c), ?_⟩
    rw [normalForm, normalForm, map_mul, ← mul_assoc _ (m.torus v), ← m.torus_mul_shift, m.shift_add]
    simp only [← mul_assoc, m.bruhat]
  have mul {g h : G} (hg : Keeps g) (hh : Keeps h) : Keeps (g * h) := fun p => by
    obtain ⟨p', hp'⟩ := hh p
    rw [mul_assoc, ← hp']; exact hg p'
  have keeps : Keeps g ∧ Keeps g⁻¹ := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain rfl | ⟨u, rfl⟩ := hg
      exacts [⟨flip, m.flip_inv.symm ▸ flip⟩, ⟨shift u, m.shift_neg u ▸ shift _⟩]
    | one => simpa using shift 0
    | mul g h _ _ hg hh => exact ⟨mul hg.1 hh.1, mul_inv_rev g h ▸ mul hh.2 hg.2⟩
    | inv g _ hg => exact ⟨hg.2, (inv_inv g).symm ▸ hg.1⟩
  obtain ⟨p, hp⟩ := keeps.1 (none, 0, 1)
  exact ⟨p, hp.trans (by simp [normalForm])⟩

/-! ## Its representations -/

variable [Fintype F] (ρ : OrthRep G E) {f w : E}

/-- The sum of the `q + 1` images of a vector that shifts and scalings fix, one for each point of the line. -/
def spread (f : E) : E := f + ∑ u, ρ (m.shift u) (ρ m.flip f)

variable {ρ}

theorem fixed_spread (hT : ρ.Fixed m.shifts f) (hD : ∀ c, ρ (m.torus c) f = f) : ρ.Fixed m.group (m.spread ρ f) := by
  classical
  refine OrthRep.fixed_iff_le.2 (m.group_le (show ρ _ _ = _ from ?_) fun v => show ρ _ _ = _ from ?_)
  · have permuted : ∑ c : Fˣ, ρ m.flip (ρ (m.shift c) (ρ m.flip f)) = ∑ c : Fˣ, ρ (m.shift c) (ρ m.flip f) :=
      Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun c => by
        simpa [ρ.mul_apply, hT _ (m.shift_mem_shifts _), hD] using congrArg (ρ · f) (m.bruhat c)
    rw [spread, sum_eq_add_sum_units, map_add, map_add, map_sum, permuted, shift_zero, ρ.one_apply, ← ρ.mul_apply,
      m.flip_mul_flip, ρ.one_apply, add_left_comm]
  · rw [spread, map_add, map_sum, hT _ (m.shift_mem_shifts v)]
    exact congrArg _ (Fintype.sum_equiv (Equiv.addLeft v) _ _ fun u => by simp [m.shift_add, ρ.mul_apply])

variable [Finite G]

theorem inner_spread (hw : ρ.Fixed m.shifts w) (f : E) :
    ⟪m.spread ρ f, w⟫ = ⟪f, w⟫ + Fintype.card F * ⟪ρ m.flip f, w⟫ := by
  simp [spread, inner_add_left, sum_inner, hw.inner_map (m.shift_mem_shifts _)]

theorem avg_shifts (f : E) : ρ.avg m.shifts f = (Fintype.card F : ℝ)⁻¹ • ∑ u, ρ (m.shift u) f := by
  refine ρ.avg_eq_mean m.shift m.shift_mem_shifts ?_
  rintro _ ⟨v, rfl⟩
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.addLeft v) _ _ fun u => by simp [m.shift_add, ρ.mul_apply]

/-- **Lemma 10.1(a).** Between two keys, the flip multiplies by `1 / √q` whatever the whole group averages to zero. -/
theorem norm_avg_flip_le (hT : ρ.Fixed m.shifts f) (hG : ρ.avg m.group f = 0) :
    ‖ρ.avg m.shifts (ρ m.flip f)‖ ≤ (√(Fintype.card F : ℝ))⁻¹ * ‖f‖ := by
  classical
  have q := cast_card_pos (F := F)
  let g := ∑ c, ρ (m.torus c) f
  have gD (d : Fˣ) : ρ (m.torus d) g = g := by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft d) _ _ fun c => by simp [ρ.mul_apply]
  have gT : ρ.Fixed m.shifts g := by
    rintro _ ⟨u, rfl⟩
    refine (map_sum _ _ _).trans (sum_congr rfl fun c _ => ?_)
    obtain ⟨v, rfl⟩ : ∃ v, c * c * v = u := ⟨_, mul_inv_cancel_left₀ (mul_ne_zero c.ne_zero c.ne_zero) u⟩
    rw [← ρ.mul_apply, ← m.torus_mul_shift, ρ.mul_apply, hT _ (m.shift_mem_shifts v)]
  -- By the relation, `(P ι P)² = P / q + (1 - 1 / q) P ι Δ P`.
  have square : Fintype.card F * ‖ρ.avg m.shifts (ρ m.flip f)‖ ^ 2 = ‖f‖ ^ 2 + ⟪ρ m.flip g, f⟫ := by
    have term (c : Fˣ) : ⟪ρ (m.shift c) (ρ m.flip f), ρ m.flip f⟫ = ⟪ρ m.flip (ρ (m.torus c) f), f⟫ := by
      simpa [ρ.mul_apply, hT _ (m.shift_mem_shifts _), hT.inner_map (m.shift_mem_shifts _), ρ.inner_map_right]
        using congrArg (⟪ρ · f, f⟫) (m.bruhat c)
    rw [← (ρ.isProjection _).inner_self, real_inner_comm, avg_shifts, real_inner_smul_left,
      mul_inv_cancel_left₀ q.ne', sum_inner, sum_eq_add_sum_units]
    simp [term, g, sum_inner]
  -- The last term is not positive, since `f` is orthogonal to the spread of `g`.
  have orthogonal : ⟪g, f⟫ + Fintype.card F * ⟪ρ m.flip g, f⟫ = 0 := by
    rw [← m.inner_spread hT, real_inner_comm]
    exact ρ.avg_eq_zero_iff.1 hG _ (m.fixed_spread gT gD)
  have positive : 0 ≤ ⟪g, f⟫ := by
    have := (sq_nonneg _).trans_eq ((ρ.isProjection m.torus.range).inner_self f).symm
    rw [ρ.avg_range, real_inner_smul_right, real_inner_comm] at this
    exact nonneg_of_mul_nonneg_right this (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt q.le, le_inv_mul_iff₀ q, square]
  nlinarith

/-- **Lemma 10.1(a).** The cosine between the shifts and their conjugates by the flip is at most `1 / √q`. -/
theorem cosLE :
    CosLE (m.shifts ⊔ after m.flip m.shifts) m.shifts (after m.flip m.shifts) (√(Fintype.card F : ℝ))⁻¹ := by
  refine ⟨le_sup_left, le_sup_right, by positivity, fun ρ f g hf hg hG => ?_⟩
  have flipped : ρ.Fixed m.shifts (ρ m.flip g) := ρ.avg_eq_self_iff.1 (by rw [← ρ.map_avg_after, hg.avg_eq])
  rw [← ρ.inner_map_map m.flip, ← flipped.inner_avg, ← mul_assoc, ← ρ.norm_map m.flip g]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (m.norm_avg_flip_le hf (m.sup_eq_group ▸ hG)) (norm_nonneg _))

end Moebius
end AESIndependence.Word
