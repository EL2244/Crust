import Tanner.Twists.Group

/-!
# Leading parts, commutators and the determinant (Appendix B.2)

An element of `1 + ℛₗ` has a leading part, made of its three entries of height `l`. Products add the leading parts, and
commutators take their Lie bracket. If `3` divides `l`, the three entries add up to a coefficient of the determinant.
-/

noncomputable section

namespace Tanner.Twists
open Finset Periodic
open scoped commutatorElement

variable {F : Type} [Field F] {m l l' : ℕ}

/-- The lowest entries of a product are the products of the lowest entries. -/
theorem Periodic.VanishesBelow.entry_mul_eq {x y : Periodic F m} (hx : x.VanishesBelow l) (hy : y.VanishesBelow l')
    (hm : l + l' ≤ m) (a : ZMod 3) : (x * y).entry a (l + l') = x.entry a l * y.entry (a + l) l' := by
  rw [entry_mul hm, sum_eq_single_of_mem l (mem_range.2 (by omega)), Nat.add_sub_cancel_left]
  intro i hi ne
  have := mem_range.1 hi
  obtain low | high := Nat.lt_or_ge i l
  · rw [hx a i low, zero_mul]
  · rw [hy _ (l + l' - i) (by omega), mul_zero]

/-! ## Leading parts -/

/-- `g` lies in `1 + ℛₗ`, and its entry `(a, a + l)` is `v a`. -/
structure HasLeadingPart (g : (Periodic F m)ˣ) (l : ℕ) (v : ZMod 3 → F) : Prop where
  below : (g.val - 1).VanishesBelow l
  entry_eq : ∀ a, (g.val - 1).entry a l = v a

variable {g h : (Periodic F m)ˣ} {v w : ZMod 3 → F}

theorem hasLeadingPart_zero_iff : HasLeadingPart g l 0 ↔ g ∈ level F m (l + 1) :=
  ⟨fun hg a n hn => (Nat.lt_succ_iff_lt_or_eq.1 hn).elim (hg.below a n) fun e => e ▸ hg.entry_eq a,
    fun hg => ⟨(mem_level.1 hg).mono l.le_succ, fun a => hg a l l.lt_succ_self⟩⟩

theorem hasLeadingPart_u (hm : 1 ≤ m) (a : ZMod 3) (x : F) : HasLeadingPart (u m (a + 1) x).1 1 (Pi.single a x) := by
  have : (u m (a + 1) x).1.val - 1 = single m a 1 x := by
    rw [show (u m (a + 1) x).1.val = _ from mat_u (a + 1) x, add_sub_cancel_left, add_sub_cancel_right]
  exact ⟨this ▸ vanishesBelow_single x, fun b => by simp [this, entry_single hm, Pi.single_apply]⟩

/-- The leading part of a product is the sum of the leading parts. -/
theorem HasLeadingPart.mul (hg : HasLeadingPart g l v) (hh : HasLeadingPart h l w) (hl : 1 ≤ l) :
    HasLeadingPart (g * h) l (v + w) := by
  refine ⟨(level F m l).mul_mem hg.below hh.below, fun a => ?_⟩
  have expand : (g * h).val - 1 = (g.val - 1) + (h.val - 1) + (g.val - 1) * (h.val - 1) := by
    noncomm_ring [Units.val_mul]
  rw [expand, entry_add, entry_add, hg.entry_eq, hh.entry_eq, hg.below.mul hh.below a l (by omega), add_zero,
    Pi.add_apply]

/-- Two elements with the same leading part differ by an element of the next level. -/
theorem HasLeadingPart.inv_mul_mem (hg : HasLeadingPart g l v) (hh : HasLeadingPart h l v) (hl : 1 ≤ l) :
    g⁻¹ * h ∈ level F m (l + 1) := by
  have below := mem_level.1 ((level F m l).mul_mem ((level F m l).inv_mem hg.below) hh.below)
  refine hasLeadingPart_zero_iff.1 ⟨below, fun a => ?_⟩
  have := (hg.mul ⟨below, fun _ => rfl⟩ hl).entry_eq a
  rw [mul_inv_cancel_left, hh.entry_eq] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

/-- The commutator of `1 + X` and `1 + Y` is `1 + (X Y - Y X) (1 + X)⁻¹ (1 + Y)⁻¹`. -/
theorem commutator_sub_one {R : Type} [Ring R] (g h : Rˣ) :
    (⁅g, h⁆ : Rˣ).val - 1 = ((g.val - 1) * (h.val - 1) - (h.val - 1) * (g.val - 1)) * (g⁻¹ * h⁻¹).val := by
  have : (g.val - 1) * (h.val - 1) - (h.val - 1) * (g.val - 1) = g.val * h.val - h.val * g.val := by
    noncomm_ring
  rw [this]
  simp [commutatorElement_def, sub_mul, mul_assoc]

theorem Periodic.VanishesBelow.bracket {x y : Periodic F m} (hx : x.VanishesBelow l) (hy : y.VanishesBelow l') :
    (x * y - y * x).VanishesBelow (l + l') :=
  (hx.mul hy).sub ((hy.mul hx).mono (by omega))

theorem commutator_mem_level (hg : g ∈ level F m l) (hh : h ∈ level F m l') : ⁅g, h⁆ ∈ level F m (l + l') := by
  rw [mem_level, commutator_sub_one]
  exact ((mem_level.1 hg).bracket hh).mul_right _

/-- The leading part of a commutator is the Lie bracket of the leading parts. -/
theorem HasLeadingPart.commutator (hg : HasLeadingPart g l v) (hh : HasLeadingPart h l' w) (hl : 1 ≤ l) (hl' : 1 ≤ l')
    (hm : l + l' ≤ m) : HasLeadingPart ⁅g, h⁆ (l + l') fun a => v a * w (a + l) - w a * v (a + l') := by
  refine ⟨commutator_mem_level hg.below hh.below, fun a => ?_⟩
  have diagonal : ∀ b, (g⁻¹ * h⁻¹).val.entry b 0 = 1 := fun b => by
    have := (level F m 1).mul_mem ((level F m 1).inv_mem (hg.below.mono hl)) ((level F m 1).inv_mem (hh.below.mono hl'))
    simpa only [entry_sub, entry_one, ite_true, sub_eq_zero] using mem_level.1 this b 0 Nat.one_pos
  have lowest := (hg.below.bracket hh.below).entry_mul_eq (g⁻¹ * h⁻¹).val.vanishesBelow_zero hm a
  rw [Nat.add_zero] at lowest
  rw [commutator_sub_one, lowest, diagonal, mul_one, entry_sub, hg.below.entry_mul_eq hh.below hm, Nat.add_comm l l',
    hh.below.entry_mul_eq hg.below (by omega)]
  simp only [hg.entry_eq, hh.entry_eq]

/-! ## The determinant -/

/-- The determinant of a periodic matrix. -/
def Periodic.det : Periodic F m →* Truncated F m := Matrix.detMonoidHom.comp toMatrix.toMonoidHom

theorem det_mat_u (i : ZMod 3) (x : F) : det (mat (u m i x)) = 1 := by
  have zero : ∀ a b, ¬(a = i - 1 ∧ b = a + 1) → toMatrix (single m (i - 1) 1 x) a b = 0 := fun a b h =>
    Truncated.ext fun n hn => by
      rw [coeff_toMatrix, entry_single hn, map_zero]
      split_ifs with column row
      exacts [(h ⟨row.1, by simpa [row.2] using column⟩).elim, rfl, rfl]
  show (toMatrix (mat (u m i x))).det = 1
  rw [mat_u, map_add, map_one]
  generalize toMatrix (single m (i - 1) 1 x) = y at zero
  rw [show y = .single (i - 1) i (y (i - 1) i) by ext a b; grind [Matrix.single_apply]]
  exact Matrix.det_transvection_of_ne _ _ (by simp) _

/-- The elements of `G` have determinant `1`. -/
theorem det_mat (g : group F m) : det (mat g) = 1 := by
  induction g using group_induction with
  | one => rw [map_one, map_one]
  | step g i x ih => rw [map_mul, map_mul, ih, det_mat_u, one_mul]

/-- The paper's `𝔤ₗ`: the three entries add up to zero if `3` divides `l`. -/
def Traceless (l : ℕ) (v : ZMod 3 → F) : Prop := (l : ZMod 3) = 0 → ∑ a, v a = 0

/-- The leading part of an element of determinant `1` is traceless. -/
theorem HasLeadingPart.traceless (hg : HasLeadingPart g l v) (hl : 1 ≤ l) (hdet : det g.val = 1) : Traceless l v := by
  intro three
  have divisible : ∀ a b, ∃ c, toMatrix (g.val - 1) a b = Truncated.z ^ l * c := fun a b =>
    Truncated.z_pow_dvd_iff.2 fun n hn => by rw [coeff_toMatrix, hg.below a n hn, ite_self]
  choose c hc using divisible
  have split : toMatrix g.val = 1 + (Truncated.z ^ l : Truncated F m) • .of c := by
    rw [← sub_eq_iff_eq_add', ← map_one toMatrix, ← map_sub]
    exact Matrix.ext hc
  -- The determinant is 1 plus the trace, up to terms of twice the height.
  have higher : Truncated.z ^ (l * 2) ∣ det g.val - (1 + ∑ a, toMatrix (g.val - 1) a a) := by
    have trace : ∑ a, toMatrix (g.val - 1) a a = (Matrix.of c).trace * Truncated.z ^ l := by
      simp only [hc, ← mul_sum]
      exact mul_comm ..
    rw [show det g.val = (toMatrix g.val).det from rfl, split, Matrix.det_one_add_smul, trace, add_sub_cancel_left,
      pow_mul]
    exact dvd_mul_left ..
  have := Truncated.z_pow_dvd_iff.1 higher l (by omega)
  rw [hdet, sub_add_cancel_left, map_neg, neg_eq_zero, map_sum] at this
  simpa only [coeff_toMatrix, three, add_zero, ite_true, hg.entry_eq] using this

end Tanner.Twists
