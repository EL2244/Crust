import BraidConjugacy.Circle.Chords

/-!
# First facts about crossings

Left multiplication by `g` turns the circle so that `g⁻¹` moves to the base point. It is increasing before `g⁻¹` and
from `g⁻¹` on. Most arguments consist of looking at a configuration of chords from several of its ends in this way.
-/

noncomputable section

namespace BraidConjugacy

open CircularGroup

variable {G : Type*} [Group G] [LinearOrder G] [CircularGroup G] {a b c d g r r' s s' u v x : G}

theorem cyc_mul_iff (g : G) : Cyc (g * a) (g * b) (g * c) ↔ Cyc a b c :=
  ⟨fun h => by simpa using cyc_mul g⁻¹ h, cyc_mul g⟩

theorem cross_mul_iff (g : G) : Cross (g * a) (g * b) (g * c) (g * d) ↔ Cross a b c d := by
  simp only [Cross, cyc_mul_iff]

theorem one_lt_of_ne (h : a ≠ 1) : 1 < a := (CircularGroup.one_le a).lt_of_ne' h

theorem one_lt_of_lt (h : a < b) : 1 < b := (CircularGroup.one_le a).trans_lt h

theorem cyc_one_iff : Cyc 1 a b ↔ 1 < a ∧ a < b := by
  simp [cyc_def, (CircularGroup.one_le b).not_gt]

theorem cross_one_iff : Cross 1 r a b ↔ 1 < a ∧ a < r ∧ r < b ∨ 1 < b ∧ b < r ∧ r < a := by
  simp only [Cross, cyc_one_iff]
  grind

theorem mul_lt_mul_of_inv_le (hg : g⁻¹ ≤ a) (h : a < b) : g * a < g * b := by
  rcases hg.eq_or_lt with rfl | hg
  · simpa using one_lt_of_ne fun e => h.ne (inv_eq_of_mul_eq_one_right e)
  · have := cyc_mul g (Or.inl ⟨hg, h⟩)
    rw [mul_inv_cancel, cyc_one_iff] at this
    exact this.2

theorem mul_lt_mul_of_lt_inv (h : a < b) (hg : b < g⁻¹) : g * a < g * b := by
  have := cyc_mul g (Or.inr (.inl ⟨h, hg⟩) : Cyc g⁻¹ a b)
  rw [mul_inv_cancel, cyc_one_iff] at this
  exact this.2

theorem mul_le_mul_of_inv_le (hg : g⁻¹ ≤ a) (h : a ≤ b) : g * a ≤ g * b := by
  rcases h.eq_or_lt with rfl | h
  exacts [le_rfl, (mul_lt_mul_of_inv_le hg h).le]

theorem mul_le_mul_of_lt_inv (h : a ≤ b) (hg : b < g⁻¹) : g * a ≤ g * b := by
  rcases h.eq_or_lt with rfl | h
  exacts [le_rfl, (mul_lt_mul_of_lt_inv h hg).le]

theorem one_lt_mul_of_ne (h : g⁻¹ ≠ a) : 1 < g * a := one_lt_of_ne fun e => h (inv_eq_of_mul_eq_one_right e)

/-! ## The two directions of a crossing -/

/-- A chord crosses the chord from `1` to `r` when it has one end on each side of `r`. -/
theorem mem_crossings : u ∈ crossings r s ↔ 1 < u ∧ u < r ∧ r < u * s ∨ 1 < u * s ∧ u * s < r ∧ r < u :=
  cross_one_iff

/-- At the crossing `u`, the loop `s` passes from the left of `r` to its right. -/
structure FromLeft (r s u : G) : Prop where
  one_lt : 1 < u
  lt : u < r
  lt_mul : r < u * s

/-- The same crossing, seen from the start of `s`. -/
theorem fromLeft_iff : FromLeft r s u ↔ 1 < u⁻¹ * r ∧ u⁻¹ * r < s ∧ s < u⁻¹ := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have := cyc_mul u⁻¹ (Or.inr (.inr ⟨h₁, h₂.trans h₃⟩) : Cyc u (u * s) 1)
    rw [inv_mul_cancel, cyc_one_iff] at this
    exact ⟨one_lt_mul_of_ne (by simpa using h₂.ne),
      by simpa using mul_lt_mul_of_inv_le (g := u⁻¹) (by simpa using h₂.le) h₃, by simpa using this.2⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨one_lt_of_ne (by simpa using (one_lt_of_lt h₃).ne'),
      by simpa using mul_lt_mul_of_lt_inv h₁ (h₂.trans h₃), by simpa using mul_lt_mul_of_lt_inv h₂ h₃⟩

theorem FromLeft.lt_inv (h : FromLeft r s u) : s < u⁻¹ := (fromLeft_iff.1 h).2.2

/-- If `s` passes `r` from the right, then `r` passes `s` from the left. -/
theorem mem_crossings_iff_fromLeft : u ∈ crossings r s ↔ FromLeft r s u ∨ FromLeft s r u⁻¹ := by
  rw [mem_crossings, fromLeft_iff (u := u⁻¹), inv_inv]
  exact or_congr_left ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem FromLeft.mem (h : FromLeft r s u) : u ∈ crossings r s := mem_crossings_iff_fromLeft.2 (.inl h)

/-- A crossing persists while `r` turns towards `u` and `s` turns towards `u⁻¹`. -/
theorem FromLeft.mono (h : FromLeft r s u) (h₁ : u < r') (h₂ : r' ≤ r) (h₃ : s ≤ s') (h₄ : s' < u⁻¹) :
    FromLeft r' s' u :=
  ⟨h.one_lt, h₁, (h₂.trans_lt h.lt_mul).trans_le (mul_le_mul_of_lt_inv h₃ h₄)⟩

/-- Exchanging the two loops reverses the loop of a crossing. -/
theorem inv_mem_crossings : u⁻¹ ∈ crossings s r ↔ u ∈ crossings r s := by
  rw [mem_crossings_iff_fromLeft, mem_crossings_iff_fromLeft, inv_inv, or_comm]

/-- Reversing `s` exchanges the two ends of a crossing chord. -/
theorem mul_mem_crossings_inv : u * s ∈ crossings r s⁻¹ ↔ u ∈ crossings r s := by
  rw [mem_crossings, mem_crossings, mul_inv_cancel_right, or_comm]

theorem cross_of_mem_crossings (g : G) (h : u ∈ crossings r s) : Cross g (g * r) (g * u) (g * u * s) := by
  simpa [mul_assoc] using (cross_mul_iff g).2 h

theorem ne_one_of_mem_crossings (h : u ∈ crossings r s) : u ≠ 1 := by
  rcases mem_crossings.1 h with h | h
  exacts [h.1.ne', (one_lt_of_lt h.2.2).ne']

/-! ## Loops that do not cross -/

theorem Apart.symm (h : Apart r s) : Apart s r := fun u hu => h u⁻¹ (inv_mem_crossings.2 hu)

theorem Apart.inv_right (h : Apart r s) : Apart r s⁻¹ := fun u hu =>
  h (u * s⁻¹) (by simpa using mul_mem_crossings_inv.2 hu)

theorem Apart.inv_left (h : Apart r s) : Apart r⁻¹ s := h.symm.inv_right.symm

theorem Simple.inv (h : Simple x) : Simple x⁻¹ := (Apart.inv_right h).inv_left

/-- If two loops are apart, then none of their lifts cross. -/
theorem Apart.not_cross (h : Apart r s) (a b : G) : ¬ Cross a (a * r) b (b * s) := fun hc =>
  h (a⁻¹ * b) (by simpa [crossings, mul_assoc] using (cross_mul_iff a⁻¹).2 hc)

theorem inv_mem_returns (h : u ∈ returns r s) : u⁻¹ ∈ returns s r := ⟨inv_mem_crossings.2 h.1, h.2.inv⟩

/-- The loop `u⁻¹` follows `s` and then runs beside `r`, so `r` can cross it only where `r` crosses `s`. -/
theorem crossings_inv_subset (hr : Simple r) (hu : u ∈ crossings r s) : crossings r u⁻¹ ⊆ crossings r s := by
  intro v hv
  have := Apart.not_cross hr u⁻¹ v⁻¹
  rw [← inv_mem_crossings, mem_crossings] at hu hv ⊢
  simp only [Cross, cyc_def] at this
  grind (splits := 40)

theorem notMem_crossings_inv : u ∉ crossings r u⁻¹ := by
  simp [mem_crossings, (CircularGroup.one_le r).not_gt]

/-- Of two simple crossings in the same direction, the later one on `r` is the earlier one on `s`. -/
theorem FromLeft.inv_lt_inv (hu : FromLeft r s u) (hv : FromLeft r s v) (hs : Simple v) (h : u < v) : u⁻¹ < v⁻¹ :=
  (lt_or_gt_of_ne (by simpa using h.ne)).resolve_right fun h' =>
    Apart.inv_right hs u (hu.mono h hv.lt.le hv.lt_inv.le h').mem

/-! ## Homeomorphisms -/

/-- The automorphisms in `Γ` preserve the order, as do the homeomorphisms of a surface that fix its boundary. -/
abbrev PreservesOrder (Γ G : Type*) [LT G] [SMul Γ G] : Prop := CovariantClass Γ G HSMul.hSMul LT.lt

variable {Γ : Type*} [Group Γ] [MulDistribMulAction Γ G] [PreservesOrder Γ G]

omit [CircularGroup G]

theorem act_lt_act (γ : Γ) : γ • a < γ • b ↔ a < b := (smul_strictMono_right γ).lt_iff_lt

theorem act_le_act (γ : Γ) : γ • a ≤ γ • b ↔ a ≤ b := (smul_strictMono_right γ).le_iff_le

theorem act_mem_crossings (γ : Γ) : γ • u ∈ crossings (γ • r) (γ • s) ↔ u ∈ crossings r s := by
  show Cross 1 _ _ _ ↔ Cross 1 _ _ _
  conv_lhs => rw [← smul_one γ, ← smul_mul']
  simp only [Cross, cyc_def, act_lt_act]

theorem FromLeft.act (γ : Γ) (h : FromLeft r s u) : FromLeft (γ • r) (γ • s) (γ • u) :=
  ⟨by simpa using (act_lt_act γ).2 h.1, (act_lt_act γ).2 h.2, by simpa [smul_mul'] using (act_lt_act γ).2 h.3⟩

theorem Apart.act (γ : Γ) (h : Apart r s) : Apart (γ • r) (γ • s) := fun u hu =>
  h (γ⁻¹ • u) ((act_mem_crossings γ).1 (by simpa using hu))

theorem Simple.act (γ : Γ) (h : Simple x) : Simple (γ • x) := Apart.act γ h

theorem act_mem_returns (γ : Γ) (h : u ∈ returns r s) : γ • u ∈ returns (γ • r) (γ • s) :=
  ⟨(act_mem_crossings γ).2 h.1, h.2.act γ⟩

end BraidConjugacy
