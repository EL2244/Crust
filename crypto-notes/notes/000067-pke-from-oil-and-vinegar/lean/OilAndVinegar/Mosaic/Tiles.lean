import OilAndVinegar.Mosaic.Heights
import Shared.Probability.Concentration.HammingBall

/-!
# Cutting the windows into tiles (Sections 3.1 and 7.2)

The side of the box is `M = m + 1` here. A row `x` of the packed matrix lies in the window of `w` exactly if `w` has a 0
wherever `x` has a 0, and a 1 wherever `x` has an `M`. So if the rows are grouped by these two *extreme* digits, each
window is a union of groups. We keep the rows that have exactly `z = d / M` extreme digits, which gives all groups the
same size and leaves at least a fraction `1 / (d + 1)` of each window. Unlike the paper we do not round any size down to
a power of two.
-/

noncomputable section
namespace OilAndVinegar.Mosaic
open Complexity Finset

/-- The set `Z` of the places that have an extreme digit. -/
abbrev Places (d z : ℕ) : Type := {Z : Finset (Fin d) // #Z = z}

/-- A numbering of the places in such a set, and of the other places. -/
abbrev Splitting (d z : ℕ) : Type := Fin d ≃ Fin z ⊕ Fin (d - z)

variable {m d z : ℕ}

/-! ## The kept rows -/

/-- The row of the packed matrix whose extreme digits are `M` times `bits`, and whose other digits are `ξ + 1`. -/
def point (σ : Splitting d z) (bits : Word z) (ξ : Box m (d - z)) : Box (m + 2) d :=
  fun r => (σ r).elim (fun i => if bits i then Fin.last (m + 1) else 0) fun i => (ξ i).succ.castSucc

/-- The word `w`, restricted to the places of the extreme digits. -/
def bitsAt (σ : Splitting d z) (w : Word d) : Word z := fun i => w (σ.symm (.inl i))

/-- The place of that row in the window of `w`. -/
def kept (w : Word d) (σ : Splitting d z) (ξ : Box m (d - z)) : Box (m + 1) d :=
  fun r => (σ r).elim (fun _ => if w r then Fin.last m else 0) fun i => if w r then (ξ i).castSucc else (ξ i).succ

/-- **Windows repeat each other.** A kept row of a window depends on its word only through `z` of the bits. -/
theorem shift_kept (w : Word d) (σ : Splitting d z) (ξ : Box m (d - z)) :
    shift w (kept w σ ξ) = point σ (bitsAt σ w) ξ := by
  ext r
  obtain ⟨place, rfl⟩ := σ.symm.surjective r
  cases bit : w (σ.symm place) <;> cases place <;> simp [val_shift, kept, point, bitsAt, bit]

theorem point_extreme_iff (σ : Splitting d z) (bits : Word z) (ξ : Box m (d - z)) (r : Fin d) :
    (point σ bits ξ r).val = 0 ∨ (point σ bits ξ r).val = m + 1 ↔ (σ r).isLeft := by
  rcases place : σ r with i | i
  · cases bit : bits i <;> simp [point, place, bit]
  · simp [point, place, (ξ i).isLt.ne]

theorem point_injective (σ : Splitting d z) (bits : Word z) : Function.Injective (point (m := m) σ bits) := by
  intro ξ ξ' same
  funext i
  simpa [point] using congrFun same (σ.symm (.inr i))

/-- No row of a window is kept twice. -/
theorem eq_of_kept_eq {split : Places d z → Splitting d z} (split_isLeft : ∀ Z r, (split Z r).isLeft ↔ r ∈ Z.val)
    {w : Word d} {Z Z' : Places d z} {ξ ξ' : Box m (d - z)} (same : kept w (split Z) ξ = kept w (split Z') ξ') :
    Z = Z' ∧ ξ = ξ' := by
  have same_point := congrArg (shift w) same
  rw [shift_kept, shift_kept] at same_point
  obtain rfl : Z = Z' := by
    ext r
    rw [← split_isLeft, ← point_extreme_iff _ (bitsAt (split Z) w) ξ, same_point, point_extreme_iff, split_isLeft]
  exact ⟨rfl, point_injective _ _ same_point⟩

/-- The probability that exactly `z` of the digits are extreme, if each one is with probability `1 / M`. -/
theorem mass_extreme_count (m : ℕ) {y : ℕ} (total : d = z + y) :
    (binomial d (1 / (m + 1))).mass z = d.choose z * m ^ y / (m + 1) ^ d := by
  subst total
  have M_pos : (0 : ℝ) < m + 1 := by positivity
  have not_extreme : 1 - 1 / (m + 1 : ℝ) = m / (m + 1) := by
    field_simp
    ring
  rw [mass_binomial (by positivity) ((div_le_one M_pos).2 (by simp)), not_extreme, Nat.add_sub_cancel_left]
  simp only [div_pow, one_pow, pow_add]
  field_simp

/-- **Enough rows are kept,** because `z` is the most likely number of extreme digits when `d = M z`. -/
theorem enough_kept (m z : ℕ) :
    (m + 1 : ℝ) ^ ((m + 1) * z) ≤ ((m + 1) * z + 1) * (((m + 1) * z).choose z * m ^ (m * z)) := by
  rcases z.eq_zero_or_pos with rfl | z_pos
  · simp
  have rate : (z : ℝ) / ((m + 1) * z : ℕ) = 1 / (m + 1) := by
    push_cast
    field_simp
  have most_likely := inv_le_mass_binomial_mean (Nat.le_mul_of_pos_left z (Nat.add_one_pos m))
  rw [rate, mass_extreme_count m (y := m * z) (by ring), le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    at most_likely
  exact_mod_cast most_likely

/-- The numberings can be found in polynomial time. -/
theorem exists_splittings {d z : ℕ → ℕ} (hd : PTime enc d) (hz : PTime enc z)
    (places : Listed enc fun n => Places (d n) (z n)) :
    ∃ split : ∀ n, Places (d n) (z n) → Splitting (d n) (z n),
      PTime enc split ∧ ∀ n Z r, (split n Z r).isLeft ↔ r ∈ Z.val := by
  obtain ⟨σ, fast, left_mem⟩ := PTime.exists_splitting (e := ext enc fun n => Places (d n) (z n))
    (Z := fun p => p.2.val) (by polytime) hd.weaken hz.weaken fun p => p.2.property
  refine ⟨fun n Z => σ ⟨n, Z⟩, .lam places (.equiv fast), fun n Z r => ?_⟩
  -- The `z` places that are numbered first lie in `Z`, so they are all of it.
  have all : univ.image (fun i => (σ ⟨n, Z⟩).symm (.inl i)) = Z.val :=
    eq_of_subset_of_card_le (image_subset_iff.2 fun i _ => left_mem ⟨n, Z⟩ i) <| by
      rw [card_image_of_injective _ fun i i' same => by simpa using same, card_univ, Fintype.card_fin, Z.property]
  conv_rhs => rw [← all]
  simp [Equiv.symm_apply_eq, Sum.isLeft_iff, eq_comm (a := σ ⟨n, Z⟩ r)]

end OilAndVinegar.Mosaic
