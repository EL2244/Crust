import Mathlib

/-!
# Thresholds (Section 8.2)

Every line of the counting derivation says "the true entries have at least `k` different colors". Colors are elements of
a field, and an entry of color 0 does not count. The line is Shamir's scheme, which we write by its parity checks: each
entry gets a weight, and the first `k` moments of the colors under these weights are the secret followed by zeros.

This file has the algebra. The weights of a sharing of 1 cannot be confined to fewer than `k` colors, but any `k` colors
will do.
-/

noncomputable section
namespace KeysThatCompose.Counting
open Finset Function

variable {ι F : Type} [Fintype ι] [Field F] {k : ℕ} {color u : ι → F} {s : F}

def moment (color u : ι → F) (t : ℕ) : F := ∑ e, u e * color e ^ (t + 1)

/-- The weights `u` share the secret `s` in the scheme "at least `k` colors". -/
def Shares (k : ℕ) (color : ι → F) (s : F) (u : ι → F) : Prop :=
  ∀ t < k, moment color u t = if t = 0 then s else 0

/-- **Weaken:** of `k + 1` colors, at least `k` are different from `a`. -/
theorem Shares.weaken (h : Shares (k + 1) color s u) (a : F) : Shares k color s fun e => u e * (1 - color e / a) := by
  intro t ht
  have expand : moment color (fun e => u e * (1 - color e / a)) t = moment color u t - moment color u (t + 1) / a := by
    simp only [moment, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  rw [expand, h t (by omega), h (t + 1) (by omega)]
  simp

/-- The secret can be read off the entries whose colors are not among `k` given ones. -/
theorem Shares.secret_eq (h : Shares (k + 1) color s u) (avoid : ℕ → F) :
    s = ∑ e, u e * (color e * ∏ i ∈ range k, (1 - color e / avoid i)) := by
  induction k generalizing u with
  | zero => simpa [moment] using (h 0 Nat.one_pos).symm
  | succ k ih =>
    rw [ih (h.weaken (avoid k))]
    exact sum_congr rfl fun e _ => by rw [prod_range_succ]; ring

variable [DecidableEq ι]

/-- The weights after the entry `e₀` has brought in the new color `b`. -/
def incremented (color : ι → F) (s : F) (u : ι → F) (e₀ : ι) (b : F) : ι → F :=
  update (fun e => u e / (1 - color e / b)) e₀ ((s - ∑ e, u e / (1 - color e / b) * color e) / b)

/-- **Increment:** `k` colors other than `b`, and one more entry of color `b`, make `k + 1` colors. -/
theorem Shares.increment [DecidableEq F] (h : Shares k color s u) {e₀ : ι} {b : F} (hb : b ≠ 0) (spare : u e₀ = 0)
    (new : ∑ e, (if color e = b then u e else 0) = 0) :
    Shares (k + 1) (update color e₀ b) s (incremented color s u e₀ b) := by
  set v : ι → F := fun e => u e / (1 - color e / b) with hv
  set z : F := (s - ∑ e, v e * color e) / b with hz
  have split (t : ℕ) :
      moment (update color e₀ b) (incremented color s u e₀ b) t = moment color v t + z * b ^ (t + 1) := by
    have term (e : ι) : incremented color s u e₀ b e * update color e₀ b e ^ (t + 1) =
        v e * color e ^ (t + 1) + if e = e₀ then z * b ^ (t + 1) else 0 := by
      by_cases he : e = e₀ <;> simp [incremented, he, hv, hz, spare]
    simp [moment, term, sum_add_distrib]
  -- Dividing the weights by `1 - color / b` undoes weakening.
  have recurrence (t : ℕ) : moment color v (t + 1) = b * (moment color v t - moment color u t) := by
    have term (e : ι) : v e * color e ^ (t + 1 + 1) = b * (v e * color e ^ (t + 1) - u e * color e ^ (t + 1)) +
        b ^ (t + 2) * if color e = b then u e else 0 := by
      split_ifs with he
      · simp only [hv, he, div_self hb, sub_self, div_zero]
        ring
      · have : b - color e ≠ 0 := sub_ne_zero.2 (Ne.symm he)
        simp only [hv]
        field_simp
        ring
    simp only [moment, term, sum_add_distrib, ← mul_sum, sum_sub_distrib, new, mul_zero, add_zero]
  intro t ht
  rw [split]
  induction t with
  | zero => simp [moment, hz, div_mul_cancel₀ _ hb]
  | succ t ih =>
    rw [recurrence, h t (by omega), ← ih (by omega), ite_eq_right t.succ_ne_zero]
    ring

/-- Any `k` entries of different nonzero colors carry a sharing. -/
theorem exists_shares (color : ι → F) (s : F) (T : Finset ι) (nonzero : ∀ e ∈ T, color e ≠ 0)
    (distinct : Set.InjOn color T) : ∃ u, Shares #T color s u ∧ ∀ e ∉ T, u e = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ => rfl⟩
  | insert e₀ T notMem ih =>
    obtain ⟨u, shares, outside⟩ := ih (fun e he => nonzero e (mem_insert_of_mem he)) (distinct.mono (by simp))
    have new (e : ι) (same : color e = color e₀) : u e = 0 :=
      outside e fun he => notMem (distinct (mem_insert_of_mem he) (mem_insert_self ..) same ▸ he)
    refine ⟨incremented color s u e₀ (color e₀), ?_, fun e he => ?_⟩
    · simpa [card_insert_of_notMem notMem] using shares.increment (nonzero e₀ (mem_insert_self ..)) (outside e₀ notMem)
        (sum_eq_zero fun e _ => ite_eq_right_iff.2 (new e))
    · rw [mem_insert, not_or] at he
      simp [incremented, he.1, outside e he.2]

end KeysThatCompose.Counting
