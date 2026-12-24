import OneHardCode.Pads.Merge
import OneHardCode.Degree.Merging

/-!
# The tools from the given code

The code is used in two ways, to shorten secrets and to merge them. A code with `2 ^ (3Cu)` bits of security masks
`2 ^ ((3C + 3) u)` bits, and its errors are listed in `2 ^ ((3C + 2) u)` bits. So each step shortens the logarithm of the
secret's length by a constant factor. Merging is proved in `Degree/Merging`.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Filter

variable {κ j s₀ n s s' C : ℕ}

theorem Shortens.mono {t : ℕ} (h : Shortens κ j t s') (le : s ≤ t) : Shortens κ j s s' :=
  fun S fits => h S (fits.trans (two_pow_le le))

theorem ShortensTo.succ (h : ShortensTo κ j s₀ n s) : ShortensTo κ j s₀ (n + 1) s := by
  induction h with
  | last le h => exact .last le h
  | step le h _ ih => exact .step le h ih

/-- Every `q` steps halve the number of bits of the length. -/
theorem shortensTo_of_ratio {q u₀ : ℕ} (h : ∀ u ≥ u₀, Shortens κ j (q * u + u) (q * u)) (start : q ≤ u₀) (e : ℕ) :
    ∀ s ≤ q * (q * 2 ^ e), q * u₀ ≤ s → ShortensTo κ j (q * u₀) (q * e + 1) s := by
  have step {n u v} (le : q * v ≤ u) (known : ∀ s ≤ q * u, q * u₀ ≤ s → ShortensTo κ j (q * u₀) n s) :
      ∀ s ≤ q * (u + v), q * u₀ ≤ s → ShortensTo κ j (q * u₀) (n + 1) s := fun s short long => by
    rw [mul_add] at short
    rcases le_total s (q * u) with old | new
    · exact (known s old long).succ
    rcases le_total u u₀ with small | large
    · exact .last long ((h u₀ le_rfl).mono (by have := Nat.mul_le_mul_left q small; omega))
    · exact .step new ((h u large).mono (by omega)) (known _ le_rfl (Nat.mul_le_mul_left q large))
  induction e with
  | zero => exact fun s short long => .last long ((h u₀ le_rfl).mono (by linarith [Nat.mul_le_mul_left q start, Nat.zero_le u₀]))
  | succ e ih =>
    have (i : ℕ) : ∀ s ≤ q * (q * 2 ^ e + i * 2 ^ e), q * u₀ ≤ s → ShortensTo κ j (q * u₀) (q * e + 1 + i) s := by
      induction i with
      | zero => simpa using ih
      | succ i ih => rw [Nat.succ_mul i, ← add_assoc]; exact step (Nat.le_add_right _ _) ih
    rw [show q * (e + 1) + 1 = q * e + 1 + q by ring]
    exact fun s short => this q s (short.trans_eq (by ring))

/-- The given code shortens secrets of length `2 ^ 2 ^ e` in `O(e)` steps. -/
theorem eventually_shortensTo (family : MaskFamily C) : ∀ᶠ u₀ in atTop, ∀ e, ∀ s ≤ 2 ^ e, (3 * C + 2) * u₀ ≤ s →
    ShortensTo (2 ^ (3 * C * u₀)) (6 * C * C + 1) ((3 * C + 2) * u₀) ((3 * C + 2) * e + 1) s := by
  have pos := family.constant_pos
  obtain ⟨k₀, family⟩ := eventually_atTop.1 family
  filter_upwards [eventually_ge_atTop (k₀ + (3 * C + 2) + C * (6 * C * C + 1))] with u₀ large e s short
  refine shortensTo_of_ratio (fun u le => ?_) (by omega) e s
    (short.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))))
  obtain ⟨B, long, bounded, masks⟩ := family (2 ^ (3 * C * u))
    (le_trans (le_trans (by omega) (Nat.le_mul_of_pos_left u (show 0 < 3 * C by omega))) Nat.lt_two_pow_self.le)
  simp only [← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at long bounded
  refine shortens_of_masks (u := u) (Hides.mono masks ?_)
    (two_pow_le (Nat.le_of_mul_le_mul_right (le_of_eq_of_le (by ring) long) pos)) ?_ ?_
  · rw [loss, pow_zero]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (two_pow_le (Nat.mul_le_mul_left _ le)))
  · rw [← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by linarith [show 0 < u by omega])
  · calc _ = C * (6 * C * C + 1) * (2 ^ (3 * C * u) * 2 ^ u) := by ring
      _ ≤ 2 ^ u * (2 ^ (3 * C * u) * 2 ^ u) := Nat.mul_le_mul_right _ (le_trans (by omega) Nat.lt_two_pow_self.le)
      _ = _ := by ring

/-- The same code merges the shortened secrets. The gain `a` may fall short of the bits of security by a small power `2 ^ z` of
their number. -/
theorem eventually_canMerge (family : MaskFamily C) : ∃ K, ∀ᶠ u in atTop, ∀ a z,
    a ≤ 2 ^ (3 * C * u) → 2 ^ (3 * C * u) ≤ 2 ^ z * a → z * K ≤ 3 * C * u →
      CanMerge (2 ^ (3 * C * u)) ((3 * C + 2) * u) (K * a) a := by
  have pos := family.constant_pos
  obtain ⟨K, merges⟩ := family.merges
  obtain ⟨k₀, merges⟩ := eventually_atTop.1 merges
  refine ⟨K, (eventually_ge_atTop (k₀ + 3)).mono fun u large a z small close root => ?_⟩
  have := Nat.le_mul_of_pos_left u (show 0 < 3 * C by omega)
  refine merges _ (le_trans (by omega) Nat.lt_two_pow_self.le) a _ _ small close (pow_mul 2 z K ▸ two_pow_le root) ?_
  rw [show 4 * 2 ^ ((3 * C + 2) * u + 1) = 2 ^ ((3 * C + 2) * u + 3) by ring, ← pow_mul, ← pow_mul]
  exact two_pow_le (by linarith only [Nat.mul_le_mul_left C (show 3 ≤ u by omega)])

end OneHardCode.Pads
