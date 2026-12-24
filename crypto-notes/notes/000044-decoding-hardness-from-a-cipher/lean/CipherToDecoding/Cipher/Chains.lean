import CipherToDecoding.Definitions
import Shared.Complexity.Math.F2
import Shared.Probability.Basic

/-!
# Undoing `χ` is like propagating a carry

Put `z = χ u`. The *chain* of a position `i` runs through `i + 1, i + 3, …` and stops at the first one of `z`. The bit
`u i` depends only on the bits of `z` up to that point (Lemma 8.1).
-/

namespace CipherToDecoding
open Complexity

variable {n : ℕ}

/-- **Lemma 8.1.** -/
theorem chi_chain (u : Block n) (i : ZMod n) : u i = chi u i + (chi u (i + 1) + 1) * u (i + 2) := by
  simp only [chi, show i + 1 + 1 = i + 2 by ring]
  generalize u i = a, u (i + 1) = b, u (i + 2) = c, u (i + 1 + 2) = d
  revert a b c d
  decide

/-- If the chain of `i` has stopped by the position `i + 2 l + 1`, then `u i` is determined by `χ u` up to there. -/
theorem eq_of_chain_stops {u u' : Block n} {i : ZMod n} (l : ℕ) (stop : chi u (i + (2 * l + 1 : ℕ)) = 1)
    (agree : ∀ j ≤ 2 * l + 1, chi u (i + (j : ℕ)) = chi u' (i + (j : ℕ))) : u i = u' i := by
  have here : chi u i = chi u' i := by simpa using agree 0 (by omega)
  have next : chi u (i + 1) = chi u' (i + 1) := by simpa using agree 1 (by omega)
  rw [chi_chain u i, chi_chain u' i, ← here, ← next]
  cases l with
  | zero =>
    have : chi u (i + 1) = 1 := by simpa using stop
    rw [this, CharTwo.add_self_eq_zero, zero_mul, zero_mul]
  | succ l =>
    have shift (j : ℕ) : i + 2 + (j : ZMod n) = i + (j + 2 : ℕ) := by push_cast; ring
    rw [eq_of_chain_stops (u := u) (u' := u') (i := i + 2) l (by rw [shift]; exact stop)
      fun j hj => by rw [shift]; exact agree _ (by omega)]

/-- For odd `n`, the map `χ` is a permutation. -/
theorem chi_injective (odd : n % 2 = 1) : Function.Injective (chi : Block n → Block n) := by
  have : NeZero n := ⟨by omega⟩
  -- steps of two reach every position
  have reach {p : ZMod n → Prop} (step : ∀ i, p i → p (i + 2)) {i} (h : p i) (j) : p j := by
    have all (k : ℕ) : p (i + 2 * k) := by
      induction k with
      | zero => simpa using h
      | succ k ih => simpa [mul_add, add_assoc] using step _ ih
    have half : 2 * ((n / 2 + 1 : ℕ) : ZMod n) = 1 := by
      have : ((2 * (n / 2 + 1) : ℕ) : ZMod n) = (n + 1 : ℕ) := congrArg _ (by omega)
      simpa using this
    have := all ((n / 2 + 1) * (j - i).val)
    rwa [Nat.cast_mul, ← mul_assoc, half, one_mul, ZMod.natCast_zmod_val, add_sub_cancel] at this
  have kernel {u : Block n} (zero : ∀ i, chi u i = 0) (i) : u i = 0 := by
    have const := reach (p := fun j => u j = u i) (fun j hj => by rw [← hj, chi_chain u j, zero, zero]; simp) rfl
    have := zero i
    rw [chi, const (i + 1), const (i + 2)] at this
    revert this
    generalize u i = a
    revert a
    decide
  intro u u' same
  by_contra ne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  -- a difference at `j` must have been carried there from `j + 2`
  have carried (j) (hj : u j ≠ u' j) : u (j + 2) ≠ u' (j + 2) ∧ chi u (j + 1) = 0 := by
    rw [chi_chain u j, chi_chain u' j, ← same] at hj
    revert hj
    generalize chi u j = a, chi u (j + 1) = b, u (j + 2) = c, u' (j + 2) = d
    revert a b c d
    decide
  have zero (j) : chi u j = 0 := by
    simpa using (carried (j - 1) (reach (p := fun j => u j ≠ u' j) (fun j hj => (carried j hj).1) hi _)).2
  exact hi ((kernel zero i).trans (kernel (same ▸ zero) i).symm)

/-! ## Blocked intervals -/

/-- `z` *blocks* the `2 ℓ` positions from `a` on if it has a one there at an even and at an odd offset. -/
def Blocks (z : Block n) (a : ZMod n) (ℓ : ℕ) : Prop := ∀ parity < 2, ∃ j < ℓ, z (a + (2 * j + parity : ℕ)) = 1

instance (z : Block n) (a : ZMod n) (ℓ : ℕ) : Decidable (Blocks z a ℓ) := by unfold Blocks; infer_instance

/-- No chain passes through a blocked interval. -/
theorem eq_of_blocks {u u' : Block n} {i : ZMod n} {d ℓ : ℕ} (pos : 0 < d) (blocks : Blocks (chi u) (i + d) ℓ)
    (agree : ∀ j < d + 2 * ℓ, chi u (i + (j : ℕ)) = chi u' (i + (j : ℕ))) : u i = u' i := by
  obtain ⟨j, hj, stop⟩ := blocks ((d + 1) % 2) (by omega)
  refine eq_of_chain_stops (d / 2 + j) ?_ fun k hk => agree k (by omega)
  rwa [show 2 * (d / 2 + j) + 1 = d + (2 * j + (d + 1) % 2) by omega, Nat.cast_add d, ← add_assoc]

/-! ## Long chains are rare -/

theorem natCast_inj_of_lt {a b : ℕ} (ha : a < n) (hb : b < n) : (a : ZMod n) = b ↔ a = b :=
  (CharP.natCast_injOn_Iio (ZMod n) n).eq_iff ha hb

/-- An interval of `2 ℓ` positions has `ℓ` positions at even offsets, and `ℓ` at odd ones. -/
theorem card_every_other (a : ZMod n) {parity ℓ : ℕ} (h : parity < 2) (fits : 2 * ℓ ≤ n) :
    ((Finset.range ℓ).image fun j => a + (2 * j + parity : ℕ)).card = ℓ := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j hj k hk e
  have hj := Finset.mem_range.1 hj
  have hk := Finset.mem_range.1 hk
  have := (natCast_inj_of_lt (by omega) (by omega)).1 (add_left_cancel e)
  omega

theorem pr_zero_on {ι : Type} [Finite ι] (G : Finset ι) :
    ((unif (ι → F2)).pr fun z => ∀ p ∈ G, z p = 0) = 1 / 2 ^ G.card := by
  rw [unif_fun, Law.pr_pi_forall_mem _ _ fun _ (b : F2) => b = 0, Finset.prod_const, pr_unif_eq, ZMod.card,
    Nat.cast_ofNat, one_div_pow]

/-- A uniform block fails to block an interval of `2 ℓ` positions with probability at most `2 ^ (1 - ℓ)`. -/
theorem pr_not_blocks [NeZero n] (a : ZMod n) {ℓ : ℕ} (fits : 2 * ℓ ≤ n) :
    ((unif (Block n)).pr fun z => ¬Blocks z a ℓ) ≤ 2 / 2 ^ ℓ := by
  have zeros (parity : ℕ) (h : parity < 2) : ((unif (Block n)).pr fun z =>
      ∀ p ∈ (Finset.range ℓ).image fun j => a + (2 * j + parity : ℕ), z p = 0) = 1 / 2 ^ ℓ := by
    rw [pr_zero_on, card_every_other a h fits]
  refine le_trans (Law.pr_mono _ fun z hz => ?_)
    ((Law.pr_exists_mem_le_card_mul _ (Finset.range 2) fun parity h => (zeros parity (Finset.mem_range.1 h)).le).trans
      (by simp [div_eq_mul_inv]))
  simp only [Blocks, not_forall, not_exists, not_and] at hz
  obtain ⟨parity, h, hz⟩ := hz
  refine ⟨parity, Finset.mem_range.2 h, fun p hp => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
  exact F2.ne_one_iff.1 (hz j (Finset.mem_range.1 hj))

end CipherToDecoding
