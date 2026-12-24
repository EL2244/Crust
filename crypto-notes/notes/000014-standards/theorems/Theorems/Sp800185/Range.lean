import Standards.Sp800185
import Theorems.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.CardIntervalMod

/-! SP 800-185, appendix B. -/
namespace Standards.Sp800185

theorem ceilLg_eq (R : ℕ) [NeZero R] : ceilLg R = ⌈Real.logb 2 R⌉₊ := by
  have := NeZero.pos R
  have e : ⌈Real.logb 2 R⌉₊ = Nat.clog 2 R := by exact_mod_cast Real.natCeil_logb_natCast 2 R
  refine e ▸ eq_of_forall_ge_iff fun k => ?_
  rw [Nat.clog_le_iff_le_pow (by omega), ceilLg, ← Nat.lt_succ_iff, Nat.log2_lt (by omega), pow_succ]; omega

/-- Step 2 of `bits_to_integer`, with `i` from 0. -/
theorem bits_to_integer_eq (b : Bits) :
    bits_to_integer b = ∑ i : Fin b.length, 2 ^ (b.length - (i + 1)) * b[i].toNat :=
  (natOfBitsMsb_eq b).trans (Finset.sum_congr rfl fun i _ => by rw [mul_comm, Nat.sub_sub, add_comm 1])

/-- The probability that `N = t` in step 3, for a uniform string `Z` of `w` bits. -/
noncomputable def Prob (R w : ℕ) [NeZero R] (t : Fin R) : ℝ :=
  Nat.card {Z : Vector Bool w // bits_to_integer Z mod R = t} / Nat.card (Vector Bool w)

/-- Footnote 12. -/
theorem bias_le (R w : ℕ) [NeZero R] (t : Fin R) : |Prob R w t - 1 / R| ≤ 2 ^ (-w : ℤ) := by
  have hR := NeZero.pos R
  let e : Fin (2 ^ w) ≃ Vector Bool w := ⟨fun x => bitsMsb (.ofFin x), fun Z => (BitVec.ofNat w (natOfBitsMsb Z)).toFin,
    fun x => by simp [natOfBitsMsb_bitsMsb], bitsMsb_natOfBitsMsb⟩
  have all : Nat.card (Vector Bool w) = 2 ^ w := by simp [← Nat.card_congr e]
  have some : Nat.card {Z : Vector Bool w // bits_to_integer Z mod R = t} = (2 ^ w).count (· ≡ t [MOD R]) := by
    rw [← Nat.card_congr (e.subtypeEquiv (p := fun x => x.val ≡ t [MOD R]) fun x => by
      simp [e, bits_to_integer, natOfBitsMsb_bitsMsb, Nat.ModEq, Nat.mod_eq_of_lt t.isLt, Fin.ext_iff]; omega),
      Nat.count_eq_card_filter_range, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_nbij (·.val) (by intro; simp) (fun _ _ _ _ => Fin.ext) fun x hx => by
      simp at hx; exact ⟨⟨x, hx.1⟩, by simpa using hx.2, rfl⟩
  rw [Prob, all, some, Nat.count_modEq_card _ hR]
  have hm := Nat.mod_lt (2 ^ w) hR
  have hd := Nat.div_add_mod (2 ^ w) R
  generalize 2 ^ w / R = q, 2 ^ w % R = m at *
  have hd : (R : ℝ) * q + m = 2 ^ w := by exact_mod_cast hd
  have hm : (m : ℝ) < R := by exact_mod_cast hm
  have hR : (0 : ℝ) < R := by exact_mod_cast hR
  have h0 : (0 : ℝ) ≤ m := m.cast_nonneg
  push_cast
  rw [div_sub_div _ _ (by positivity) hR.ne', abs_div, zpow_neg, zpow_natCast, abs_of_pos (a := _ * _) (by positivity),
    div_le_iff₀ (by positivity), inv_mul_cancel_left₀ (by positivity), abs_le]
  split <;> constructor <;> nlinarith

/-- The bound of the appendix, for the lengths that `hashIntoRange` requests. -/
theorem bias_le' (R extra : ℕ) [NeZero R] (t : Fin R) :
    |Prob R (ceilLg R + 128 + extra) t - 1 / R| ≤ 2 ^ (-128 : ℤ) / R := by
  refine (bias_le ..).trans ?_
  have hR := NeZero.pos R
  have : R ≤ 2 ^ ceilLg R := by
    have := Nat.lt_log2_self (n := 2 * R - 1); rw [pow_succ] at this; unfold ceilLg; omega
  have : (R : ℝ) ≤ 2 ^ ((ceilLg R + extra : ℕ) : ℤ) := by
    exact_mod_cast this.trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [le_div_iff₀ (by exact_mod_cast hR)]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  rw [← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring

theorem hashIntoRange_eq {Valid : ℕ → Prop} (H R) [NeZero R] (extra) (h : Valid _) : hashIntoRange H R extra h =
    bits_to_integer (H (⌈Real.logb 2 R⌉₊ + 128 + extra) (ceilLg_eq R ▸ h)) mod R := by
  have (k) (e : ceilLg R = k) : hashIntoRange H R extra h = bits_to_integer (H (k + 128 + extra) (e ▸ h)) mod R := by
    subst e; rfl
  exact this _ (ceilLg_eq R)

/-- As `ω` varies uniformly over a finite set, `Z ω` is within `ε` of a uniform string: no set of strings tells them
apart by more. If `Ω` is infinite or empty, the first quotient is 0 and `ε` is at least 1. -/
def Approximates {Ω : Type} {w : ℕ} (Z : Ω → Vector Bool w) (ε : ℝ) : Prop :=
  ∀ X : Set (Vector Bool w), |(Nat.card {ω // Z ω ∈ X} / Nat.card Ω - Nat.card X / Nat.card (Vector Bool w) : ℝ)| ≤ ε

/-- The bound holds for the output of `hashIntoRange`, with the distance of `Z` from uniform added. -/
theorem hashIntoRange_bias {Ω : Type} {Valid : ℕ → Prop} (H : Ω → (L : ℕ) → Valid L → Vector Bool L) (R : ℕ) [NeZero R]
    (extra h) {ε : ℝ} (uniform : Approximates (fun ω => H ω (ceilLg R + 128 + extra) h) ε) (t : Fin R) :
    |(Nat.card {ω // hashIntoRange (H ω) R extra h = t} / Nat.card Ω : ℝ) - 1 / R| ≤ 2 ^ (-128 : ℤ) / R + ε :=
  (abs_sub_le _ (Prob R _ t) _).trans (add_comm ε _ ▸ add_le_add
    (uniform {Z | bits_to_integer Z mod R = t}) (bias_le' R extra t))

private theorem card_strings (w : ℕ) : Nat.card (Vector Bool w) = 2 ^ w := by
  rw [Nat.card_congr (β := Fin w → Bool) ⟨fun v i => v[i], .ofFn, fun _ => by ext; simp, fun _ => by ext; simp⟩]
  simp

/-- The distance is 0 for a random function on any finite set of inputs, at each input. -/
theorem approximates_random {Input : Type} [Finite Input] (w : ℕ) (x : Input) :
    Approximates (fun f : Input → Vector Bool w => f x) 0 := fun X => by
  classical
  let e := Equiv.funSplitAt x (Vector Bool w)
  have : Finite (Vector Bool w) := Nat.finite_of_card_ne_zero (by simp [card_strings])
  have : Nonempty (Vector Bool w) := ⟨zeros w⟩
  have pos : (Nat.card ({y // y ≠ x} → Vector Bool w) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [Nat.card_congr e, Nat.card_congr ((e.subtypeEquiv (p := (· x ∈ X)) (q := (·.1 ∈ X)) fun _ => Iff.rfl).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ X)))), Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ pos]
  simp

/-- So the output for a random function meets the bound of the appendix. -/
theorem hashIntoRange_random {Input : Type} [Finite Input] (x : Input) (R : ℕ) [NeZero R] (extra : ℕ) (t : Fin R) :
    let w := ceilLg R + 128 + extra
    |(Nat.card {f : Input → Vector Bool w // hashIntoRange (Valid := (w = ·)) (fun _ e => (f x).cast e) R extra rfl = t} /
      Nat.card (Input → Vector Bool w) : ℝ) - 1 / R| ≤ 2 ^ (-128 : ℤ) / R :=
  (hashIntoRange_bias (Valid := (ceilLg R + 128 + extra = ·))
    (fun (f : Input → Vector Bool (ceilLg R + 128 + extra)) _ e => (f x).cast e) R extra rfl
    (by simpa using approximates_random _ x) t).trans_eq (add_zero _)

/-- If `ω` is a key of `n` bits, the distance is at least `1 - 2^(n - w)`. -/
theorem Approximates.le_of_key {n w : ℕ} {Z : Vector Bool n → Vector Bool w} {ε : ℝ} (h : Approximates Z ε) :
    1 - 2 ^ (n - w : ℤ) ≤ ε := by
  have : Finite (Vector Bool n) := Nat.finite_of_card_ne_zero (by simp [card_strings])
  have few : (Nat.card (Set.range Z) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast card_strings n ▸ Finite.card_range_le Z
  have := le_of_abs_le (h (Set.range Z))
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Set.mem_range_self _), card_strings, card_strings,
    div_self (by positivity)] at this
  refine le_trans (sub_le_sub_left ?_ 1) this
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]; push_cast; gcongr

end Standards.Sp800185
