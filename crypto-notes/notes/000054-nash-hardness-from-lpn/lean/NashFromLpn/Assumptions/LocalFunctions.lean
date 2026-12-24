import Bridges.ThreeXors.Assumption
import NashFromLpn.Assumptions.HiddenSecret
import NashFromLpn.Assumptions.Lpn

/-!
# Goldreich's function and sparse LPN, in the form in which the companion papers assume them

They use a rational noise rate, and powers of two for the numbers of secret bits and of outputs. So we add a little noise and
drop some outputs.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Bridges Filter NoisyPredicate

variable {k u m d j a b : ℕ} {P : Str k → F2}

/-! ## At one length -/

/-- Noise at a rate below 1/2 does not erase the difference between two values of `P`. -/
theorem eq_of_rate_eq (below : 2 * a < b) {z z' : Str k} (h : rate (noisy (k := k) P a b) z = rate (noisy (k := k) P a b) z') :
    P z = P z' := by
  have : NeZero b := ⟨by omega⟩
  have half : (a / b : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ (Nat.cast_pos.2 (by omega)) two_pos]
    exact_mod_cast (by omega : a * 2 < 1 * b)
  have chance (z : Str k) : (rate (noisy (k := k) P a b) z : ℝ) = if 1 - P z = 1 then (a / b : ℝ) else 1 - a / b := by
    rw [← mass_bernoulliBit (by positivity) (by linarith), ← law_die (show a ≤ b by omega)]
    exact ((describes_finRange b).prob_eq _).trans ((unif (Fin b)).pr_congr fun _ => (eq_sub_iff_add_eq' (G := F2)).symm)
  have same := (chance z).symm.trans ((congrArg Rat.cast h).trans (chance z'))
  refine (by decide : ∀ v w : F2, (1 - v = 1 ↔ 1 - w = 1) → v = w) _ _ ?_
  split_ifs at same with one one' one'
  exacts [iff_of_true one one', by linarith, by linarith, iff_of_false one one']

/-- Three XORs writes each position with its highest digit first. -/
def inBinary (G : Tuples (2 ^ u) m k) : Fin m → Fin k → Str u := fun i l => digits u (G i l)

theorem binaryValue_inBinary (G : Tuples (2 ^ u) m k) (i : Fin m) (l : Fin k) :
    ThreeXors.binaryValue (n := u) (inBinary G i l) = G i l :=
  (binaryValue_digits ..).trans (Nat.mod_eq_of_lt (G i l).2)

theorem law_inBinary : law (inBinary : Tuples (2 ^ u) m k → _) = unif _ :=
  law_bijective <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun G G' h => funext₂ fun i l => Fin.ext (by rw [← binaryValue_inBinary, h, binaryValue_inBinary]), by simp⟩

theorem isProj_shown :
    IsProj (β := _ → F2) fun p : Tuples (2 ^ u) m k × Str m => shown (k := k) (u := u) (m := m) (inBinary p.1) p.2
  | ⟨.inl (i, l, t), _⟩ => .inl ⟨.inl ⟨i, l, u - 1 - t, by rw [Nat.clog_pow 2 u one_lt_two]; omega⟩, rfl⟩
  | ⟨.inr i, _⟩ => .inl ⟨.inr ⟨i, ()⟩, rfl⟩

theorem outputs_inBinary (G : Tuples (2 ^ u) m k) (x : Str (2 ^ u)) (dice : Fin m → Fin b) :
    outputs (u := u) (m := m) (noisy (k := k) P a b) (inBinary G) x dice = localFunction P G x + fun i => die a (dice i) :=
  funext fun i => congrArg (P · + die a (dice i)) <| funext fun l =>
    (congrArg (ThreeXors.nth (k := 2 ^ u) x) (binaryValue_inBinary G i l)).trans (dite_eq_left (G i l).2)

/-- The shared library and Three XORs define the same experiment. -/
theorem SecretIsHidden.hidesSecret (h : SecretIsHidden P (a / b) (2 ^ u) (2 ^ (u + u / d)) (2 ^ j)) (below : 2 * a < b) :
    HidesSecret (noisy (k := k) P a b) d u j := fun C small => by
  have : NeZero b := ⟨by omega⟩
  have hidden := h _ (((hasCircuit_iff C).1 small).comp_proj isProj_shown)
  refine (((((describes_bits u).tuples_unif k).tuples_unif _).pairs
    ((describes_bits _).pairs ((describes_finRange b).tuples_unif _))).prob_le_iff _ _).2 ?_
  rw [← law_dice (show a ≤ b by omega)] at hidden
  rw [← law_inBinary, show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num]
  refine le_trans ((unif (Tuples _ _ k)).ex_mono fun G => (unif (Str _)).ex_mono fun x =>
    (unif (Fin _ → Fin b)).pr_mono fun dice same => ?_) hidden
  beta_reduce
  rw [← outputs_inBinary]
  exact same.imp_right (And.imp_left fun even z => eq_of_rate_eq below (even z))

/-! ## At all large lengths -/

variable {hardness : Hardness} {σ μ : ℝ}

theorem exists_rational_rate (nonneg : 0 ≤ μ) (below : μ < 1 / 2) : ∃ a b : ℕ, 2 * a < b ∧ μ ≤ a / b ∧ (a / b : ℝ) ≤ 1 / 2 := by
  obtain ⟨a, large⟩ := exists_nat_ge (μ / (1 - 2 * μ))
  rw [div_le_iff₀ (by linarith)] at large
  refine ⟨a, 2 * a + 1, by omega, (le_div_iff₀ (by positivity)).2 ?_, (div_le_iff₀ (by positivity)).2 ?_⟩ <;>
    push_cast <;> linarith

theorem exists_stretch (long : 1 < σ) : ∃ d > 0, ∀ u : ℕ, 2 ^ (u + u / d) ≤ ⌈((2 ^ u : ℕ) : ℝ) ^ σ⌉₊ := by
  obtain ⟨d, small⟩ := exists_nat_one_div_lt (sub_pos.2 long)
  refine ⟨d + 1, d.succ_pos, fun u => (Nat.cast_le (α := ℝ)).1 (le_trans ?_ (Nat.le_ceil _))⟩
  have rounded : ((u / (d + 1) : ℕ) : ℝ) ≤ u * (1 / (d + 1)) := Nat.cast_div_le.trans_eq (by push_cast; ring)
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_add]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left small.le u.cast_nonneg])

/-- Any real noise rate below 1/2 and any exponent above 1 will do. -/
theorem somePredicateHides_of_hidden (varies : ∃ z z', P z ≠ P z') (long : 1 < σ) (nonneg : 0 ≤ μ) (below : μ < 1 / 2)
    (hidden : hardness.Holds fun u j => SecretIsHidden P μ (2 ^ u) ⌈((2 ^ u : ℕ) : ℝ) ^ σ⌉₊ (2 ^ j)) :
    hardness.SomePredicateHides := by
  obtain ⟨a, b, below, noisier, half⟩ := exists_rational_rate nonneg below
  obtain ⟨d, pos, fewer⟩ := exists_stretch long
  refine ⟨k, d, a, b, P, pos, below, varies, hidden.reduce 3 1 fun u large j _ hidden => ?_⟩
  have := Nat.div_le_self u d
  refine (((hidden u le_rfl (j + (u + u / d) + 1) (by omega)).fewer (fewer u)).noisier nonneg noisier half ?_).hidesSecret below
  rw [pow_succ, mul_two]
  exact add_le_add (Nat.pow_le_pow_right two_pos le_self_add) (Nat.pow_le_pow_right two_pos le_add_self)

/-- Problem (a) of Theorem 10.3 gives the assumption of the companion papers. -/
theorem GoldreichIsHard.somePredicateHides (hard : GoldreichIsHard hardness.level P σ) (long : 1 < σ) :
    hardness.SomePredicateHides := by
  have mono : Monotonic fun n S _ => ∀ [NeZero n], OneWayFamily (unif (Tuples n ⌈(n : ℝ) ^ σ⌉₊ k)) (localFunction P) S (1 / 2) :=
    fun _ _ _ _ _ h le _ _ A small => h A (small.mono le)
  obtain ⟨n, oneWay, pos⟩ := (Eventually.and (Level.polynomially hard mono 0) (eventually_gt_atTop 0)).exists
  have : NeZero n := ⟨pos.ne'⟩
  exact somePredicateHides_of_hidden (not_constant_of_oneWay oneWay) long le_rfl one_half_pos
    ((Hardness.holds_of_level hard mono).imp fun _ _ oneWay => secretIsHidden_of_oneWay oneWay)

/-- So does problem (b). -/
theorem SparseLpnIsHard.somePredicateHides (hard : SparseLpnIsHard hardness.level k σ μ) (arity : 1 ≤ k) (long : 1 < σ)
    (nonneg : 0 ≤ μ) (below : μ < 1 / 2) : hardness.SomePredicateHides :=
  somePredicateHides_of_hidden (P := fun z : Str k => ∑ j, z j) ⟨0, Pi.single ⟨0, arity⟩ 1, by simp⟩ long nonneg below <|
    (Hardness.holds_of_level hard fun _ _ _ _ _ h le _ _ A small => h A (small.mono le)).imp fun _ _ hard =>
      secretIsHidden_of_sparseLpn hard

end NashFromLpn
