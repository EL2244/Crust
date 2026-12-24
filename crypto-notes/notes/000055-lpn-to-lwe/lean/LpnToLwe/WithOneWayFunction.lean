import LpnToLwe.Errors.Hypothesis
import LpnToLwe.LPN.Hardness
import LpnToLwe.Matching.Reader
import LpnToLwe.Shares.Dimensions
import LpnToLwe.Shares.ShortSeeds

/-!
# A power of `n` from a one-way function

Section 17. The one-way function gives seeds of polylogarithmic length, and the matching reader reads such seeds at the
cost of a fixed power of the modulus. So for every `z > 0`, and a modulus that is a small enough power of `n`, the
readers and the generator have sizes below `Z = n ^ z`. The constructions end in a hard system of length `Z ^ E` and
noise level `1 / Z`. Since `E` does not depend on `z`, we can make this length less than `n`.
-/

noncomputable section
namespace LpnToLwe
open Filter Real

variable {φ z : ℝ}

/-- The matching reader has size `n ^ z` if the modulus is a small enough power of `n`. -/
theorem small_matchingReaders (B : ℕ) (hz : 0 < z) : ∃ c : ℝ, 0 < c ∧ c < z ∧ ∀ᶠ n : ℕ in atTop,
    ∀ J : ℕ, (2 : ℝ) ^ J ≤ (n : ℝ) ^ c → ∀ (β : Type) [Fintype β] [DecidableEq β], Fintype.card β ≤ Nat.log 2 n ^ B →
      ∃ ρ : LinearReader (ZMod (2 ^ J)) β (ZMod 3),
        ρ.toReader.size ≤ ⌈(n : ℝ) ^ z⌉₊ ∧ ρ.toReader.Fits (3 * 2 ^ J) 2 := by
  obtain ⟨E, hE, reader⟩ := matchingReader B
  obtain ⟨c, pos, rfl⟩ : ∃ c, 0 < c ∧ (E + 1) * c = z := ⟨z / (E + 1), by positivity, by field_simp⟩
  refine ⟨c / 2, by positivity, by nlinarith, ?_⟩
  have checks : ∀ᶠ n : ℕ in atTop, 3 * (n : ℝ) ^ (c / 2) ≤ (n : ℝ) ^ c := by growth
  filter_upwards [reader c pos, checks, eventually_ge_atTop 1] with n reader checks one J hJ β _ _ short
  have odd : IsUnit (3 : ZMod (2 ^ J)) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 3 (2 ^ J)).2 (Nat.Coprime.pow_right J (by decide))
  obtain ⟨ρ, size, fits⟩ := reader _ odd β
    ((Nat.cast_le.2 short).trans (by push_cast; gcongr; exact natLog_two_le_logb n))
    (3 * 2 ^ J) (by push_cast; linarith)
  exact ⟨ρ, Nat.cast_le.1 <| size.trans <|
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) (by linarith)).trans (Nat.le_ceil _), fits⟩

/-- LPN in the dimensions `Z ^ (r e)` has the noise rates `Z ^ (-e)` or less. -/
theorem LPNHard.powers (h : LPNHard φ) {r : ℕ} (hr : 1 ≤ r * φ) (hz : 0 < z) (c : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ Z : ℕ, (n : ℝ) ^ z ≤ Z → ∀ e : ℕ, 0 < e → ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 / (Z : ℝ) ^ e ∧
      HardLPN (n ^ c) (1 / (n : ℝ) ^ c) (Z ^ (r * e)) (n ^ c) η := by
  filter_upwards [h.eventually hz c, eventually_ge_atTop 1] with n hard one Z large e he
  have pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hr)
  refine ⟨_, by positivity, ?_, hard _ (large.trans (Nat.cast_le.2 (Nat.le_self_pow (Nat.mul_pos pos he).ne' Z)))⟩
  rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul Z.cast_nonneg, one_div, ← rpow_natCast, ← rpow_neg Z.cast_nonneg]
  exact rpow_le_rpow_of_exponent_le ((one_le_rpow (Nat.one_le_cast.2 one) hz.le).trans large)
    (by push_cast; nlinarith [e.cast_nonneg (α := ℝ)])

/-- With polylogarithmic seeds and logarithmically many shares, halving costs `2 ^ O((log log n)²)`. -/
theorem halving_is_cheap (B : ℕ) (hz : 0 < z) : ∀ᶠ n : ℕ in atTop,
    (Nat.log 2 n ^ B + 1) ^ 7 * (2048 * Nat.log 2 n ^ B) ^ (18 * (Nat.log 2 (Nat.log 2 n) + 8)) ≤ ⌈(n : ℝ) ^ z⌉₊ := by
  have bound : ∀ᶠ n : ℕ in atTop, Nat.log 2 n ^ Nat.log 2 (Nat.log 2 n) ^ 2 ≤ ⌈(n : ℝ) ^ z⌉₊ := by growth
  have exponent (A : ℕ) : ∀ᶠ m : ℕ in atTop, A * (7 + 18 * (m + 8)) ≤ m ^ 2 := by growth
  have log := Nat.tendsto_log_atTop one_lt_two
  filter_upwards [bound, log.eventually (log.eventually (exponent (B + 1))), log.eventually (eventually_ge_atTop 2048)]
    with n bound exponent large
  have pos : 0 < Nat.log 2 n ^ B := Nat.pow_pos (by omega)
  have base : 2048 * Nat.log 2 n ^ B ≤ Nat.log 2 n ^ (B + 1) := by rw [pow_succ']; gcongr
  refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) exponent).trans bound)
  rw [pow_mul _ (B + 1), pow_add _ 7]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left base _)

/-- The index of one of `n ^ a` equations has fewer than `log² n` bits. -/
theorem indexBits_lt {n a : ℕ} (large : a + 16 ≤ Nat.log 2 n) : Nat.log 2 (n ^ a) + 1 < Nat.log 2 n ^ 2 := by
  have := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le a)
  rw [← pow_mul, Nat.log_pow one_lt_two, Nat.succ_eq_add_one] at this
  linarith only [this, large, a.zero_le, Nat.mul_le_mul_left (Nat.log 2 n) large]

/-- The scale for `n ^ a` equations. -/
abbrev scale (n a J Z : ℕ) : Scale := { J, M := n ^ a, N := n ^ (a + 1), Z, ε := 1 / (n : ℝ) ^ ((a + 1) * 6) }

/-- The two assumptions supply everything within `Z = n ^ z`, if the modulus is at most a small enough `n ^ c`. The
constant `c` does not depend on the number of equations. -/
theorem exists_supply (lpn : LPNHard φ) (oneWay : WeakSubexponentialOneWay) {r : ℕ} (hr : 1 ≤ r * φ) (hz : 0 < z) :
    ∃ c : ℝ, 0 < c ∧ c < z ∧ ∀ a : ℕ, ∀ᶠ n : ℕ in atTop, ∀ J : ℕ, (2 : ℝ) ^ J ≤ (n : ℝ) ^ c → 2 ^ J ≤ n →
      ∃ s : Supply r, s.toScale = scale n a J ⌈(n : ℝ) ^ z⌉₊ := by
  obtain ⟨B, hB, generator⟩ := oneWay.generators
  obtain ⟨c, hc, below, reader⟩ := small_matchingReaders (B + 2) hz
  refine ⟨c, hc, below, fun a => ?_⟩
  have gap : ∀ᶠ n : ℕ in atTop, 128 * (n : ℝ) ^ c ≤ (n : ℝ) ^ z := by growth
  have polylog : ∀ᶠ n : ℕ in atTop, Nat.log 2 n ^ B ≤ ⌈(n : ℝ) ^ z⌉₊ := by growth
  have negligible (e : ℕ) : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ z⌉₊ ≤ 1 / (n : ℝ) ^ e := by growth
  filter_upwards [gap, polylog, halving_is_cheap B hz, reader, lpn.powers hr hz ((a + 1) * 6),
    generator ((a + 1) * 6) (by omega), negligible ((a + 1) * 6), eventually_ge_atTop 2,
    (Nat.tendsto_log_atTop one_lt_two).eventually (eventually_ge_atTop (a + 16))]
    with n gap polylog cheap reader lpn generator negligible two large J hJ modulus
  have above := Nat.le_ceil ((n : ℝ) ^ z)
  generalize ⌈(n : ℝ) ^ z⌉₊ = Z at *
  have digits : J ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two modulus
  have seeds : J + 16 ≤ Nat.log 2 n ^ 2 :=
    le_trans (by omega) ((Nat.mul_le_mul_left (Nat.log 2 n) (show 2 ≤ Nat.log 2 n by omega)).trans (sq _).ge)
  have square : Nat.log 2 n ^ 2 ≤ Nat.log 2 n ^ B := Nat.pow_le_pow_right (by omega) hB
  have rowBits := (indexBits_lt large).trans_le square
  have samples : n ^ (a + 1) ≤ (n ^ (a + 1)) ^ 6 := Nat.le_self_pow (by omega) _
  rw [pow_mul n] at lpn generator
  refine ⟨{
    toScale := scale n a J Z, space := Nat.log 2 n ^ B, time := Nat.log 2 n ^ B
    lpn := fun e he => (lpn Z above e he).imp fun _ h => ⟨h.1, h.2.1, h.2.2.fewer samples⟩
    generator := fun κ _ few => generator κ (few.trans samples)
    rowReader := ?rowReader
    seedReader := reader J hJ _ ?seedBits
    halving := ⟨Nat.log 2 (Nat.log 2 n) + 8, by omega, ?shares, cheap⟩
    long := seeds.trans square
    modulus := Nat.cast_le.1 (le_trans (by push_cast; linarith only [hJ, gap]) above)
    space_le := polylog, time_le := polylog, negligible
    r_pos := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hr) }, rfl⟩
  case rowReader =>
    obtain ⟨ρ, size, fits⟩ := reader J hJ (Fin (Nat.log 2 (n ^ a) + 1))
      ((Fintype.card_fin _).trans_le (rowBits.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))
    exact ⟨_, ρ.toReader, (Nat.lt_pow_succ_log_self one_lt_two _).le,
      Nat.mul_le_mul (Nat.pow_log_le_self 2 (Nat.pow_pos (by omega)).ne') two, rowBits.trans_le polylog, size,
      fun g hg => (fits g hg).mono (Nat.le_mul_of_pos_left _ three_pos) le_rfl⟩
  case seedBits =>
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← add_mul, add_comm B, pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  case shares =>
    have := Nat.lt_pow_succ_log_self one_lt_two (Nat.log 2 n)
    show J + 4 ≤ _
    rw [pow_add]
    omega

/-- **Section 17.2.** The hypothesis of Proposition 11.1 holds for all powers of two up to a power of `n`. -/
theorem smallErrors_of_oneWay (hφ : 0 < φ) (lpn : LPNHard φ) (oneWay : WeakSubexponentialOneWay) :
    ∃ c : ℝ, 0 < c ∧ SmallErrorsAreHardUpTo fun n => n ^ c := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 1 ≤ r * φ := (exists_nat_ge (1 / φ)).imp fun _ => (div_le_iff₀ hφ).1
  -- The exponent `E` of the length depends only on `φ`. Choose `z` after it, and `c` after `z`.
  obtain ⟨E, system⟩ := scalable_system (r := r) 1
  obtain ⟨z, hz, tiny, proper⟩ : ∃ z : ℝ, 0 < z ∧ z * E < 1 ∧ z ≤ 1 :=
    ⟨1 / (E + 1), by positivity, by rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith,
      (div_le_one (by positivity)).2 (by simp)⟩
  have short : ∀ᶠ n : ℕ in atTop, ⌈(n : ℝ) ^ z⌉₊ ^ E < n := by growth
  obtain ⟨c, hc, below, supply⟩ := exists_supply lpn oneWay hr hz
  have le_self {n : ℕ} (one : 1 ≤ n) {e : ℝ} (he : e ≤ 1) : (n : ℝ) ^ e ≤ n :=
    rpow_le_self_of_one_le (Nat.one_le_cast.2 one) he
  refine ⟨c, hc, fun J hJ => ?_⟩
  have modulus : ∀ᶠ n : ℕ in atTop, 2 ^ J n ≤ n := by
    filter_upwards [hJ, eventually_ge_atTop 1] with n hJ one
    exact_mod_cast hJ.trans (le_self one (below.le.trans proper))
  refine ⟨⟨z, hz, fun δ hδ a => ?_⟩, modulus⟩
  filter_upwards [hJ, modulus, short, supply a, eventually_ge_atTop 1] with n hJ modulus short supply one
  obtain ⟨s, eq⟩ := supply _ hJ modulus
  have hard : s.Z ^ E ≤ s.N → s.HasHardSystem (s.Z ^ E) (1 / (s.Z : ℝ) ^ 1) := system s
  rw [eq] at hard
  obtain ⟨κ, _, ρ, length, hard, noise, light⟩ := hard (short.le.trans (Nat.le_self_pow a.succ_ne_zero n))
  refine ⟨0, by push_cast; positivity, HasHardSystem.hasSmallErrors ⟨κ, _, ρ, length.trans (Nat.le_sub_one_of_lt short),
    hard.mono (Nat.pow_le_pow_right one a.le_succ) ?_, noise.mono ?_, light⟩ (by positivity)⟩
  · have cube : (⌈(n : ℝ) ^ z⌉₊ : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.ceil_le.2 (le_self one proper))) 3
    have spare : 1 / (n : ℝ) ^ ((a + 1) * 6) ≤ 1 / (n : ℝ) ^ ((a + 2) * 2) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (Nat.one_le_cast.2 one) (by omega))
    calc ((n ^ (a + 1) : ℕ) : ℝ) * (⌈(n : ℝ) ^ z⌉₊ ^ 3 * (1 / (n : ℝ) ^ ((a + 1) * 6)))
      _ ≤ (n ^ (a + 1) : ℕ) * (n ^ 3 * (1 / (n : ℝ) ^ ((a + 2) * 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul cube spare (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = _ := by push_cast; field_simp; ring
  · rw [pow_one, rpow_neg n.cast_nonneg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)

end LpnToLwe
