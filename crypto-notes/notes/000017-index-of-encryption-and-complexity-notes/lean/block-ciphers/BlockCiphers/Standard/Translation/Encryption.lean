import BlockCiphers.Standard.Encryption
import Bridges.ThreeXors.Conclusions
import Shared.Cryptography.Monotonic

/-! # PKE(β) from the schemes of *Three XORs*

Translating an attacker triples its size. We pay for that, and for all rounding, by running the scheme at a power of the security
parameter. -/

noncomputable section
namespace BlockCiphers.Standard
open Complexity Cryptography Filter Real

variable {β γ : ℝ}

/-- Security passes to smaller attackers. -/
theorem ccaEncryptionExists_of_le {S T : ℕ → ℕ} (h : CCAEncryptionExists (AtSize T)) (le : ∀ᶠ t in atTop, 0 < S t ∧ S t ≤ T t) :
    CCAEncryptionExists (AtSize S) :=
  let ⟨p, s, c, E, efficient, secure⟩ := h
  ⟨p, s, c, E, efficient, secure.of_le (fun _ _ _ _ _ h hS hε => ⟨h.1.mono hε, h.2.mono hS hε⟩) le⟩

private theorem tendsto_logb : Tendsto (fun t : ℕ => logb 2 t) atTop atTop :=
  (tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

theorem PKE.mono (h : PKE γ) (le : β ≤ γ) : PKE β :=
  ccaEncryptionExists_of_le h <| (tendsto_logb.eventually_ge_atTop 1).mono fun _ one =>
    ⟨Nat.ceil_pos.2 (by positivity), Nat.ceil_mono (rpow_le_rpow_of_exponent_le one_le_two (rpow_le_rpow_of_exponent_le one le))⟩

/-- For β > 1 the scheme is secure against every polynomial. -/
theorem PKE.polynomially (h : PKE β) (one : 1 < β) : CCAEncryptionExists Polynomially := by
  obtain ⟨p, s, l, E, efficient, secure⟩ := h
  refine ⟨p, s, l, E, efficient, fun c => secure.of_le (fun _ _ _ _ _ h hS hε => ⟨h.1.mono hε, h.2.mono hS hε⟩) ?_⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_logb.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (sub_pos.2 one)).comp tendsto_logb).eventually_ge_atTop (c : ℝ)] with t pos log_pos large
  refine ⟨by positivity, Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))⟩
  rw [Function.comp_apply, rpow_sub_one log_pos.ne', le_div_iff₀ log_pos] at large
  rwa [← logb_le_iff_le_rpow one_lt_two (by positivity), Nat.cast_pow, logb_pow]

/-- A constant factor in the number of bits of security does not matter. -/
theorem pke_of_scheme {E : ℕ → ThreeXors.Scheme} (key : ThreeXors.PolyTime _ _ fun t => (E t).key)
    (encrypt : ThreeXors.PolyTime _ _ fun t => (E t).enc) (decrypt : ThreeXors.PolyTime _ _ fun t => (E t).dec) (pos : 0 < β)
    {κ : ℝ} (κ_pos : 0 < κ) (secure : ∀ᶠ t : ℕ in atTop, ∃ T : ℕ, (2 : ℝ) ^ (κ * logb 2 t ^ β) ≤ T ∧ (E t).CCA T) : PKE β := by
  obtain ⟨d, d_pos, doubles⟩ : ∃ d : ℕ, 0 < d ∧ 2 ≤ κ * (d : ℝ) ^ β := ((eventually_gt_atTop 0).and
    ((((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop κ_pos).eventually_ge_atTop 2)).exists
  refine ⟨_, _, _, _, Bridges.isEfficient_toEncryption key encrypt decrypt (PTime.self.powConst d), ?_⟩
  filter_upwards [(tendsto_pow_atTop (α := ℕ) d_pos.ne').eventually secure,
    ((tendsto_rpow_atTop pos).comp tendsto_logb).eventually_ge_atTop 2, tendsto_logb.eventually_ge_atTop 0]
    with t ⟨T, large, secure⟩ (two : 2 ≤ logb 2 t ^ β) nonneg
  refine Bridges.secure_of_cca secure (Nat.ceil_pos.2 (by positivity)) ((Nat.cast_le (α := ℝ)).1 (le_trans ?_ large))
  rw [Nat.cast_pow, logb_pow, mul_rpow d.cast_nonneg nonneg]
  beta_reduce
  generalize logb 2 t ^ β = L at two
  have four : (4 : ℝ) ≤ 2 ^ L := le_trans (by norm_num) (rpow_le_rpow_of_exponent_le one_le_two two)
  calc ((3 * ⌈(2 : ℝ) ^ L⌉₊ : ℕ) : ℝ) ≤ 2 ^ L * 2 ^ L := by
        push_cast
        nlinarith [Nat.ceil_lt_add_one (a := (2 : ℝ) ^ L) (by positivity)]
    _ ≤ _ := by
        rw [← rpow_add two_pos]
        exact rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

theorem pke_of_encryptionExists (pos : 0 < β) (h : ThreeXors.EncryptionExists fun _ t => ⌈(2 : ℝ) ^ logb 2 t ^ β⌉₊) : PKE β :=
  let ⟨_, key, encrypt, decrypt, secure⟩ := h
  pke_of_scheme key encrypt decrypt pos one_pos <|
    (eventually_atTop.2 (secure 0)).mono fun _ h => ⟨_, by rw [one_mul]; exact Nat.le_ceil _, h⟩

/-- The form with a fraction a/b for β, in which logarithms are rounded down. -/
theorem pke_of_encryption {a b : ℕ} (h : ThreeXors.Encryption a b) (a_pos : 0 < a) (b_pos : 0 < b) : PKE (a / b) := by
  obtain ⟨E, N, key, encrypt, decrypt, secure⟩ := h
  have pos : (0 : ℝ) < a / b := by positivity
  refine pke_of_scheme key encrypt decrypt pos (κ := 1 / (2 * 2 ^ (a / b : ℝ))) (by positivity) ?_
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with t late two
  have one : (1 : ℝ) ≤ t.log2 := by exact_mod_cast (Nat.le_log2 (by omega)).2 two
  have rounded : logb 2 t ≤ 2 * t.log2 := by
    have := Nat.lt_floor_add_one (logb (2 : ℕ) t)
    rw [natFloor_logb_natCast, ← Nat.log2_eq_log_two, Nat.cast_ofNat] at this
    linarith
  refine ⟨_, ?_, secure t late ⌊(t.log2 : ℝ) ^ (a / b : ℝ)⌋₊ ((Nat.cast_le (α := ℝ)).1 ?_)⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast]
    refine rpow_le_rpow_of_exponent_le one_le_two (le_trans ?_ (Nat.div_two_lt_floor (one_le_rpow one pos.le)).le)
    have power := rpow_le_rpow (logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ t))) rounded pos.le
    rw [mul_rpow zero_le_two (by positivity)] at power
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  · push_cast
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) b).trans_eq ?_
    rw [← rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity), rpow_natCast]

/-- If the scheme exists for all fractions below γ, then it exists for all real numbers below γ. -/
theorem pke_of_fractions (h : ∀ a b : ℕ, 0 < b → (a / b : ℝ) < γ → ThreeXors.Encryption a b) (pos : 0 < γ) (lt : β < γ) :
    PKE β := by
  obtain ⟨q, above, below⟩ := exists_rat_btwn (max_lt pos lt)
  obtain ⟨q_pos, above⟩ := max_lt_iff.1 above
  lift q to ℚ≥0 using Rat.cast_nonneg.1 q_pos.le
  have fraction : ((q : ℚ) : ℝ) = q.num / q.den := by rw [Rat.cast_nnratCast, NNRat.cast_def]
  rw [fraction] at q_pos above below
  exact (pke_of_encryption (h _ _ q.den_pos below) (Nat.pos_of_ne_zero fun zero => by simp [zero] at q_pos) q.den_pos).mono above.le

theorem pke_of_forall (h : ∀ a b, 0 < b → ThreeXors.Encryption a b) (β : ℝ) : PKE β :=
  pke_of_fractions (γ := |β| + 1) (fun a b pos _ => h a b pos) (by positivity) (by linarith [le_abs_self β])

end BlockCiphers.Standard
