import Proof.Derive.Tight
import Proof.ByteCoins

/-! # The exponents as decimals

An inequality between a fraction and 2^(-m/d) is one between natural numbers after raising to the power d. -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

theorem rpow_neg_div_pow (m : ℕ) {d : ℕ} (hd : d ≠ 0) : ((2 : ℝ) ^ (-((m : ℝ) / d))) ^ d = 1 / 2 ^ m := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, div_mul_cancel₀ _ this,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

theorem div_le_rpow {a b m : ℕ} {e : ℝ} (he : e = m / 1000) (h : 0 < b ∧ a ^ 1000 * 2 ^ m ≤ b ^ 1000) :
    (a : ℝ) / b ≤ 2 ^ (-e) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast h.1
  refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) (by positivity) ?_
  have := rpow_neg_div_pow m (d := 1000) (by norm_num)
  rw [Nat.cast_ofNat, ← he] at this
  rw [this, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h.2

theorem rpow_le_div {a b m : ℕ} {e : ℝ} (he : e = m / 1000) (h : 0 < b ∧ b ^ 1000 ≤ a ^ 1000 * 2 ^ m) :
    2 ^ (-e) ≤ (a : ℝ) / b := by
  have hb : (0 : ℝ) < b := by exact_mod_cast h.1
  refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) (by positivity) ?_
  have := rpow_neg_div_pow m (d := 1000) (by norm_num)
  rw [Nat.cast_ofNat, ← he] at this
  rw [this, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h.2

/-- a / b lies between 2^(-(m + 1)/1000) and 2^(-m/1000). -/
theorem div_mem {a b m : ℕ} {e e' : ℝ} (he : e = m / 1000 ∧ e' = (m + 1 : ℕ) / 1000)
    (h : 0 < b ∧ a ^ 1000 * 2 ^ m ≤ b ^ 1000 ∧ b ^ 1000 ≤ a ^ 1000 * 2 ^ (m + 1)) :
    (a : ℝ) / b ∈ Set.Icc (2 ^ (-e')) (2 ^ (-e)) :=
  ⟨rpow_le_div he.2 ⟨h.1, h.2.2⟩, div_le_rpow he.1 ⟨h.1, h.2.1⟩⟩

theorem nat_mem {a m : ℕ} {e e' : ℝ} (he : e = m / 1000 ∧ e' = (m + 1 : ℕ) / 1000)
    (h : 0 < a ∧ 1 ^ 1000 * 2 ^ m ≤ a ^ 1000 ∧ a ^ 1000 ≤ 1 ^ 1000 * 2 ^ (m + 1)) :
    (a : ℝ) ∈ Set.Icc (2 ^ e) (2 ^ e') := by
  obtain ⟨h1, h2⟩ := div_mem he h
  have ha : (0 : ℝ) < a := by exact_mod_cast h.1
  rw [Real.rpow_neg (by norm_num), Nat.cast_one, one_div, inv_le_inv₀ (by positivity) (by positivity)] at h1 h2
  exact ⟨h2, h1⟩

/-- |a / b - 1| by subtraction of natural numbers. -/
theorem abs_div_sub_one {a b : ℕ} (hb : 0 < b) : |(a : ℝ) / b - 1| = ((a - b) + (b - a) : ℕ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_sub_one hb'.ne', abs_div, abs_of_pos hb']
  congr 1
  rcases le_total a b with h | h
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith), neg_sub]
  · have : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

theorem dev_le {f n t lo hi m : ℕ} {e : ℝ} (he : e = m / 1000) (hl : lo ≤ f) (hh : f ≤ hi)
    (h : 0 < t ∧ max (hi * n - t) (t - lo * n) ^ 1000 * 2 ^ m ≤ t ^ 1000) :
    |(f : ℝ) * n / t - 1| ≤ 2 ^ (-e) := by
  rw [← Nat.cast_mul, abs_div_sub_one h.1]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)) (div_le_rpow he h)
  have := Nat.mul_le_mul_right n hl
  have := Nat.mul_le_mul_right n hh
  omega

variable {C : Curve}

/-- The size of the trace. -/
abbrev tau (C : Curve) : ℕ := (trace C).natAbs

theorem trace_eq_tau (h : 0 < trace C) : (trace C : ℝ) = tau C := by
  rw [Nat.cast_natAbs, abs_of_pos h]

theorem Consts.fibre_bounds (k : Consts C) (hT : 0 < trace C) {P : C.Point} (h : P ≠ 0) (hB : ¬k.IsP0 P) :
    C.p - 1 ≤ fibre k.mapMixed P ∧ fibre k.mapMixed P ≤ C.p - 1 + 2 * tau C := by
  have := k.fibre_mapCore_ge h; have := k.fibre_mapCore_le_of_not_isP0 h hB; have := C.three_lt_p
  rw [Consts.fibre_mapMixed]; unfold tau; omega

theorem success_le_rpow (k : Consts C) {m : ℕ} {e : ℝ} (he : e = m / 1000)
    (h : 0 < 2 * C.p ∧ (2 * tau C + 1) ^ 1000 * 2 ^ m ≤ (2 * C.p) ^ 1000) {P : C.Point} (h0 : P ≠ 0)
    (hB : ¬k.IsP0 P) : |(#{c | (k.sampleMixed P c).isSome} : ℝ) / (2 * C.p) - 1 / 2| ≤ 2 ^ (-e) :=
  (k.success_le h0 hB).trans (by simpa [Nat.cast_natAbs] using div_le_rpow he h)

variable [C.Layout]

theorem fibre_derive (k : Consts C) (P : C.Point) : fibre (derive k) P = fibre (fromBytes k.mapMixed) P := by
  unfold fibre
  exact card_bijective halves halves_bijective fun b => by simp only [mem_filter, mem_univ, true_and]; rfl

theorem card_input : Fintype.card (Input C) = (pads C * 2 ^ C.bits) ^ 2 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_bytes, sq]

/-- On bytes, every point but the identity and P0: the doubled values move the count by at most 6 each,
for each value of the top bits. -/
theorem fibre_derive_bounds (k : Consts C) (hT : 0 < trace C) {P : C.Point} (h : P ≠ 0) (hB : ¬k.IsP0 P) :
    pads C ^ 2 * (C.p - 1) ≤ fibre (derive k) P ∧
      fibre (derive k) P ≤ pads C ^ 2 * (C.p - 1 + 2 * tau C + 6 * excess C) := by
  obtain ⟨l, u⟩ := fibre_fromBytes k.mapMixed P (fun a => k.fibre_fix_left_two a hB) fun b => k.fibre_fix_right_two b hB
  obtain ⟨l', u'⟩ := k.fibre_bounds hT h hB
  rw [fibre_derive]
  exact ⟨(Nat.mul_le_mul_left _ l').trans l, u.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right u' _))⟩

theorem tv_toField_pair_eq (h2 : (2 ^ C.bits) ^ 2 ≤ 2 * C.p ^ 2) :
    tv (fun b : Bytes C × Bytes C => (toField b.1, toField b.2))
      = (((C.p - excess C) ^ 2 * ((2 ^ C.bits) ^ 2 - C.p ^ 2) : ℕ) : ℝ) / (C.p ^ 2 * (2 ^ C.bits) ^ 2 : ℕ) := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have h1 : excess C ≤ C.p := by have := two_pow_lt (C := C); unfold excess; omega
  rw [tv_toField_pair h2]
  push_cast [Nat.cast_sub h1, Nat.cast_sub (Nat.pow_le_pow_left C.p_upper.le 2)]
  field_simp

/-! ## P-384 -/

theorem trace_384 : (trace P384 : ℝ) ∈ Set.Icc (2 ^ (189.823 : ℝ)) (2 ^ (189.824 : ℝ)) :=
  trace_eq_tau (C := P384) (by decide +kernel) ▸ nat_mem (m := 189823) (by norm_num) (by decide +kernel)

theorem trace_div_384 : (trace P384 : ℝ) / P384.p ∈ Set.Icc (2 ^ (-194.177 : ℝ)) (2 ^ (-194.176 : ℝ)) :=
  trace_eq_tau (C := P384) (by decide +kernel) ▸ div_mem (m := 194176) (by norm_num) (by decide +kernel)

/-- The two reduced halves are at this distance from a uniform pair of field elements. -/
theorem bias_384 : tv (fun b : Bytes P384 × Bytes P384 => (toField b.1, toField b.2))
    ∈ Set.Icc (2 ^ (-255 : ℝ)) (2 ^ (-254.999 : ℝ)) := by
  rw [tv_toField_pair_eq (by decide +kernel)]
  exact div_mem (m := 254999) (by norm_num) (by decide +kernel)

/-- On pairs of field elements, every point but the identity and P0. -/
theorem pointwise_field_384 {P : P384.Point} (h : P ≠ 0) (hB : ¬k384.toConsts.IsP0 P) :
    |(fibre k384.toConsts.mapMixed P : ℝ) * P384.n / (P384.p ^ 2 : ℕ) - 1| ≤ 2 ^ (-194.176 : ℝ) :=
  have := Consts.fibre_bounds _ (by decide +kernel) h hB
  dev_le (m := 194176) (by norm_num) this.1 this.2 (by decide +kernel)

/-- The same on bytes. -/
theorem pointwise_bytes_384 {P : P384.Point} (h : P ≠ 0) (hB : ¬k384.toConsts.IsP0 P) :
    |(fibre (derive k384.toConsts) P : ℝ) * P384.n / Fintype.card (Input P384) - 1| ≤ 2 ^ (-194.176 : ℝ) := by
  rw [card_input]
  have := fibre_derive_bounds _ (by decide +kernel) h hB
  exact dev_le (m := 194176) (by norm_num) this.1 this.2 (by decide +kernel)

/-- One try of the inverse. -/
theorem success_decimal_384 {P : P384.Point} (h : P ≠ 0) (hB : ¬k384.toConsts.IsP0 P) :
    |(#{c | (k384.toConsts.sampleMixed P c).isSome} : ℝ) / (2 * P384.p) - 1 / 2| ≤ 2 ^ (-194.176 : ℝ) :=
  success_le_rpow _ (m := 194176) (by norm_num) (by decide +kernel) h hB

/-! ## P-521 -/

theorem trace_521 : (trace P521 : ℝ) ∈ Set.Icc (2 ^ (258.506 : ℝ)) (2 ^ (258.507 : ℝ)) :=
  trace_eq_tau (C := P521) (by decide +kernel) ▸ nat_mem (m := 258506) (by norm_num) (by decide +kernel)

theorem trace_div_521 : (trace P521 : ℝ) / P521.p ∈ Set.Icc (2 ^ (-262.494 : ℝ)) (2 ^ (-262.493 : ℝ)) :=
  trace_eq_tau (C := P521) (by decide +kernel) ▸ div_mem (m := 262493) (by norm_num) (by decide +kernel)

/-- The two reduced halves are at this distance from a uniform pair of field elements. -/
theorem bias_521 : tv (fun b : Bytes P521 × Bytes P521 => (toField b.1, toField b.2))
    ∈ Set.Icc (2 ^ (-520.001 : ℝ)) (2 ^ (-520 : ℝ)) := by
  rw [tv_toField_pair_eq (by decide +kernel)]
  exact div_mem (m := 520000) (by norm_num) (by decide +kernel)

/-- On pairs of field elements, every point but the identity and P0. -/
theorem pointwise_field_521 {P : P521.Point} (h : P ≠ 0) (hB : ¬k521.toConsts.IsP0 P) :
    |(fibre k521.toConsts.mapMixed P : ℝ) * P521.n / (P521.p ^ 2 : ℕ) - 1| ≤ 2 ^ (-262.493 : ℝ) :=
  have := Consts.fibre_bounds _ (by decide +kernel) h hB
  dev_le (m := 262493) (by norm_num) this.1 this.2 (by decide +kernel)

/-- The same on bytes. -/
theorem pointwise_bytes_521 {P : P521.Point} (h : P ≠ 0) (hB : ¬k521.toConsts.IsP0 P) :
    |(fibre (derive k521.toConsts) P : ℝ) * P521.n / Fintype.card (Input P521) - 1| ≤ 2 ^ (-262.493 : ℝ) := by
  rw [card_input]
  have := fibre_derive_bounds _ (by decide +kernel) h hB
  exact dev_le (m := 262493) (by norm_num) this.1 this.2 (by decide +kernel)

/-- One try of the inverse. -/
theorem success_decimal_521 {P : P521.Point} (h : P ≠ 0) (hB : ¬k521.toConsts.IsP0 P) :
    |(#{c | (k521.toConsts.sampleMixed P c).isSome} : ℝ) / (2 * P521.p) - 1 / 2| ≤ 2 ^ (-262.493 : ℝ) :=
  success_le_rpow _ (m := 262493) (by norm_num) (by decide +kernel) h hB

end HashToGroup.Proof
