import AlekhnovichSize.Count
import AlekhnovichSize.Tightness.Scheme

/-!
# The constant can be attained (Remark A.12)

Follow the count, with a little room in each of its three requirements. There are `t = γ λ` errors, syndromes of `k = A λ²`
bits, and at most `B √λ` vectors on each side. The KEM is secure if `γ > 1`. Two vectors meet in at most `θ` positions on average
if `γ² < 2 θ A`, and the table then carries the key if `B² C(θ) > 1`. The size is about `2 A B λ^(5/2)`.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Filter Real Topology

namespace Tightness
variable {γ θ A B ε : ℝ}

/-- The number `t` of errors. -/
def weight (γ : ℝ) (lam : ℕ) : ℕ := ⌈γ * lam⌉₊

/-- The length `k` of a syndrome. -/
def length (A : ℝ) (lam : ℕ) : ℕ := ⌈A * (lam : ℝ) ^ 2⌉₊

abbrev exchange (γ A : ℝ) (lam ℓ : ℕ) : Exchange := .square (length A lam) ℓ ℓ (weight γ lam)

private theorem eventually_sparse (γ0 : 0 < γ) (A0 : 0 < A) :
    ∀ᶠ lam in atTop, 0 < weight γ lam ∧ 2 * weight γ lam ≤ length A lam := by growth

/-! ## Security -/

private theorem eventually_quadratic (γ0 : 0 < γ) (A0 : 0 < A) :
    ∃ C : ℕ, ∀ᶠ lam in atTop, weight γ lam ^ 2 ≤ C * length A lam ∧ 2 * length A lam ≤ C * weight γ lam ^ 2 := by
  have bound {f g : ℕ → ℕ} (h : (fun n => (f n : ℝ)) =O[atTop] fun n => (g n : ℝ)) :
      ∀ᶠ C : ℕ in atTop, ∀ᶠ n in atTop, f n ≤ C * g n := by
    obtain ⟨c, hc⟩ := h.bound
    refine (eventually_ge_atTop ⌈c⌉₊).mono fun C large => hc.mono fun n le => ?_
    simp only [Real.norm_natCast] at le
    exact_mod_cast le.trans (mul_le_mul_of_nonneg_right (Nat.ceil_le.1 large) (Nat.cast_nonneg _))
  obtain ⟨C, h₁, h₂⟩ := ((bound (f := (weight γ · ^ 2)) (g := length A) (by growth)).and
    (bound (f := (2 * length A ·)) (g := (weight γ · ^ 2)) (by growth))).exists
  exact ⟨C, h₁.and h₂⟩

/-- With `γ λ` errors for some `γ > 1`, the KEM has `λ` bits of security, whatever its code. -/
theorem eventually_achieves (optimal : PrangeOptimal) (γ1 : 1 < γ) (A0 : 0 < A) (B0 : 0 < B) :
    ∀ᶠ lam : ℕ in atTop, ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ B * √lam → ∀ (encode : Str lam → _) decode, HasCirc decode (lam ^ 15) →
      (usualKEM (exchange γ A lam ℓ) encode decode).Achieves lam 16 := by
  have γ0 := one_pos.trans γ1
  obtain ⟨gap, gap0, hgap⟩ : ∃ gap : ℝ, 0 < gap ∧ γ = 1 + 2 * gap := ⟨(γ - 1) / 2, by linarith, by ring⟩
  obtain ⟨C, quadratic⟩ := eventually_quadratic γ0 A0
  filter_upwards [quadratic, eventually_sparse γ0 A0,
    (show Tendsto (weight γ) atTop atTop by growth).eventually (optimal C (gap / γ) (by positivity)),
    show ∀ᶠ lam : ℕ in atTop, 10 ≤ lam ∧ lam ≤ length A lam ∧ length A lam + length A lam ≤ lam ^ 3 by growth,
    show ∀ᶠ lam : ℕ in atTop, 4 * (weight γ lam * (B * √lam)) ≤ length A lam by growth,
    show ∀ᶠ lam : ℕ in atTop, 50000 * ((lam : ℝ) ^ 3) ^ 7 ≤ 2 ^ (gap * lam - 1) by growth]
    with lam quadratic sparse looks large few spare ℓ ℓ0 side encode decode small
  replace few : 4 * (weight γ lam * ℓ) ≤ length A lam := by
    exact_mod_cast show (4 * (weight γ lam * ℓ) : ℝ) ≤ length A lam from le_trans (by gcongr) few
  have := Nat.le_mul_of_pos_left ℓ sparse.1
  replace looks := looks (length A lam + ℓ) (quadratic.1.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)
  refine usualKEM_achieves (bitSecure_shorten looks (by omega) few)
    (spare.trans (rpow_le_rpow_of_exponent_le one_le_two ?_)) small large (by omega) sparse
  have : (1 - gap / γ) * (γ * lam) ≤ (1 - gap / γ) * weight γ lam :=
    mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sub_nonneg.2 ((div_le_one γ0).2 (by linarith)))
  rw [← mul_assoc, one_sub_mul, div_mul_cancel₀ _ γ0.ne', show γ - gap = 1 + gap by linarith] at this
  linarith only [this]

/-! ## Correctness -/

private theorem eventually_flipChance_le {p : ℝ} (γ0 : 0 < γ) (A0 : 0 < A) (θ0 : 0 < θ) (long : γ ^ 2 < 2 * θ * A)
    (above : flipRate θ < p) : ∀ᶠ lam in atTop, flipChance (length A lam + length A lam) (weight γ lam) ≤ p := by
  obtain ⟨room, room0, rfl⟩ := exists_pos_add_of_lt' above
  obtain ⟨gap, gap0, hgap⟩ := exists_pos_add_of_lt' long
  filter_upwards [eventually_sparse γ0 A0, show ∀ᶠ lam : ℕ in atTop, 2 * γ * lam + 1 ≤ gap * (lam : ℝ) ^ 2 by growth,
    show ∀ᶠ lam in atTop, 5 * θ * (weight γ lam / (length A lam + length A lam : ℕ)) ≤ room by growth]
    with lam sparse rounding error
  refine (flipChance_le sparse.1 (by omega) (θ := θ) ?_).trans (by linarith only [error])
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast by omega)]
  have ht : (weight γ lam : ℝ) ≤ γ * lam + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hk : A * (lam : ℝ) ^ 2 ≤ length A lam := Nat.le_ceil _
  push_cast
  linarith only [mul_self_le_mul_self (Nat.cast_nonneg _) ht, mul_le_mul_of_nonneg_left hk θ0.le, rounding,
    congrArg (· * (lam : ℝ) ^ 2) hgap]

/-- The side of the table can be a multiple of the length `b lg λ` of a codeword. -/
private theorem eventually_side {B' : ℝ} {b : ℕ} (b0 : 0 < b) (B0 : 0 < B') (lt : B' < B) :
    ∀ᶠ lam : ℕ in atTop, ∃ ℓ g : ℕ, ℓ = g * (Nat.clog 2 lam * b) ∧ B' * √lam ≤ ℓ ∧ ℓ ≤ B * √lam := by
  obtain ⟨gap, gap0, rfl⟩ := exists_pos_add_of_lt' lt
  filter_upwards [eventually_ge_atTop 2, show ∀ᶠ lam : ℕ in atTop, (Nat.clog 2 lam * b : ℕ) ≤ gap * √lam by growth]
    with lam two short
  have pos : (0 : ℝ) < (Nat.clog 2 lam * b : ℕ) := Nat.cast_pos.2 (Nat.mul_pos (Nat.clog_pos one_lt_two two) b0)
  generalize Nat.clog 2 lam * b = L at *
  have below := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ B' * √lam / L by positivity)) pos
  rw [add_mul, div_mul_cancel₀ _ pos.ne'] at below
  refine ⟨_, ⌈B' * √lam / L⌉₊, rfl, ?_, ?_⟩ <;> push_cast
  · exact (div_le_iff₀ pos).1 (Nat.le_ceil _)
  · linarith

/-- A table that is a little larger than Shannon's limit carries the key. -/
theorem eventually_hasCode (γ0 : 0 < γ) (A0 : 0 < A) (B0 : 0 < B) (θ0 : 0 < θ) (ε0 : 0 < ε) (long : γ ^ 2 < 2 * θ * A)
    (large : (B ^ 2)⁻¹ < capacity (flipRate θ)) :
    ∀ᶠ lam : ℕ in atTop, ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ B * √lam ∧ HasCode (Str lam) (noiseLaw (exchange γ A lam ℓ)) (lam ^ 15) ε := by
  -- Leave some room in the size of the table and in the noise rate.
  obtain ⟨B', large, B'0, smaller⟩ : ∃ B', (B' ^ 2)⁻¹ < capacity (flipRate θ) ∧ B' ∈ Set.Ioo 0 B :=
    (((((continuousAt_id.pow 2).inv₀ (by positivity : B ^ 2 ≠ 0)).eventually (gt_mem_nhds large)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT B0)).exists
  have p0 := Count.flipRate_pos θ0
  have half := Count.flipRate_lt_half θ
  obtain ⟨p, large, above, half⟩ : ∃ p, (B' ^ 2)⁻¹ < capacity p ∧ p ∈ Set.Ioo (flipRate θ) (1 / 2) :=
    ((((continuous_const.sub continuous_binaryEntropy).continuousAt.eventually (lt_mem_nhds large)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT half)).exists
  obtain ⟨a, b, b0, rate, codes⟩ := forney (p0.trans above).le half.le (by positivity) large
  filter_upwards [eventually_flipChance_le γ0 A0 θ0 long above, eventually_side b0 B'0 smaller, eventually_ge_atTop 2,
    (show Tendsto (Nat.clog 2) atTop atTop by growth).eventually codes,
    show ∀ᶠ lam : ℕ in atTop, (B * √lam) ^ 2 * (2 * lam) ^ 2 ≤ (lam : ℝ) ^ 15 by growth,
    show ∀ᶠ lam : ℕ in atTop, (B * √lam) ^ 2 * (1 / (lam : ℝ) ^ 2) ≤ ε by growth]
    with lam flip ⟨ℓ, g, cut, lo, hi⟩ two code size error
  have lam0 : (0 : ℝ) < lam := by exact_mod_cast show 0 < lam by omega
  have ℓ0 : 0 < ℓ := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) lo)
  have power : lam ≤ 2 ^ Nat.clog 2 lam ∧ 2 ^ Nat.clog 2 lam ≤ 2 * lam :=
    ⟨Nat.le_pow_clog one_lt_two lam, (Nat.pow_clog_lt_mul one_lt_two (by omega)).le⟩
  generalize Nat.clog 2 lam = m at *
  have pieces : ((ℓ * g : ℕ) : ℝ) ≤ (B * √lam) ^ 2 := le_trans
    (by exact_mod_cast sq ℓ ▸ Nat.mul_le_mul_left ℓ (Nat.le_of_dvd ℓ0 ⟨_, cut⟩)) (pow_le_pow_left₀ ℓ.cast_nonneg hi 2)
  have fits : (lam : ℝ) ≤ (ℓ * g * (m * a) : ℕ) := calc
    _ = (B' ^ 2)⁻¹ * (B' * √lam) ^ 2 := by rw [mul_pow, sq_sqrt lam0.le]; field_simp
    _ ≤ (B' ^ 2)⁻¹ * ℓ ^ 2 := by gcongr
    _ = ℓ * g * (m * ((B' ^ 2)⁻¹ * b)) := by rw [cut]; push_cast; ring
    _ ≤ _ := by push_cast; gcongr
  have four : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [pow_right_comm]; norm_num
  refine ⟨ℓ, ℓ0, hi, ((code _ (Law.pr_nonneg ..) flip).table ℓ0 cut (Nat.cast_le.1 fits)).mono ?_ (le_trans ?_ error)⟩
  · suffices ((ℓ * g : ℕ) : ℝ) * 4 ^ m ≤ (B * √lam) ^ 2 * (2 * lam) ^ 2 by exact_mod_cast this.trans size
    rw [four]
    gcongr
    exact_mod_cast power.2
  · rw [four]
    gcongr
    exact_mod_cast power.1

/-! ## Size -/

theorem eventually_size_le {c : ℝ} (A0 : 0 < A) (B0 : 0 < B) (lt : 2 * A * B < c) : ∀ᶠ lam : ℕ in atTop, ∀ ℓ : ℕ, ℓ ≤ B * √lam →
    (ℓ * length A lam : ℕ) + (ℓ * length A lam + ℓ * ℓ : ℕ) ≤ c * (lam : ℝ) ^ (5 / 2 : ℝ) := by
  obtain ⟨gap, gap0, rfl⟩ := exists_pos_add_of_lt' lt
  filter_upwards [eventually_gt_atTop 0,
    show ∀ᶠ lam : ℕ in atTop, 2 * (B * √lam) + (B * √lam) ^ 2 ≤ gap * (lam : ℝ) ^ (5 / 2 : ℝ) by growth] with lam pos rest ℓ side
  have hk : (length A lam : ℝ) ≤ A * (lam : ℝ) ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have power : (lam : ℝ) ^ (5 / 2 : ℝ) = (lam : ℝ) ^ 2 * √lam := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add (Nat.cast_pos.2 pos)]
    norm_num
  rw [power] at rest ⊢
  push_cast
  linarith [mul_le_mul side hk (Nat.cast_nonneg _) (by positivity), mul_self_le_mul_self ℓ.cast_nonneg side]

end Tightness
open Tightness

theorem tightness : Tightness := by
  refine fun optimal => ⟨16, fun ε ε0 => ?_⟩
  obtain ⟨_, ⟨θ, θ0 : 0 < θ, rfl⟩, -, best⟩ := matches_count.exists_between_self_add ε0
  obtain ⟨γ, close, γ1⟩ : ∃ γ : ℝ, γ ^ 4 * count θ < sizeConstant 0 + ε ∧ 1 < γ :=
    ((((((continuous_pow 4).mul continuous_const).tendsto 1).eventually (gt_mem_nhds (by simpa using best))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 1))).and self_mem_nhdsWithin).exists
  have γ0 := one_pos.trans γ1
  have C0 := Count.capacity_pos θ0
  have root := sqrt_pos.2 C0
  obtain ⟨A, B, A0, B0, long, large, size⟩ : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ γ ^ 2 < 2 * θ * A ∧ (B ^ 2)⁻¹ < capacity (flipRate θ) ∧
      2 * A * B = γ ^ 4 * count θ := by
    refine ⟨γ ^ 3 / (2 * θ), γ / √(capacity (flipRate θ)), by positivity, by positivity, ?_, ?_, by rw [count]; field_simp⟩
    · rw [mul_div_cancel₀ _ (by positivity)]
      exact pow_lt_pow_right₀ γ1 (by norm_num)
    · rw [div_pow, sq_sqrt C0.le, inv_div]
      exact div_lt_self C0 (one_lt_pow₀ γ1 two_ne_zero)
  filter_upwards [eventually_achieves optimal γ1 A0 B0, eventually_hasCode γ0 A0 B0 θ0 ε0 long large,
    eventually_size_le A0 B0 (size.trans_lt close), eventually_gt_atTop 0]
    with lam achieves ⟨ℓ, ℓ0, side, encode, decode, encoder, decoder, corrects⟩ size pos
  exact ⟨length A lam, ℓ, weight γ lam, encode, decode, encoder.mono (Nat.pow_le_pow_right pos (by omega)),
    achieves ℓ ℓ0 side encode decode decoder, usualKEM_failure_le corrects, size ℓ side⟩

end AlekhnovichSize
