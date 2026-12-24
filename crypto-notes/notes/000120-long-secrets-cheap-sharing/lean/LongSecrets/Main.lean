import LongSecrets.Korshunov
import LongSecrets.Multislices
import LongSecrets.Programs
import LongSecrets.Repetition
/-!
# Almost all access structures (Section 8)

Almost every access structure is an `(a:b)`-multislice with `b - a ≤ 3` (Theorem 8.1). Each of the three CDS protocols, put into
Theorem 6.1, then gives one part of Theorem 8.2. Theorem 1.1 follows from part (a) by repetition.
-/
namespace LongSecrets
open Finset Filter LinearScheme

/-- Theorem 8.1, with only `b - a` kept. -/
theorem almostAll_narrow : AlmostAll fun n Γ => ∃ a b, Γ.IsMultislice a b ∧ b - a = if Even n then 2 else 3 :=
  AlmostAll.mono korshunov <| .of_forall fun n Γ h => ⟨_, _, h, by split_ifs <;> omega⟩

/-- Theorem 6.1, with a simpler bound. The ratio is that of one message, times `n` messages, times `n` for each step. -/
theorem HasProtocol.hasScheme {F : Type} [Field F] [Finite F] {n L c a b : ℕ} {Γ : AccessStructure n}
    (protocol : HasProtocol F Γ.predicate L c) (hΓ : Γ.IsMultislice a b) (hn : 2 ≤ n) (hc : 1 ≤ c) (hL : 2 ^ (n - 1) ≤ L) :
    HasScheme F Γ L (4 * (c * n * n ^ (b - a))) := by
  have room : n < Nat.card F ^ L := by
    have : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
    have : L < Nat.card F ^ L := Nat.lt_pow_self Finite.one_lt_card
    omega
  refine (multislice_from_protocol F n c L Γ hn hc room protocol a b hΓ).mono ?_
  norm_cast
  linarith [Nat.mul_le_mul_left (n ^ (b - a)) (Nat.mul_le_mul hn hc), Nat.one_le_pow (b - a) n (by omega)]

/-- Theorem 7.1(a), put into Theorem 6.1. -/
theorem narrow_multislices : NarrowMultislices := by
  intro n hn
  obtain ⟨L, long, short, protocols⟩ := protocols_for_long_secret (n - 1) (by omega)
  refine ⟨L, short.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun F _ _ Γ a b hΓ => ?_⟩
  have protocol : HasProtocol F Γ.predicate L (2 * n : ℕ) := (protocols.one_bit_each (by omega) F _).mono (by simp)
  exact (protocol.hasScheme hΓ (by omega) (by omega) long).mono (by push_cast; linarith [pow_add (n : ℝ) (b - a) 2])

/-- **Theorem 8.2(a).** -/
theorem long_secret : LongSecret := by
  refine ⟨8, almostAll_narrow.mono ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn Γ ⟨a, b, hΓ, width⟩
  obtain ⟨L, short, schemes⟩ := narrow_multislices n hn
  exact ⟨L, short, fun F _ _ => (schemes F Γ a b hΓ).mono (by rw [width]; split_ifs <;> rfl)⟩

/-- **Theorem 8.2(b).** -/
theorem shorter_secret : ShorterSecret := by
  refine ⟨8, fun η pos le_one => almostAll_narrow.mono ?_⟩
  have ratio : ∀ᶠ n : ℕ in atTop, 4 * (⌈4 * n * (2 * n : ℝ) ^ (2 / η)⌉₊ * n * n ^ 3) ≤ (n : ℝ) ^ (2 / η + 6) := by
    have : 0 < 2 / η := by positivity
    generalize 2 / η = e at this
    growth
  filter_upwards [eventually_ge_atTop 2, (tendsto_sub_atTop_nat 1).eventually (protocols_for_shorter_secret η pos le_one), ratio]
    with n hn ⟨L, long, short, protocols⟩ ratio Γ ⟨a, b, hΓ, width⟩
  have one_le : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (by omega)
  have pred_le := Nat.sub_le n 1
  refine ⟨L, short.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)), fun F _ _ => ?_⟩
  have protocol : HasProtocol F Γ.predicate L ⌈4 * n * (2 * n : ℝ) ^ (2 / η)⌉₊ :=
    (protocols.one_bit_each (by omega) F _).mono (le_trans (by gcongr) (Nat.le_ceil _))
  have steps : (n : ℝ) ^ (b - a) ≤ n ^ 3 := pow_le_pow_right₀ one_le (by split_ifs at width <;> omega)
  have exponent : 2 / η + 6 ≤ 8 / η := by field_simp; linarith
  exact (protocol.hasScheme hΓ hn (Nat.ceil_pos.2 (by positivity)) long).mono <|
    le_trans (by gcongr 4 * (_ * ?_)) (ratio.trans (Real.rpow_le_rpow_of_exponent_le one_le exponent))

/-- **Theorem 8.2(c).** -/
theorem longer_secret : LongerSecret := by
  refine ⟨16, almostAll_narrow.mono ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn Γ ⟨a, b, hΓ, width⟩ F _ _
  have protocol : HasProtocol F Γ.predicate _ (4 : ℕ) := protocols_for_longer_secret n (by omega) F _
  refine (protocol.hasScheme hΓ hn (by omega) (Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right Nat.lt_two_pow_self.le 1))).mono ?_
  rw [width]
  split_ifs <;> push_cast <;> linarith

/-- **Theorem 1.1** is part (a) over `F₂`, repeated. -/
theorem headline : Headline := by
  obtain ⟨C, h⟩ := long_secret
  refine ⟨2 * |C|, h.mono ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn Γ ⟨L, short, schemes⟩ ℓ hℓ
  refine ((repetition _ n L _ Γ (schemes (ZMod 2))).2 ℓ (short.trans hℓ)).mono ?_
  rw [mul_assoc]
  gcongr
  exacts [le_abs_self C, Nat.one_le_cast.2 hn, by split_ifs <;> omega]

end LongSecrets
