import BackdooredHashes.LowerBound.Halving
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Logb

/-!
# Every simulator is sometimes caught

Theorem 1.2 and Remark 10.2 are the halving attack with suitable parameters.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography Shared

variable {N m p r : ℕ} {d : Test N m}

theorem AsksOnly.mono (h : AsksOnly d p r) {r' : ℕ} (le : r ≤ r') : AsksOnly d p r' := by
  induction h generalizing r' with
  | ret => exact .ret
  | construction _ ih => exact .construction fun answer => ih answer le
  | backdoor _ ih =>
    obtain _ | r' := r'
    · omega
    exact .backdoor fun answer => ih answer (by omega)

/-- A construction query brings `m` bits, and each of the backdoor queries brings one. -/
theorem AsksOnly.costsAtMost (h : AsksOnly d p r) : d.CostsAtMost (Sum.elim (fun _ => m) Query.bits) (p * m + r) := by
  induction h with
  | ret => trivial
  | construction _ ih =>
    rw [QueryAlg.costsAtMost_ask, Sum.elim_inl, Nat.succ_mul]
    exact ⟨by omega, fun answer => (ih answer).mono (by omega)⟩
  | backdoor _ ih => exact ⟨Nat.succ_pos _, ih⟩

/-- The interval `[x, 2 x)` contains a power of two. -/
theorem LowerBound.exists_power_of_two {x : ℝ} (h : 1 / 2 < x) : ∃ k : ℕ, x ≤ 2 ^ k ∧ 2 ^ k < 2 * x := by
  obtain small | large := le_total x 1
  · exact ⟨0, by linarith, by linarith⟩
  · exact ⟨_, Real.le_pow_natCeil_logb one_lt_two x, Real.pow_natCeil_logb_lt one_lt_two large⟩

/-- **Theorem 1.2.** The distinguisher does not know `T`, so it guesses the number of halvings. -/
theorem every_simulator_is_caught : EverySimulatorIsCaught := by
  intro κ m hκ hm
  have : NeZero κ := ⟨by omega⟩
  choose D asks accepts catches using fun k : Fin κ =>
    halving_attack (2 ^ κ) m 1 1 (k + 1) hm le_rfl le_rfl (by simpa using Nat.pow_le_pow_right two_pos k.2)
  refine ⟨(unif (Fin κ)).bind D, fun d hd => ?_, fun S T one_le small few => ?_⟩
  · obtain ⟨k, -, hd⟩ := Law.mem_support_bind.1 hd
    exact (asks k d hd).mono (by omega)
  have real : realWorld ((unif (Fin κ)).bind D) = 1 := ((unif (Fin κ)).ex_congr accepts).trans (Law.ex_const _ _)
  have mean : advantage S ((unif (Fin κ)).bind D) = (unif (Fin κ)).ex fun k => advantage S (D k) := by
    rw [advantage_of_realWorld_eq_one S real, Law.ex_congr _ fun k => advantage_of_realWorld_eq_one S (accepts k),
      Law.ex_sub, Law.ex_const]
    rfl
  obtain ⟨k, enough, tight⟩ := LowerBound.exists_power_of_two (x := T) (by linarith)
  have hk : k < κ := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (by linarith)
  have caught := catches ⟨k, hk⟩ S fun d hd RO s hs =>
    (few d (Law.mem_support_bind.2 ⟨_, mem_support_unif _, hd⟩) RO s hs).trans (by simpa [pow_succ] using enough)
  calc 1 / (16 * κ * T) = 1 / κ * (1 / (16 * T)) := by field_simp
    _ ≤ 1 / κ * advantage S (D ⟨k, hk⟩) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ caught) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by simp only [pow_succ]; linarith)
    _ ≤ _ := by
      simpa [mean, mass_unif] using
        (unif (Fin κ)).mass_mul_le_ex (φ := fun k => advantage S (D k)) (fun _ => abs_nonneg _) ⟨k, hk⟩

/-- The advantage of Theorem 1.2 is an inverse polynomial when `T` is a polynomial. -/
theorem error_is_not_negligible : ErrorIsNotNegligible := by
  intro m hm
  choose D asks catches using fun κ => every_simulator_is_caught (κ + 1) (m (κ + 1)) κ.succ_pos (hm _)
  refine ⟨fun | 0 => Law.pure (.ret true) | κ + 1 => D κ, ?_, fun S T hT few negligible => ?_⟩
  · rintro (_ | κ) d hd
    · obtain rfl : d = .ret true := by simpa using hd
      trivial
    · exact (asks κ d hd).costsAtMost.mono (by omega)
  have room := (Negligible.inv_two_pow.poly_mul (m := fun κ => 2 * (T κ + 1)) (by fun_prop)).abs_le_inv_pow 0
  have tiny := (negligible.poly_mul (m := fun κ => 32 * κ * (T κ + 1)) (by fun_prop)).abs_le_inv_pow 0
  obtain ⟨_ | κ, pos, room, tiny⟩ := ((Filter.eventually_ge_atTop 1).and (room.and tiny)).exists
  · omega
  replace room := le_of_abs_le room
  replace tiny := le_of_abs_le tiny
  simp only [pow_zero, div_one, mul_one_div] at room tiny
  rw [div_le_one (by positivity)] at room
  push_cast at room tiny
  have caught := catches κ (S (κ + 1)) (T (κ + 1) + 1) (by simp) (by linarith) fun d hd RO s hs =>
    (few (κ + 1) d hd RO s hs).trans (by linarith)
  rw [div_le_iff₀ (by positivity)] at caught
  push_cast at caught
  linarith

/-- **Remark 10.2.** Take `r = p = ⌊q / 6⌋`, and the largest `k` with `30 ε < 2⁻ᵏ⁻²`. -/
theorem quadratic_lower_bound : QuadraticLowerBound := by
  refine ⟨1 / 30720, by norm_num, fun N q ε pos small long room => ?_⟩
  have large : 120 < 1 / ε := (lt_div_iff₀ pos).2 (by linarith)
  obtain ⟨k, enough, tight⟩ := LowerBound.exists_power_of_two (x := 1 / ε / 240) (by linarith)
  have exponent {j : ℕ} (h : 2 ^ j ≤ 1 / ε) : 4 * j ≤ q := by
    have := (Real.le_logb_iff_pow_le one_lt_two (by positivity)).2 h
    exact_mod_cast (by linarith : 4 * (j : ℝ) ≤ q)
  have hk : 4 * k ≤ q := exponent (by linarith)
  have hq : 4 * 6 ≤ q := exponent (by linarith)
  obtain ⟨r, hr, lower, upper⟩ : ∃ r, 1 ≤ r ∧ q ≤ 8 * r ∧ 6 * r ≤ q := ⟨q / 6, by omega⟩
  have fits : (r : ℝ) * r * 2 ^ k ≤ N := by
    have : (r : ℝ) ≤ q := by exact_mod_cast (by omega : r ≤ q)
    calc (r : ℝ) * r * 2 ^ k ≤ q * q * (1 / ε) := by gcongr; linarith
      _ ≤ N := by rwa [mul_one_div, ← sq]
  have costly : 1 / 30720 * (q : ℝ) ^ 2 / ε ≤ r * r * 2 ^ k / 2 := by
    have : (q : ℝ) / 8 ≤ r := (div_le_iff₀' (by norm_num)).2 (mod_cast lower)
    calc _ = (q / 8 : ℝ) * (q / 8) * (1 / ε / 240) / 2 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨D, asks, -, catches⟩ := halving_attack N 1 r r k le_rfl hr hr (by exact_mod_cast fits)
  refine ⟨D, fun d hd => (asks d hd).costsAtMost.mono (by omega), fun S few => ?_⟩
  refine lt_of_lt_of_le ?_ (catches S fun d hd RO s hs => (few d hd RO s hs).trans costly)
  rw [lt_div_iff₀ (by positivity), pow_add]
  linarith [(lt_div_iff₀ pos).1 (by linarith : 120 * 2 ^ k < 1 / ε)]

end BackdooredHashes
