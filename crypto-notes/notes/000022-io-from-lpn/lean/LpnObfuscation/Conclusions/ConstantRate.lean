import LpnObfuscation.Conclusions.Asymptotics
import LpnObfuscation.Parameters.ConstantRate
import Shared.Complexity.Math.Roots

/-! # LPN at a constant rate (Theorem 7.4 and Corollary 7.5) -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Filter
open Generic (U E)

/-- The parameters for LPN in dimension `2 ^ x`. The scale is `2 x`, so that levels up to `4 ^ x` are allowed. -/
def atDimension (x : ℕ) : Parameters := ⟨x, logCube x, 2 * x⟩

/-- Their tables have polynomially many coordinates in `x`, and so quasi-polynomial length in the dimension. -/
theorem exists_coordinates_le (κ : ℕ) : ∃ c e, 0 < e ∧ ∀ x, (atDimension x).coordinates κ ≤ c * x ^ e := by
  refine ⟨2 * 2 ^ (6 * E κ), 6 * E κ + 1, Nat.succ_pos _, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | pos
  · simp [Parameters.coordinates, atDimension]
  have : 2 ^ (x.log2 + 1) ≤ x * 2 := Nat.mul_le_mul_right 2 (Nat.log2_self_le pos)
  calc ((2 ^ ((x.log2 + 1) * 3)) ^ E κ) ^ 2 * (2 * x) ≤ (((x * 2) ^ 3) ^ E κ) ^ 2 * (2 * x) := by rw [pow_mul 2]; gcongr
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_pow]; ring

theorem ptime_atDimension {α : Type} {e : α → Complexity.Tree} {x : α → ℕ} (hx : PTime e x) :
    PTime e fun a => ((atDimension (x a)).W, (atDimension (x a)).j, (atDimension (x a)).m) := by
  simp only [atDimension, logCube]; ptime

/-- What the constant `A` has to do. The tables have length `2 ^ O(x ^ A)`, and LPN with `2 ^ x ^ A` samples meets the demands
for the level `β` if it is hard at the level `O(β) + x ^ A`. -/
structure IsExponent (A : ℕ) : Prop where
  pos : 0 < A
  tables : ∃ c, ∀ x, (atDimension x).coordinates κ ≤ c * x ^ A
  demands (V : Attackers) : ∃ G c₀ loss c, Construction V G κ c₀ loss ∧ ∀ᶠ x in atTop, (atDimension x).Valid c₀ ∧
    ∀ μ, Biased μ x → ∀ β ≤ 2 * 2 ^ x, V.LpnHard (2 ^ x) (2 ^ x ^ A) μ (c * β + x ^ A) →
      (atDimension x).Meets G κ (loss * (β + (atDimension x).coordinates κ))

theorem pow_le_pow_of_pos {a b : ℕ} (x : ℕ) (pos : 0 < a) (le : a ≤ b) : x ^ a ≤ x ^ b := by
  rcases x.eq_zero_or_pos with rfl | hx
  · simp [pos.ne']
  · exact Nat.pow_le_pow_right hx le

theorem IsExponent.mono {A A' : ℕ} (h : IsExponent A) (le : A ≤ A') : IsExponent A' := by
  obtain ⟨pos, ⟨k, tables⟩, demands⟩ := h
  have more (x : ℕ) := pow_le_pow_of_pos x pos le
  refine ⟨by omega, ⟨k, fun x => (tables x).trans (Nat.mul_le_mul_left k (more x))⟩, fun V => ?_⟩
  obtain ⟨G, c₀, loss, c, construction, demands⟩ := demands V
  exact ⟨G, c₀, loss, c, construction, demands.mono fun x h => ⟨h.1, fun μ biased β hβ hard =>
    h.2 μ biased β hβ (hard.mono (two_pow_le (more x)) (Nat.add_le_add_left (more x) _))⟩⟩

theorem exists_exponent : ∃ A, IsExponent A := by
  obtain ⟨k, e, pos, tables⟩ := exists_coordinates_le κ
  refine ⟨e + 2, by omega, ⟨k, fun x => (tables x).trans (Nat.mul_le_mul_left k (pow_le_pow_of_pos x pos (by omega)))⟩,
    fun V => ?_⟩
  obtain ⟨G, c₀, loss, c, construction, stays_hard⟩ := V.exists_gates fun x => {μ | Biased μ x}
  refine ⟨G, c₀, loss, c * loss, construction, ?_⟩
  filter_upwards [eventually_setting c₀, hypothesis_of_constant_rate construction.large (e + 1),
    eventually_ge_atTop (c₀ + k + c * (loss + 15) + 5), show ∀ᶠ x : ℕ in atTop, x ^ (e + 1) ≤ 2 ^ x ∧ loss * 3 ≤ 2 ^ x by growth]
    with x setting demands hx ⟨long, lost⟩
  refine ⟨⟨setting, show c₀ ≤ 2 * x by omega⟩, fun μ biased β hβ hard => ?_⟩
  have short : (atDimension x).coordinates κ ≤ x ^ (e + 1) := (tables x).trans (by rw [pow_succ']; gcongr; omega)
  have level : loss * (β + (atDimension x).coordinates κ) ≤ 2 ^ (2 * x) :=
    calc _ ≤ loss * 3 * 2 ^ x := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [two_mul, pow_add]; gcongr
  have linear : x ≤ x ^ (e + 1) := Nat.le_self_pow e.succ_ne_zero x
  obtain ⟨ν, biased, hard⟩ := stays_hard x (5 * x ^ (e + 1)) (loss * (β + (atDimension x).coordinates κ) + 8 * x ^ (e + 1))
    ⟨μ, biased, hard.mono (two_pow_le (by rw [pow_succ' x (e + 1)]; gcongr; omega)) <|
      calc _ ≤ c * (x ^ (e + 1) + 5 * x ^ (e + 1) + (loss * (β + x ^ (e + 1)) + 8 * x ^ (e + 1)) + x ^ (e + 1)) := by
            gcongr; omega
        _ = c * loss * β + c * (loss + 15) * x ^ (e + 1) := by ring
        _ ≤ _ := by rw [pow_succ' x (e + 1)]; gcongr; omega⟩
  have at_scale := demands G ν biased _ level hard
  have larger (z : ℕ) : z ≤ U κ (logCube x) * z := Nat.le_mul_of_pos_left z (by rw [U]; positivity)
  have top : U κ (logCube x) * (U κ (logCube x) * (2 * x)) ≤ x ^ (e + 1) := by rwa [← mul_assoc, ← sq]
  exact ⟨level, at_scale (2 * x) (by omega) ((larger _).trans top), at_scale _ (le_trans (by omega) (larger (2 * x))) top⟩

/-! ## One dimension -/

theorem biased_of_le {x : ℕ} {μ : ℝ} (hx : 1 ≤ x) (nonneg : 0 ≤ μ) (bias : (x : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 - 2 * μ) : Biased μ x := by
  have one : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have pos : 0 < (x : ℝ) ^ (-1 / 4 : ℝ) := by positivity
  refine ⟨nonneg, by linarith, ?_⟩
  calc 1 ≤ (x : ℝ) ^ (1 + (-1 / 4 + -1 / 4) : ℝ) := Real.one_le_rpow one (by norm_num)
    _ = x * ((x : ℝ) ^ (-1 / 4 : ℝ)) ^ 2 := by rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_one, sq]
    _ ≤ _ := by gcongr

/-- **Theorem 7.4.** -/
theorem IsExponent.one_dimension {A : ℕ} (hA : IsExponent A) : ∃ A' ≥ A, OneDimension A' := by
  obtain ⟨pos, ⟨k, tables⟩, demands⟩ := hA
  obtain ⟨G, c₀, loss, c, construction, demands⟩ := demands .classical
  refine ⟨A + 2 * c, by omega, ?_⟩
  have more (x : ℕ) : x ^ A ≤ x ^ (A + 2 * c) := pow_le_pow_of_pos x pos (by omega)
  have affordable {α : Type} [Coded α] {x : α → ℕ} (hx : PTime enc x) :
      Affordable κ (fun a => 2 ^ x a ^ (A + 2 * c)) fun a => atDimension (x a) :=
    .of_le _ (fun _ => 0) k (ptime_atDimension hx) (by ptime) (by simp) fun a =>
      (tables _).trans (Nat.mul_le_mul_left k (le_add_right (more _)))
  have met : ∀ᶠ x in atTop, (atDimension x).Valid c₀ ∧ ∀ β, AssumptionAt (A + 2 * c) x β → ∀ β' ≤ 2 * β,
      (atDimension x).Meets G κ (loss * (β' + (atDimension x).coordinates κ)) := by
    filter_upwards [demands, eventually_ge_atTop 1] with x h hx
    exact ⟨h.1, fun β ⟨hβ, μ, nonneg, bias, hard⟩ β' le => h.2 μ (biased_of_le hx nonneg bias) β' (by omega)
      (hard.mono (two_pow_le (more x)) (Nat.add_le_add (by nlinarith) (more x)))⟩
  constructor
  · obtain ⟨p, s, c, E, runs, good⟩ := construction.encryption (affordable (x := fun x : ℕ => x) (by ptime))
    exact ⟨p, s, c, E, runs, met.mono fun x h => ⟨le_trans (good x h.1).1 (inv_two_pow_le (two_pow_le (show x ≤ 2 * x by omega))),
      fun β hard => (good x h.1).2 β (h.2 β hard β (by omega))⟩⟩
  · obtain ⟨O, runs, good⟩ := construction.withSetup (l := (·.2.1)) (t := (·.2.2))
      (affordable (x := fun a : ℕ × ℕ × ℕ => a.1) (by ptime)) (PTime.polyTime (by ptime)) (PTime.polyTime (by ptime))
    refine ⟨O, runs, met.mono fun x h l pos t hl ht => ?_⟩
    have twice : 2 ^ x ≤ 2 ^ (2 * x) := two_pow_le (by omega)
    refine le_trans (Law.pr_mono _ fun w => mt fun good => ⟨good.1, fun β hard C C' same => ?_⟩)
      ((good (x, l, t) h.1 pos (hl.trans twice) (ht.trans twice)).trans (inv_two_pow_le twice))
    -- The bound on the advantage says something only if `l ≤ β`.
    rcases le_total l β with le | le
    · exact (good.2 β (h.2 β hard (β + l) (by omega)) C C' same).mono le_rfl (by gcongr; exact one_le_pow₀ one_le_two)
    · exact Attackers.Indist.mono (Attackers.classical.indist_one _ _ _) le_rfl
        ((one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two le))

/-! ## All dimensions -/

variable {A : ℕ} {V : Attackers} {μ : ℝ}

theorem eventually_biased (nonneg : 0 ≤ μ) (lt : μ < 1 / 2) : ∀ᶠ x : ℕ in atTop, Biased μ x := by
  have pos : 0 < (1 - 2 * μ) ^ 2 := pow_pos (by linarith) 2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (1 - 2 * μ) ^ 2)] with x hx
  exact ⟨nonneg, lt.le, (div_le_iff₀ pos).1 hx⟩

/-- **Corollary 7.5 (a).** Encryption has no circuit to accommodate, so we declare its running time to be the security
parameter: `x` is the largest number with `x ^ A ≤ log n`. -/
theorem IsExponent.encryption (hA : IsExponent A) (biased : ∀ᶠ x : ℕ in atTop, Biased μ x) {A' : ℕ} (lt : A < A')
    (hard : ∀ᶠ x in atTop, V.LpnHard (2 ^ x) (2 ^ x ^ A) μ (x ^ A')) {β : ℝ} (hβ : β < A' / A) :
    V.Encryption (AtSize fun n => 2 ^ ⌊(n.log2 : ℝ) ^ β⌋₊) := by
  obtain ⟨pos, ⟨k, tables⟩, demands⟩ := hA
  obtain ⟨G, c₀, loss, c, construction, demands⟩ := demands V
  let x (n : ℕ) := A.nthRoot n.log2
  have computable : PTime enc x := PTime.nthRoot (n := fun n : ℕ => n.log2) (by ptime) A
  have grows : Tendsto x atTop atTop := tendsto_atTop.2 fun b => by
    simp only [x, Nat.le_nthRoot_iff pos.ne']; generalize b ^ A = B; growth
  refine construction.encryption_at_level (P := fun n => atDimension (x n)) (.of_le (fun _ => 0) id k
    (ptime_atDimension computable) (by ptime) le_codeLength fun n => (tables _).trans (Nat.mul_le_mul_left k
      ((Nat.pow_nthRoot_le (.inl pos.ne')).trans (by simp)))) ?_
  -- The level `(log n) ^ β` is at most `(2 x) ^ θ`, for an exponent `θ < A'`.
  obtain ⟨θ, hθ, level⟩ : ∃ θ < (A' : ℝ), ∀ n, 1 ≤ x n → (n.log2 : ℝ) ^ β ≤ 2 ^ θ * (x n : ℝ) ^ θ := by
    refine ⟨A * max β 0, (lt_div_iff₀' (by positivity)).1 (max_lt hβ (div_pos (Nat.cast_pos.2 (by omega)) (by positivity))),
      fun n hx => ?_⟩
    have lower : 1 ≤ n.log2 := by simpa using (Nat.le_nthRoot_iff pos.ne').1 hx
    have upper : n.log2 ≤ (2 * x n) ^ A :=
      (Nat.lt_pow_nthRoot_add_one pos.ne' _).le.trans (Nat.pow_le_pow_left (show x n + 1 ≤ _ by omega) A)
    rw [← Real.mul_rpow zero_le_two (by positivity), Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast lower) (le_max_left β 0)).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast upper) (le_max_right β 0))
  have room (C a b : ℝ) (h : a < b) : ∀ᶠ x : ℕ in atTop, C * (x : ℝ) ^ a ≤ (x : ℝ) ^ b := by growth
  filter_upwards [grows.eventually (demands.and <| biased.and <| hard.and <| (room (2 * (c + 1) * 2 ^ θ) θ A' hθ).and <|
    show ∀ᶠ x : ℕ in atTop, 2 ≤ x ∧ x ^ A' ≤ 2 ^ x by growth)] with n ⟨⟨valid, meets⟩, biased, hard, room, two, long⟩
  have first : 2 * (c + 1) * ⌊(n.log2 : ℝ) ^ β⌋₊ ≤ x n ^ A' := by
    rw [Real.rpow_natCast, mul_assoc] at room
    exact_mod_cast (mul_le_mul_of_nonneg_left ((Nat.floor_le (by positivity)).trans (level n (by omega)))
      (by positivity)).trans room
  have second : 2 * x n ^ A ≤ x n ^ A' :=
    (Nat.mul_le_mul_right _ two).trans ((pow_succ' ..).ge.trans (Nat.pow_le_pow_right (by omega) lt))
  rw [mul_assoc, add_one_mul] at first
  exact ⟨valid, meets μ biased _ (by omega) (hard.mono le_rfl (by omega))⟩

/-- **Corollary 7.5 (b).** Circuits of size `n` need a dimension polynomial in `n`, and so quasi-polynomial time. -/
theorem IsExponent.obfuscation (hA : IsExponent A) (biased : ∀ᶠ x : ℕ in atTop, Biased μ x) {r : ℕ} (hr : 1 ≤ r)
    (hard : ∀ᶠ x in atTop, V.LpnHard (2 ^ x) (2 ^ x ^ A) μ (2 ^ (x / r))) : V.Obfuscation (quasiPolynomial A) := by
  obtain ⟨pos, ⟨k, tables⟩, demands⟩ := hA
  obtain ⟨G, c₀, loss, c, construction, demands⟩ := demands V
  refine construction.obfuscation (P := fun n => atDimension (2 * r * (n.log2 + 1))) (.of_le (fun n : ℕ => n.log2 ^ A)
    (fun _ => 0) (k * (2 * r * 2) ^ A) (ptime_atDimension (by ptime)) (by ptime) (by simp) fun n => (tables _).trans ?_) ?_
  · calc _ ≤ k * (2 * r * (2 * max n.log2 1)) ^ A := by gcongr; omega
      _ = k * (2 * r * 2) ^ A * max n.log2 1 ^ A := by rw [← mul_assoc (2 * r), mul_pow, mul_assoc k]
      _ ≤ _ := Nat.mul_le_mul_left _ (by rcases max_choice n.log2 1 with h | h <;> simp [h])
  · filter_upwards [(tendsto_scale (k := 2 * r) (by omega)).eventually (demands.and biased),
      show ∀ᶠ n : ℕ in atTop, n + n ≤ n ^ 2 ∧ c * (n + n) + (2 * r * (n.log2 + 1)) ^ A ≤ n ^ 2 by growth,
      (tendsto_scale (k := 2 * r) (by omega)).eventually hard] with n ⟨⟨valid, meets⟩, biased⟩ ⟨small, room⟩ hard
    have := (sq_le_level hr n).trans (two_pow_le (Nat.div_le_self ..))
    exact ⟨valid, meets μ biased _ (by omega) (hard.mono le_rfl (room.trans (sq_le_level hr n)))⟩

theorem assumptionAt_of_subexponential (nonneg : 0 ≤ μ) (lt : μ < 1 / 2) {r : ℕ} (hr : 1 ≤ r)
    (hard : ∀ᶠ x in atTop, Attackers.classical.LpnHard (2 ^ x) (2 ^ x ^ A) μ (2 ^ (x / r))) :
    ∀ᶠ x in atTop, AssumptionAt A x (2 ^ (x / (2 * r))) := by
  have small (b : ℝ) (hb : 0 < b) : ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (-1 / 4 : ℝ) ≤ b := by growth
  filter_upwards [hard, small (1 - 2 * μ) (by linarith), eventually_sqrt_level hr (A + 1) 1 A] with x hard bias room
  exact ⟨two_pow_le (Nat.div_le_self ..), μ, nonneg, bias,
    hard.mono le_rfl (le_trans (by linarith [Nat.zero_le (2 ^ (x / (2 * r))), Nat.zero_le (A * x ^ A)]) room)⟩

/-- **Theorem 7.4, Corollary 7.5 and Theorem 7.6,** with one constant `A`. -/
theorem constant_rate : ConstantRate := by
  obtain ⟨A₀, exponent⟩ := exists_exponent
  obtain ⟨A, larger, one_dimension⟩ := exponent.one_dimension
  have hA := exponent.mono larger
  exact ⟨A, hA.pos, one_dimension, fun μ nonneg lt =>
    { encryption := fun _ _ more hard _ hβ => hA.encryption (eventually_biased nonneg lt) more hard hβ
      level := fun _ => assumptionAt_of_subexponential nonneg lt
      obfuscation := fun _ _ => hA.obfuscation (eventually_biased nonneg lt) }⟩

end LpnObfuscation
