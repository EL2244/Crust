import Shared.Cryptography.Monotonic
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Exponents

/-!
# Rates of growth and levels of security

This file tests the rates of growth in `LinearAlgebra.Definitions.Growth`, and `Negligible` and the levels in
`Cryptography.Definitions.Levels`. Most are compared with their form in Mathlib or in the textbooks, and examples meet
them or fail them.
-/

noncomputable section
namespace Cryptography.Sanity.AttackerLevels
open Complexity Shared Filter Asymptotics

/-! ## Rates of growth -/

section Growth
variable {f : ℕ → ℕ} {a : ℝ}

/-- A polynomial bound is `O(n ^ c)` in Mathlib's sense. -/
theorem polyBounded_iff_isBigO : PolyBounded f ↔ ∃ c : ℕ, (fun n => (f n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ c := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := polyBounded_iff_eventually.1 h
    refine ⟨c, IsBigO.of_bound' (hc.mono fun n hn => ?_)⟩
    simp only [Real.norm_natCast, norm_pow]
    exact_mod_cast hn
  · rintro ⟨c, h⟩
    obtain ⟨C, hC⟩ := h.bound
    refine ((PolyBounded.const ⌈C⌉₊).mul (PolyBounded.id.pow c)).of_eventually_le (hC.mono fun n hn => ?_)
    simp only [Real.norm_natCast, norm_pow] at hn
    have : (f n : ℝ) ≤ (⌈C⌉₊ * n ^ c : ℕ) := by
      push_cast
      exact hn.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
    exact_mod_cast this

/-- A polynomial bound is a bound by one of Mathlib's polynomials, at every argument. -/
theorem polyBounded_iff_polynomial : PolyBounded f ↔ ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n := by
  refine ⟨fun ⟨c, hc⟩ => ⟨Polynomial.X ^ c + Polynomial.C c, by simpa using hc⟩, fun ⟨p, hp⟩ => PolyBounded.mono ?_ hp⟩
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k b => simpa only [Polynomial.eval_monomial] using (PolyBounded.const b).mul (PolyBounded.id.pow k)

/-- The slack in an upper exponent ranges over the positive reals. -/
theorem exponentAtMost_iff : ExponentAtMost f a ↔ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ (a + δ) :=
  Iff.rfl

/-- The slack in a lower exponent ranges over the positive reals. -/
theorem exponentAtLeast_iff : ExponentAtLeast f a ↔ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - δ) ≤ (f n : ℝ) :=
  Iff.rfl

private theorem le_of_rpow_le {x y : ℝ} (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ x ≤ (n : ℝ) ^ y) : x ≤ y :=
  let ⟨_, le, large⟩ := (h.and (eventually_gt_atTop 1)).exists
  (Real.rpow_le_rpow_left_iff (Nat.one_lt_cast.2 large)).1 le

private theorem rpow_le_of_le {x y : ℝ} (h : x ≤ y) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ x ≤ (n : ℝ) ^ y :=
  (eventually_ge_atTop 1).mono fun _ hn => Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) h

/-- The exponent of `n ^ k` is at most `a` exactly if `k ≤ a`. -/
theorem exponentAtMost_pow_iff (k : ℕ) : ExponentAtMost (· ^ k) a ↔ k ≤ a := by
  simp only [exponentAtMost_iff, Nat.cast_pow, ← Real.rpow_natCast]
  exact ⟨fun h => le_of_forall_pos_le_add fun δ hδ => le_of_rpow_le (h δ hδ), fun h δ hδ => rpow_le_of_le (by linarith)⟩

/-- The exponent of `n ^ k` is at least `a` exactly if `a ≤ k`. -/
theorem exponentAtLeast_pow_iff (k : ℕ) : ExponentAtLeast (· ^ k) a ↔ a ≤ k := by
  simp only [exponentAtLeast_iff, Nat.cast_pow, ← Real.rpow_natCast]
  exact ⟨fun h => le_of_forall_pos_le_add fun δ hδ => sub_le_iff_le_add.1 (le_of_rpow_le (h δ hδ)),
    fun h δ hδ => rpow_le_of_le (by linarith)⟩

/-- A lower bound on the exponent never exceeds an upper bound. -/
theorem le_of_exponents {b : ℝ} (h : ExponentAtLeast f a) (h' : ExponentAtMost f b) : a ≤ b :=
  le_of_forall_pos_le_add fun δ hδ => by
    have := le_of_rpow_le (((h _ (half_pos hδ)).and (h' _ (half_pos hδ))).mono fun _ k => k.1.trans k.2)
    linarith

/-- A function is polynomially bounded exactly if it has a finite upper exponent. -/
theorem polyBounded_iff_exponentAtMost : PolyBounded f ↔ ∃ a, ExponentAtMost f a := by
  rw [polyBounded_iff_eventually]
  refine ⟨fun ⟨c, hc⟩ => ⟨c, fun δ hδ => ?_⟩, fun ⟨a, h⟩ => ⟨⌈a⌉₊ + 1, ?_⟩⟩
  · filter_upwards [hc, (exponentAtMost_pow_iff c).2 le_rfl δ hδ] with n le le' using (Nat.cast_le.2 le).trans le'
  · filter_upwards [h.eventually_le (β := (⌈a⌉₊ + 1 : ℕ)) (by push_cast; linarith [Nat.le_ceil a])] with n le
    rw [Real.rpow_natCast] at le
    exact_mod_cast le

/-- A function is superpolynomial exactly if every real number is a lower exponent of it. -/
theorem superpolynomial_iff_exponentAtLeast : Superpolynomial f ↔ ∀ a, ExponentAtLeast f a := by
  refine ⟨fun h a δ hδ => ?_, fun h c => ?_⟩
  · filter_upwards [h ⌈a⌉₊, (exponentAtLeast_pow_iff ⌈a⌉₊).2 (Nat.le_ceil a) δ hδ] with n le le'
      using le'.trans (Nat.cast_le.2 le)
  · filter_upwards [h (c + 1) 1 one_pos] with n le
    rw [add_sub_cancel_right, Real.rpow_natCast] at le
    exact_mod_cast le

/-- A function is superpolynomial exactly if it is eventually positive and its inverse is negligible. -/
theorem superpolynomial_iff_negligible :
    Superpolynomial f ↔ (∀ᶠ n in atTop, 0 < f n) ∧ Negligible fun n => 1 / (f n : ℝ) := by
  refine ⟨fun h => ⟨(h 0).mono fun n hn => hn, negligible_def.2 fun c => ?_⟩, fun ⟨pos, h⟩ c => ?_⟩
  · filter_upwards [h c, eventually_gt_atTop 0] with n le pos
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)
  · filter_upwards [pos, h.abs_le_inv_pow c, eventually_gt_atTop 0] with n pos le pos'
    rw [abs_of_nonneg (by positivity), one_div_le_one_div (by positivity) (by positivity)] at le
    exact_mod_cast le

/-- `2 ^ n` is superpolynomial. -/
theorem superpolynomial_two_pow : Superpolynomial (2 ^ ·) :=
  superpolynomial_iff_negligible.2 ⟨.of_forall fun _ => by positivity, by simpa using Negligible.inv_two_pow⟩

/-- To be superpolynomial is more than to have no polynomial bound. -/
theorem exists_not_polyBounded_not_superpolynomial : ∃ f, ¬PolyBounded f ∧ ¬Superpolynomial f := by
  refine ⟨fun n => if Even n then 2 ^ n else 0, fun h => ?_, fun h => ?_⟩
  · refine superpolynomial_two_pow.not_polyBounded ((h.comp ((PolyBounded.const 2).mul .id)).mono fun n => ?_)
    rw [ite_eq_left (even_two_mul n)]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h 0)
    simpa using hN (2 * N + 1) (by omega)

/-- Polylogarithmic functions have the exponent 0. -/
theorem exponentAtMost_zero_of_polylogBounded (h : PolylogBounded f) : ExponentAtMost f 0 :=
  let ⟨c, hc⟩ := h
  ((ExponentAtMost.id.log.pow_small c).add_const le_rfl c).of_le hc

/-- The logarithm is polylogarithmic, and the identity is not. -/
theorem polylogBounded_log : PolylogBounded (Nat.log 2) ∧ ¬PolylogBounded fun n => n := by
  refine ⟨.log .id 2, fun h => ?_⟩
  have := (exponentAtMost_pow_iff 1).1 (by simpa using exponentAtMost_zero_of_polylogBounded h)
  norm_num at this

/-- A polylogarithmic bound is `O((log n) ^ c)` in Mathlib's sense, with the natural logarithm. -/
theorem polylogBounded_iff_isBigO :
    PolylogBounded f ↔ ∃ c : ℕ, (fun n => (f n : ℝ)) =O[atTop] fun n => Real.log n ^ c := by
  have two : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, IsBigO.of_bound (2 ^ c + c) ?_⟩
    filter_upwards [eventually_ge_atTop 4] with n large
    have cast : (4 : ℝ) ≤ n := by exact_mod_cast large
    have one : 1 ≤ Real.log n := by
      have := Real.log_le_log (by norm_num) cast
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
      push_cast at this
      linarith [two.1]
    have floor : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
      have := Real.log_le_log (by positivity) (Nat.cast_le.2 (Nat.pow_log_le_self 2 (by omega : n ≠ 0)) :
        ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
      nlinarith [two.1, (Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)]
    have power : (1 : ℝ) ≤ Real.log n ^ c := one_le_pow₀ one
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    calc (f n : ℝ) ≤ (Nat.log 2 n : ℝ) ^ c + c := by exact_mod_cast hc n
      _ ≤ (2 * Real.log n) ^ c + c * Real.log n ^ c :=
        add_le_add (pow_le_pow_left₀ (by positivity) floor c) (le_mul_of_one_le_right (by positivity) power)
      _ = _ := by rw [mul_pow]; ring
  · rintro ⟨c, h⟩
    obtain ⟨C, hC⟩ := h.bound
    refine ((PolylogBounded.const ⌈C⌉₊).mul ((polylogBounded_log.1.add (.const 1)).pow c)).of_eventually_le ?_
    filter_upwards [hC, eventually_gt_atTop 0] with n hn pos
    have nonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have ceil : Real.log n ≤ Nat.log 2 n + 1 := by
      have := Real.log_le_log (Nat.cast_pos.2 pos) (Nat.cast_le.2 (Nat.lt_pow_succ_log_self one_lt_two n).le :
        (n : ℝ) ≤ (2 ^ (Nat.log 2 n).succ : ℕ))
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_succ] at this
      nlinarith [two.2, (Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)]
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hn
    have : (f n : ℝ) ≤ (⌈C⌉₊ * (Nat.log 2 n + 1) ^ c : ℕ) := by
      push_cast
      exact hn.trans (mul_le_mul (Nat.le_ceil C) (pow_le_pow_left₀ nonneg ceil c) (by positivity) (by positivity))
    exact_mod_cast this

/-- `n ^ log n` is quasipolynomial and superpolynomial. -/
theorem pow_log_growth : QuasiPolyBounded (fun n => n ^ Nat.log 2 n) ∧ Superpolynomial fun n => n ^ Nat.log 2 n := by
  refine ⟨QuasiPolyBounded.id.pow polylogBounded_log.1, fun c => ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ c)] with n large
  exact Nat.pow_le_pow_right ((Nat.two_pow_pos c).trans_le large) (Nat.le_log_of_pow_le one_lt_two large)

/-- `2 ^ n` is not quasipolynomial. -/
theorem not_quasiPolyBounded_two_pow : ¬QuasiPolyBounded (2 ^ ·) := fun h =>
  polylogBounded_log.2 (by simpa using PolylogBounded.log h 2)

end Growth

/-! ## Negligible functions and levels

The equivalences between levels are for claims that are `Monotonic`, that is, weaker at smaller sizes and larger advantages. -/

section Levels
variable {P : ℕ → ℕ → ℝ → Prop} {ε ε' : ℕ → ℝ}

/-- Negligible means `o(n ^ z)` for every integer `z`. -/
theorem negligible_iff_isLittleO : Negligible ε ↔ ∀ z : ℤ, ε =o[atTop] fun n : ℕ => (n : ℝ) ^ z :=
  superpolynomialDecay_iff_isLittleO ε tendsto_natCast_atTop_atTop

/-- Finitely many values make no difference to being negligible. -/
theorem negligible_congr (h : ε =ᶠ[atTop] ε') : Negligible ε ↔ Negligible ε' :=
  ⟨fun k => k.congr' h, fun k => k.congr' h.symm⟩

/-- The bound is on the absolute value: a negative constant is not negligible. -/
theorem not_negligible_neg_one : ¬Negligible fun _ => -1 := fun h => by
  obtain ⟨n, le, large⟩ := ((h.abs_le_inv_pow 1).and (eventually_gt_atTop 1)).exists
  have large : (1 : ℝ) < n := by exact_mod_cast large
  rw [abs_neg, abs_one, pow_one, le_one_div one_pos (by positivity)] at le
  linarith

/-- A function that is not negligible need not be noticeable. -/
theorem exists_not_negligible_not_noticeable :
    ∃ ε : ℕ → ℝ, ¬Negligible ε ∧ ¬∃ c : ℕ, ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ c ≤ ε n := by
  refine ⟨fun n => if Even n then 1 else 0, fun h => ?_, fun ⟨c, h⟩ => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h.abs_le_inv_pow 1)
    have := hN (2 * (N + 1)) (by omega)
    rw [ite_eq_left (even_two_mul _), abs_one, pow_one, le_one_div one_pos (by positivity)] at this
    push_cast at this
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have : 1 / ((2 * N + 1 : ℕ) : ℝ) ^ c ≤ 0 := (hN (2 * N + 1) (by omega)).trans_eq (ite_eq_right (by simp))
    exact absurd this (not_le.2 (by positivity))

/-- The advantage `1 / S n` is a real quotient. -/
theorem atSize_advantage : AtSize (fun _ => 2) fun _ S ε => S = 2 ∧ ε = 0.5 := .of_forall fun _ => by norm_num

/-- At the size 0 the level asks for the advantage `1 / 0 = 0`. -/
theorem atSize_zero : AtSize (fun _ => 0) P ↔ ∀ᶠ n in atTop, P n 0 0 := by simp [AtSize]

/-- The size and the advantage may be given separate exponents. -/
theorem polynomially_iff_two_exponents (hP : Monotonic P) :
    Polynomially P ↔ ∀ c d : ℕ, ∀ᶠ n : ℕ in atTop, P n (n ^ c) (1 / (n : ℝ) ^ d) := by
  refine ⟨fun h c d => ?_, fun h c => (h c c).mono fun n hn => by simpa using hn⟩
  filter_upwards [h (c + d), eventually_gt_atTop 0] with n secure pos
  refine hP secure (Nat.pow_le_pow_right pos (by omega)) ?_
  simpa using one_div_natCast_le (Nat.pow_pos pos) (Nat.pow_le_pow_right pos (by omega : d ≤ c + d))

/-- Polynomial security is security at one superpolynomial size (the diagonal argument of Bellare, *A note on negligible
functions*). -/
theorem polynomially_iff_superpolynomial (hP : Monotonic P) : Polynomially P ↔ ∃ S, Superpolynomial S ∧ AtSize S P := by
  classical
  refine ⟨fun h => ?_, fun ⟨S, hS, h⟩ c => h.of_le hP ?_⟩
  · let k n := Nat.findGreatest (fun c => P n (n ^ c) (1 / (n ^ c : ℕ))) n
    refine ⟨fun n => n ^ k n, fun c => ?_, ?_⟩
    · filter_upwards [h c, eventually_ge_atTop c, eventually_gt_atTop 0] with n holds le pos
      exact Nat.pow_le_pow_right pos (Nat.le_findGreatest le holds)
    · filter_upwards [h 0] with n holds
      exact Nat.findGreatest_spec (P := fun c => P n (n ^ c) (1 / (n ^ c : ℕ))) n.zero_le holds
  · filter_upwards [hS c, eventually_gt_atTop 0] with n le pos using ⟨Nat.pow_pos pos, le⟩

/-- Polynomial security is the textbook form: one negligible function bounds the advantage at every polynomial size
(Bellare, *A note on negligible functions*). -/
theorem polynomially_iff_withAdvantage (hP : Monotonic P) : Polynomially P ↔ ∃ ε, Negligible ε ∧ WithAdvantage ε P := by
  refine ⟨fun h => ?_, fun ⟨ε, hε, h⟩ c => ?_⟩
  · obtain ⟨S, hS, h⟩ := (polynomially_iff_superpolynomial hP).1 h
    refine ⟨fun n => 1 / (S n : ℝ), (superpolynomial_iff_negligible.1 hS).2, fun c => ?_⟩
    filter_upwards [h, hS c] with n holds le using hP holds le le_rfl
  · filter_upwards [h c, hε.abs_le_inv_pow c] with n holds le
    exact hP holds le_rfl ((le_abs_self _).trans (by simpa using le))

/-- Security infinitely often is polynomial security along one infinite set of lengths, the same for all attackers. -/
theorem infinitelyOften_iff_subsequence (hP : Monotonic P) :
    InfinitelyOften P ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ c : ℕ, ∀ᶠ j in atTop, P (φ j) (φ j ^ c) (1 / (φ j ^ c : ℕ)) := by
  refine ⟨fun h => ?_, fun ⟨φ, mono, h⟩ c => mono.tendsto_atTop.frequently (h c).frequently⟩
  obtain ⟨φ, mono, hφ⟩ := extraction_forall_of_frequently h
  refine ⟨φ, mono, fun c => ?_⟩
  filter_upwards [eventually_ge_atTop c, eventually_gt_atTop 0] with j le pos
  have pos : 0 < φ j := pos.trans_le (mono.id_le j)
  exact hP.of_le (hφ j) (Nat.pow_pos pos) (Nat.pow_le_pow_right pos le)

/-- Two claims that hold infinitely often need not hold together, and such a claim need not hold for all large lengths. -/
theorem infinitelyOften_even_odd :
    (InfinitelyOften fun n _ _ => Even n) ∧ (InfinitelyOften fun n _ _ => Odd n) ∧
      (¬InfinitelyOften fun n _ _ => Even n ∧ Odd n) ∧ ¬Polynomially fun n _ _ => Even n := by
  refine ⟨fun _ => Nat.frequently_even, fun _ => Nat.frequently_odd, fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, even, odd⟩ := (h 0).exists
    exact Nat.not_odd_iff_even.2 even odd
  · obtain ⟨n, odd, even⟩ := (Nat.frequently_odd.and_eventually (h 0)).exists
    exact Nat.not_odd_iff_even.2 even odd

/-- Security up to the size `n ^ log n` is polynomial and not subexponential. -/
theorem polynomially_not_subexponentially :
    (Polynomially fun n S _ => S ≤ n ^ Nat.log 2 n) ∧ ¬Subexponentially fun n S _ => S ≤ n ^ Nat.log 2 n := by
  refine ⟨pow_log_growth.2, fun ⟨δ, pos, h⟩ => ?_⟩
  obtain ⟨e, he, bound⟩ := quasiPolyBounded_iff.1 pow_log_growth.1
  obtain ⟨n, le, small⟩ := (Eventually.and h (exponentAtMost_zero_of_polylogBounded he.succ δ pos)).exists
  have floor : ⌊(n : ℝ) ^ δ⌋₊ ≤ e n := (Nat.pow_le_pow_iff_right one_lt_two).1 (le.trans (bound n))
  rw [zero_add, Nat.cast_succ] at small
  linarith [Nat.lt_floor_add_one ((n : ℝ) ^ δ), (Nat.cast_le (α := ℝ)).2 floor]

/-- Security up to the size `2 ^ n` is subexponential. -/
theorem subexponentially_two_pow : Subexponentially fun n S _ => S ≤ 2 ^ n :=
  ⟨1, one_pos, .of_forall fun n => by simp⟩

end Levels

end Cryptography.Sanity.AttackerLevels
