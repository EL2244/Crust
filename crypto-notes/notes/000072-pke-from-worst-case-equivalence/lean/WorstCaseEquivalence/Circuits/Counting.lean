import WorstCaseEquivalence.Circuits.Solver
import WorstCaseEquivalence.Circuits.TwoModels
import WorstCaseEquivalence.Background.FieldArithmetic
import Shared.LinearAlgebra.GrowthTactic

/-!
# Counting the gates (Section 10)

The solver has two parts. One is polynomial in the size `2 ^ (s / c₀)` of the attacker, and so at most `2 ^ (s / 2)`. The other is
linear in `B(n, q)`. Both carry a quasi-polynomial factor, for which the term `(log n) ^ c₁` in the range of `s` leaves room.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Filter Real Shared

variable {a c₁ n : ℕ} {K : GivenField} {s : ℝ}

theorem one_le_searchSize (n q : ℕ) : 1 ≤ searchSize n q := by
  rw [searchSize, Finset.sum_range_succ', Nat.choose_zero_right]
  omega

namespace InRange

theorem polylog_le (h : InRange a c₁ n K s) : logb 2 n ^ c₁ ≤ s := by
  linarith [h.lower, logb_nonneg one_lt_two (Nat.one_le_cast.2 (one_le_searchSize n K.q))]

theorem natLog_card_le (h : InRange a c₁ n K s) : Nat.log 2 (Nat.card K) ≤ n ^ a := by
  exact_mod_cast (natLog_two_le_logb _).trans h.fieldSize

/-- Both parts of the solver fall short of `2 ^ s` by a quasi-polynomial factor. -/
theorem room (h : InRange a c₁ n K s) : (2 : ℝ) ^ (s / 2) + searchSize n K.q ≤ 2 * 2 ^ (s - logb 2 n ^ c₁ / 2) := by
  have search : (searchSize n K.q : ℝ) ≤ 2 ^ (s - logb 2 n ^ c₁ / 2) := by
    have : 0 ≤ logb 2 n ^ c₁ := pow_nonneg ((Nat.cast_nonneg _).trans (natLog_two_le_logb n)) _
    exact (logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 (one_le_searchSize n K.q))).1 (by linarith [h.lower])
  linarith [rpow_le_rpow_of_exponent_le one_le_two (show s / 2 ≤ s - logb 2 n ^ c₁ / 2 by linarith [h.polylog_le])]

end InRange

theorem Separates.mono {T : Test n} {ε δ : ℝ} (h : Separates T ε) (le : δ ≤ ε) : Separates T δ :=
  ⟨by linarith [h.uniform], h.lossy⟩

private theorem le_quasiPolynomial {p : ℕ → ℕ} (poly : PolyBounded p) {c : ℕ} (two : 2 ≤ c) :
    ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 2 ^ logb 2 n ^ c := by
  have bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ logb 2 n ∧ (p n : ℝ) ≤ 2 ^ logb 2 n ^ 2 := by growth
  exact bounds.mono fun n h => h.2.trans (rpow_le_rpow_of_exponent_le one_le_two (pow_le_pow_right₀ h.1 two))

private theorem overhead_le (c a : ℕ) {extra : ℕ → ℕ} (h : PolyBounded extra) : ∀ᶠ n : ℕ in atTop,
    ((5 + extra n) ^ c * (2 ^ Nat.log 2 n ^ c + n ^ a) ^ c : ℝ) * 4 ≤ 2 ^ (logb 2 n ^ (c + 3) / 2) := by
  have large : ∀ᶠ n : ℕ in atTop, 2 * (c + 1) ≤ logb 2 n := by growth
  filter_upwards [large, le_quasiPolynomial (p := fun n => 4 * ((5 + extra n) * (1 + n ^ a)) ^ c) (by fun_prop)
    (Nat.le_add_left 2 c)] with n large poly
  have one : 1 ≤ logb 2 n := by linarith [c.cast_nonneg (α := ℝ)]
  have babai : (2 : ℝ) ^ Nat.log 2 n ^ c ≤ 2 ^ logb 2 n ^ (c + 2) := by
    rw [← rpow_natCast, Nat.cast_pow]
    exact rpow_le_rpow_of_exponent_le one_le_two
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (natLog_two_le_logb n) c).trans (pow_le_pow_right₀ one (by omega)))
  have sum : (2 ^ Nat.log 2 n ^ c + n ^ a : ℝ) ≤ (1 + n ^ a) * 2 ^ logb 2 n ^ (c + 2) := by
    linarith [mul_le_mul_of_nonneg_left ((one_le_pow₀ one_le_two).trans babai) (pow_nonneg (n.cast_nonneg (α := ℝ)) a)]
  push_cast at poly
  calc _ ≤ ((5 + extra n) ^ c * ((1 + n ^ a) * 2 ^ logb 2 n ^ (c + 2)) ^ c : ℝ) * 4 := by gcongr
    _ = 4 * ((5 + extra n) * (1 + n ^ a) : ℝ) ^ c * (2 ^ logb 2 n ^ (c + 2)) ^ c := by
      rw [mul_comm _ (4 : ℝ)]
      simp only [mul_pow, mul_assoc]
    _ ≤ 2 ^ logb 2 n ^ (c + 2) * (2 ^ logb 2 n ^ (c + 2) : ℝ) ^ c := by gcongr
    _ ≤ _ := by
      rw [← rpow_natCast _ c, ← rpow_mul two_pos.le, ← rpow_add two_pos, pow_succ _ (c + 2)]
      exact rpow_le_rpow_of_exponent_le one_le_two
        (by linarith [mul_le_mul_of_nonneg_left large (pow_nonneg (zero_le_one.trans one) (c + 2))])

/-- **Proposition 10.1, for any kind of circuit.** A test of size about `2 ^ (s / c₀)`, with bias `2 ^ (-s / c₀)`, gives a
solver of size `2 ^ (s - 1)`. -/
theorem exists_small_solver (babai : Babai) {extra : ℕ → ℕ} (poly : PolyBounded extra) :
    ∃ c₀ c₁ : ℕ, 0 < c₀ ∧ 2 ≤ c₁ ∧ ∀ a, ∀ᶠ n in atTop, ∀ K s, InRange a c₁ n K s → ∀ (M : CircuitModel) (T : Test n),
      Separates T (2 ^ (-(s / c₀))) → M.Has T (3 * ⌊(2 : ℝ) ^ (s / c₀)⌋₊ + extra n) →
      ∃ solver : TwoCodes K n × (Fin (n ^ 2) → Perm (Fin n)) → Law (Option (Perm (Fin n))), M.Has solver ⌊(2 : ℝ) ^ (s - 1)⌋₊ ∧
        ∀ I generators, 1 - 1 / 2 ^ n ≤ (solver (I, generators)).pr (I.IsAnswer (.closure (Set.range generators))) := by
  obtain ⟨d, n₀, reduction⟩ := exists_solver_circuit babai
  obtain ⟨c, hc⟩ : ∃ c, c = d + 1 := ⟨_, rfl⟩
  refine ⟨2 * c + 2, c + 3, by omega, by omega, fun a => ?_⟩
  filter_upwards [overhead_le c a poly, eventually_ge_atTop n₀, eventually_ge_atTop 2] with n overhead large two K s range M T
    separates circuit
  have coarser {S u B F : ℕ} (pos : 0 < u) :
      ((S + 1) * u ^ d + B) * (2 ^ Nat.log 2 n ^ d + F) ^ d ≤ ((S + u) ^ c + B) * (2 ^ Nat.log 2 n ^ c + F) ^ c := by
    have log := Nat.log_pos one_lt_two two
    have : (S + 1) * u ^ d ≤ (S + u) ^ c := by rw [hc, pow_succ']; gcongr <;> omega
    have : (2 ^ Nat.log 2 n ^ d + F) ^ d ≤ (2 ^ Nat.log 2 n ^ c + F) ^ d := by gcongr <;> omega
    exact Nat.mul_le_mul (by omega) (this.trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have nonneg : 0 ≤ s := (pow_nonneg ((Nat.cast_nonneg _).trans (natLog_two_le_logb n)) _).trans range.polylog_le
  obtain ⟨t, ht, t_nonneg, split⟩ : ∃ t, s / (2 * c + 2 : ℕ) = t ∧ 0 ≤ t ∧ s = 2 * (t * c) + 2 * t :=
    ⟨_, rfl, by positivity, by push_cast; field_simp⟩
  rw [ht] at separates circuit
  have one : (1 : ℝ) ≤ 2 ^ t := one_le_rpow one_le_two t_nonneg
  have few : ⌈(2 : ℝ) ^ t⌉₊ ≤ 2 ^ n := by
    rw [Nat.ceil_le, Nat.cast_pow, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [range.upper, mul_nonneg t_nonneg c.cast_nonneg])
  obtain ⟨solver, size, correct⟩ := reduction M n K T _ ⌈(2 : ℝ) ^ t⌉₊ large range.characteristic
    (Nat.ceil_pos.2 (by linarith)) few (separates.mono (by rw [rpow_neg two_pos.le, one_div]; gcongr; exact Nat.le_ceil _))
    circuit
  refine ⟨solver, M.mono size ((coarser (Nat.ceil_pos.2 (by linarith))).trans (Nat.le_floor ?_)), correct⟩
  have attacker : (3 * ⌊(2 : ℝ) ^ t⌋₊ + extra n + ⌈(2 : ℝ) ^ t⌉₊ : ℝ) ^ c ≤ (5 + extra n) ^ c * 2 ^ (s / 2) := calc
    _ ≤ ((5 + extra n) * 2 ^ t : ℝ) ^ c := by
      refine pow_le_pow_left₀ (by positivity) ?_ c
      linarith [Nat.floor_le (zero_le_one.trans one), Nat.ceil_lt_add_one (zero_le_one.trans one),
        mul_le_mul_of_nonneg_left one (extra n).cast_nonneg]
    _ ≤ _ := by
      rw [mul_pow, ← rpow_natCast (2 ^ t), ← rpow_mul two_pos.le]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity)
  have search : (searchSize n K.q : ℝ) ≤ (5 + extra n) ^ c * searchSize n K.q :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by linarith [(extra n).cast_nonneg (α := ℝ)]))
  have field : (Nat.log 2 (Nat.card K) : ℝ) ≤ n ^ a := by exact_mod_cast range.natLog_card_le
  push_cast
  calc _ ≤ ((5 + extra n) ^ c * 2 ^ (s / 2) + (5 + extra n) ^ c * searchSize n K.q) * (2 ^ Nat.log 2 n ^ c + n ^ a : ℝ) ^ c := by
        gcongr
    _ = (2 ^ (s / 2) + searchSize n K.q) * (((5 + extra n) ^ c * (2 ^ Nat.log 2 n ^ c + n ^ a) ^ c : ℝ) * 4) / 4 := by ring
    _ ≤ 2 * 2 ^ (s - logb 2 n ^ (c + 3) / 2) * 2 ^ (logb 2 n ^ (c + 3) / 2) / 4 := by gcongr; exact range.room
    _ = 2 ^ (s - 1) := by rw [mul_assoc, ← rpow_add two_pos, sub_add_cancel, rpow_sub two_pos, rpow_one]; ring

/-! ## The plain problem

The transpositions are wired in as generators. In a quantum circuit, this costs a copy of the input. -/

theorem exists_generators_top (n : ℕ) : ∃ g : Fin (n ^ 2) → Perm (Fin n), Subgroup.closure (Set.range g) = ⊤ := by
  let pair : Fin (n ^ 2) ≃ Fin n × Fin n := Fintype.equivOfCardEq (by simp [sq])
  refine ⟨fun i => swap (pair i).1 (pair i).2, eq_top_mono (Subgroup.closure_mono ?_) Perm.closure_isSwap⟩
  rintro _ ⟨i, j, -, rfl⟩
  exact ⟨pair.symm (i, j), by simp⟩

theorem GivenField.len_le (K : GivenField) : len K ≤ 2 * Nat.log 2 (Nat.card K) := by
  have prime : K.q.Prime := Fact.out
  have digits : Nat.clog 2 K.q ≤ 2 * Nat.log 2 K.q :=
    (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two _).le).trans
      (by have := Nat.log_pos one_lt_two prime.two_le; omega)
  have total : Nat.log 2 K.q * K.modulus.natDegree ≤ Nat.log 2 (Nat.card K) :=
    Nat.le_log_of_pow_le one_lt_two (by rw [K.card, pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 prime.ne_zero) _)
  show len (Fin K.modulus.natDegree → ZMod K.q) ≤ _
  rw [len_fun, len_zmod, Fintype.card_fin]
  nlinarith

/-- The same test solves every instance of the plain problem within the size `2 ^ s`. -/
theorem exists_plain_solver (babai : Babai) {extra : ℕ → ℕ} (poly : PolyBounded extra) :
    ∃ c₀ c₁ : ℕ, 0 < c₀ ∧ ∀ a, ∀ᶠ n in atTop, ∀ K s, InRange a c₁ n K s → ∀ (M : CircuitModel) (T : Test n),
      Separates T (2 ^ (-(s / c₀))) → M.Has T (3 * ⌊(2 : ℝ) ^ (s / c₀)⌋₊ + extra n) →
      ∃ solver : TwoCodes K n → Law (Option (Perm (Fin n))), M.Has solver ⌊(2 : ℝ) ^ s⌋₊ ∧ SolvesEveryInstance solver := by
  obtain ⟨c₀, c₁, pos, two, small⟩ := exists_small_solver babai poly
  refine ⟨c₀, c₁, pos, fun a => ?_⟩
  have wiring := le_quasiPolynomial (p := fun n => 2 * (16 * (n * (n * (2 * n ^ a))) + 4 * (n ^ 2 * (n * n)))) (by fun_prop) two
  filter_upwards [small a, wiring, eventually_ge_atTop 2] with n small wiring large K s range M T separates circuit
  obtain ⟨solver, size, correct⟩ := small K s range M T separates circuit
  obtain ⟨generators, top⟩ := exists_generators_top n
  have wires : HasCirc (fun I : TwoCodes K n => (I, generators)) 0 := IsProj.hasCirc (by fun_prop)
  have wired := M.bind (M.ofClassical (hasRandomCirc_pure wires)) size
  refine ⟨fun I => solver (I, generators), M.mono wired ?_, fun I => le_trans ?_ (top ▸ correct I generators)⟩
  · have codes : len (Matrix (Fin n) (Fin n) K) ≤ n * (n * (2 * n ^ a)) := by
      show len (Fin n → Fin n → K) ≤ _
      simp only [len_fun, Fintype.card_fin]
      gcongr
      exact K.len_le.trans (Nat.mul_le_mul_left _ range.natLog_card_le)
    have group : len (Fin (n ^ 2) → Perm (Fin n)) ≤ n ^ 2 * (n * n) := by
      show len (Fin (n ^ 2) → Fin n → Fin n) ≤ _
      simp only [len_fun, len_fin, Fintype.card_fin]
      gcongr
      exact Nat.clog_le_of_le_pow n.lt_two_pow_self.le
    trans 16 * (n * (n * (2 * n ^ a))) + 4 * (n ^ 2 * (n * n)) + ⌊(2 : ℝ) ^ (s - 1)⌋₊
    · simp only [len_prod]
      omega
    · refine Nat.le_floor ?_
      rw [Nat.cast_add]
      rw [Nat.cast_mul, Nat.cast_two] at wiring
      linarith [(Nat.floor_le (rpow_nonneg two_pos.le (s - 1))).trans_eq (rpow_sub_one two_ne_zero s),
        rpow_le_rpow_of_exponent_le one_le_two range.polylog_le]
  · linarith [one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (one_le_two (α := ℝ)) large)]

end WorstCaseEquivalence
