import CollisionMemory.Explicit.ClosedFormula
import CollisionMemory.LargeDomains

/-!
# Real sizes (Theorem 10.3 and Table 3)

We run the recursion over the levels with parameters that were chosen numerically. The recursion has the shape of the
paper's equation 10.1, with the constants of our own estimates. Each row is checked by interval arithmetic in Lean's kernel.
-/

noncomputable section
namespace CollisionMemory
open Shared.Quantum Dial

/-- Starting from the bound `(A, E)` for `t` queries, the levels lead to a number of queries and a slope that satisfy `goal`.
A level `(K, q)` joins `K` segments, on a disk whose radius is set by `q`. -/
def Climbs (S : ℕ) (lam : ℝ) (goal : ℕ → ℝ → Prop) : List (ℕ × ℝ) → (t : ℕ) → (A E : ℝ) → Prop
  | [], t, A, _ => goal t A
  | (K, q) :: levels, t, A, E =>
    let ρ := 0.999 * (q / E) / Real.exp q
    1 ≤ (K : ℝ) ∧ 0 < q ∧ ρ ≤ 1 ∧ 4 ≤ ρ * Real.exp lam ∧ Climbs S lam goal levels (K * t)
      (1.52 * K / ρ * (0.36 * S + 20 + (q / E * A + 8) + 0.0912 * ((K + 1) * t * Λ (K * t) S * ρ) ^ 2))
      (1 + 1.52 * K / ρ * (2 * lam + 4))

/-- **The recursion over the levels.** -/
theorem Climbs.exists_bound {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {S t : ℕ} {lam h A E : ℝ}
    {goal : ℕ → ℝ → Prop} {levels : List (ℕ × ℝ)} (climbs : Climbs S lam goal levels t A E) (S_pos : 1 ≤ S) (S_le : S ≤ t)
    (tiny : Tiny X Y 1000 h lam) (bound : (collisionDial X Y 1000).CoeffBound t S A E) :
    ∃ T A E, (collisionDial X Y 1000).CoeffBound T S A E ∧ goal T A := by
  induction levels generalizing t A E with
  | nil => exact ⟨t, A, E, bound, climbs⟩
  | cons level levels ih =>
    obtain ⟨K, q⟩ := level
    obtain ⟨K_pos, q_pos, ρ_le, radius, rest⟩ := climbs
    have E_pos := zero_lt_one.trans_le bound.one_le
    have := bound.nonneg
    refine ih rest (S_le.trans (Nat.le_mul_of_pos_left t (Nat.one_le_cast.1 K_pos)))
      (join_segments le_rfl S_pos S_le le_rfl (by positivity) ρ_le ⟨tiny.input, radius⟩ (by positivity) fun θ hθ =>
        bound.sizeBound (div_pos q_pos E_pos) ?_)
    rwa [div_mul_cancel₀ _ E_pos.ne', ← le_div_iff₀ (Real.exp_pos q)]

/-- The numerical conditions for a row of the table. The first level joins `K` segments of `t` queries on an ellipse of height `h`.
We work with `N²` positions, and the last term pays for the passage to any number of positions. -/
def Certificate (n s : ℕ) (e : ℝ) (t K : ℕ) (h : ℝ) (levels : List (ℕ × ℝ)) : Prop :=
  let S : ℕ := 2 ^ s
  let lam : ℝ := 4.2 * n + 34
  (S : ℝ) ≤ K * t ∧ (S : ℝ) ≤ t ∧ 0 < h ∧ h * √t ≤ 6e-5 ∧
  10 ^ 7 * ((2 ^ n) ^ 2) ^ 2 * (6 * 1000 * 2 ^ n) ^ 2 ≤ Real.exp lam ∧ 4 ≤ h * Real.exp lam ∧
  32 * (100 * t ^ 2 + 0.2736 * (K * t * Λ (K * t) S) ^ 2) * h ≤ 9 * (2.81 * t * √t) ∧
  Climbs S lam (fun T A => (2 : ℝ) ^ e ≤ T ∧ (3 + 2.56 * (A + 1)) ^ 2 / 2 ^ n + 27 * (2 * T + 2) ^ 3 / (2 ^ n) ^ 2 < 1 / 2)
    levels (K * t)
    (1.084 * K / h * (0.36 * S + 20 + 2.81 * t * √t * h + 100 * (t * h) ^ 2 + 0.0912 * ((K + 1) * t * Λ (K * t) S * h) ^ 2))
    (1 + 1.084 * K / h * (2 * lam + 4))

theorem needsQueries_of_certificate {n s : ℕ} {e : ℝ} (t K : ℕ) (h : ℝ) (levels : List (ℕ × ℝ))
    (certificate : Certificate n s e t K h levels) : NeedsQueries n s e := by
  obtain ⟨S_le', S_le, h_pos, small, input, radius, steep, climbs⟩ := certificate
  have tiny : Tiny (Fin ((2 ^ n) ^ 2)) (Fin (2 ^ n)) 1000 h (4.2 * n + 34) :=
    ⟨by simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using input, radius⟩
  obtain ⟨T₀, A, E, bound, many, unlikely⟩ := climbs.exists_bound Nat.one_le_two_pow (by exact_mod_cast S_le') tiny
    (first_level Nat.one_le_two_pow (Nat.cast_le.1 S_le) h_pos small tiny steep)
  refine fun M T algorithm within succeeds => lt_of_not_ge fun few => ?_
  have le := collisionProb_le_of_positions (T := T₀) (S := 2 ^ s) ((2 ^ n) ^ 2)
    (fun _ within => bound.collisionProb_le within le_rfl le_rfl) algorithm
    ⟨fun P hP => (within.1 P hP).trans (Nat.cast_le.1 (few.trans many)), within.2⟩
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at le
  exact (succeeds.trans le).not_gt unlikely

/-- For a large memory, one level is best, and we use the closed formula. -/
theorem needsQueries_of_closed_formula {n s : ℕ} {e : ℝ} (T₀ : ℕ) (sizes : 3 ≤ 2 ^ n ∧ 2 ^ 10 ≤ 2 ^ s ∧ 2 ^ 30 * 2 ^ s ≤ T₀)
    (check : (2 : ℝ) ^ e ≤ T₀ ∧ 54 * (Λ T₀ (2 ^ s) ^ 2 * (2 ^ s : ℕ) * T₀ ^ 8) ^ (1 / 3 : ℝ) / (2 ^ n : ℕ) < 1 / 2) :
    NeedsQueries n s e := fun M _ algorithm within succeeds => lt_of_not_ge fun few =>
  (succeeds.trans (closed_formula M (2 ^ n) T₀ (2 ^ s) algorithm sizes.1 sizes.2.1 sizes.2.2
    ⟨fun P hP => (within.1 P hP).trans (Nat.cast_le.1 (few.trans check.1)), within.2⟩)).not_gt check.2

/-- Unfolds the conditions and checks each of them by interval arithmetic. -/
local macro "check_numbers" : tactic => `(tactic|
  (simp only [Certificate, Climbs, Λ, ↓Nat.cast_mul, ↓Nat.cast_pow, Nat.cast_ofNat]; and_intros <;> numerical))

/-- **A 256-bit hash and a million bits of memory need more than `2 ^ 91` queries.** This takes two levels. -/
theorem million_bits : MillionBits :=
  needsQueries_of_certificate (143 * 10 ^ 17) 1100 8.3e-20 [(170000, 0.17)] (by check_numbers)

theorem rows_256 : NeedsQueries 256 10 93.5 ∧ NeedsQueries 256 30 89.2 ∧ NeedsQueries 256 40 87.3 ∧ NeedsQueries 256 50 85.7 :=
  ⟨needsQueries_of_certificate (730 * 10 ^ 14) 31 1.6e-15 [(6200, 0.14), (10 ^ 6, 0.23)] (by check_numbers),
    needsQueries_of_certificate (164 * 10 ^ 18) 150 1.75e-18 [(29000, 0.17)] (by check_numbers),
    needsQueries_of_certificate (253 * 10 ^ 19) 21 3.2e-17 [(3600, 0.17)] (by check_numbers),
    needsQueries_of_closed_formula (629 * 10 ^ 23) (by decide +kernel) (by check_numbers)⟩

theorem rows_384 :
    NeedsQueries 384 20 144.2 ∧ NeedsQueries 384 40 139.1 ∧ NeedsQueries 384 60 134.2 ∧ NeedsQueries 384 80 130.4 :=
  ⟨needsQueries_of_certificate (99 * 10 ^ 22) 26 4.2e-19 [(5700, 0.19), (980000, 0.26), (18 * 10 ^ 7, 0.29)]
      (by check_numbers),
    needsQueries_of_certificate (81 * 10 ^ 26) 220 7.1e-23 [(47000, 0.18), (9 * 10 ^ 6, 0.25)] (by check_numbers),
    needsQueries_of_certificate (51 * 10 ^ 30) 1500 2.2e-26 [(330000, 0.15)] (by check_numbers),
    needsQueries_of_certificate (93 * 10 ^ 32) 30 7.7e-24 [(6500, 0.17)] (by check_numbers)⟩

theorem rows_512 :
    NeedsQueries 512 20 199.0 ∧ NeedsQueries 512 40 193.1 ∧ NeedsQueries 512 60 187.5 ∧ NeedsQueries 512 80 182.3 :=
  ⟨needsQueries_of_certificate (54 * 10 ^ 27) 35 6.6e-22
      [(8500, 0.2), (19 * 10 ^ 5, 0.27), (37 * 10 ^ 7, 0.31), (72 * 10 ^ 9, 0.33)] (by check_numbers),
    needsQueries_of_certificate (147 * 10 ^ 31) 450 2.5e-26 [(130000, 0.14), (28 * 10 ^ 6, 0.23), (56 * 10 ^ 8, 0.29)]
      (by check_numbers),
    needsQueries_of_certificate (303 * 10 ^ 34) 27 2.1e-25 [(7300, 0.18), (15 * 10 ^ 5, 0.24), (31 * 10 ^ 7, 0.29)]
      (by check_numbers),
    needsQueries_of_certificate (31 * 10 ^ 39) 280 2.1e-29 [(67000, 0.18), (13 * 10 ^ 6, 0.24)] (by check_numbers)⟩

/-- **Table 3.** -/
theorem real_sizes : RealSizes :=
  let ⟨a, b, c, d⟩ := rows_256
  let ⟨e, f, g, h⟩ := rows_384
  ⟨a, million_bits, b, c, d, e, f, g, h, rows_512⟩

theorem above_cube_root : AboveCubeRoot :=
  needsQueries_of_closed_formula (488 * 10 ^ 23) (by decide +kernel) (by check_numbers)

end CollisionMemory
