import Superlinear.Universal

/-! # A sum that equals itself plus one half (Section 2 and Lemma 8.6)

Suppose that invariant sums could be halved. Halve the universal sum, and go on halving the pieces until they are small
enough for it to run. Then feed it the descriptions of its own pieces. Their total is the universal sum, so its value is
its own value plus 1/2. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Filter

/-- Halving `R` times divides the total size by `2 ^ R` and the number of sites by `2 ^ (a * R)`. The number of pieces
and the error grow by a factor of at most `c + 1` each time. The two conditions are those of `Halving`, for all rounds
at once. -/
theorem Halving.iterate {a c : ℕ} (halving : Halving a c) {K d w k σ : ℕ} (R : ℕ) {F : (Word K → Word d) → ℝ}
    (short : c * (2 ^ K * d + w * 4 ^ (k + a * R)) ≤ 2 ^ σ) (scales : σ + R + c ≤ w)
    (isSum : IsInvariantSum (arrays _ _) w (k + a * R) (2 ^ (σ + R)) F) :
    Splits (IsInvariantSum (arrays _ _) w k (2 ^ σ)) ((c + 1) ^ R) ((c + 1) ^ R / 2 ^ k) (fun _ => True) F := by
  induction R generalizing F with
  | zero => exact .single isSum fun _ _ => (NearModOne.of_eq rfl).mono (by positivity)
  | succ R ih =>
    replace short : c * (2 ^ K * d + w * 4 ^ (k + a * R)) ≤ 2 ^ σ := le_trans (by gcongr <;> omega) short
    rw [Nat.mul_succ, ← Nat.add_assoc] at isSum
    -- Halve once, and then halve every piece `R` times.
    have once := halving K d w (k + a * R) (σ + R) F (short.trans two_pow_le) (by omega) isSum
    have all := once.bind (by positivity) fun S piece => ih short (by omega) piece
    refine all.mono (fun _ h => h) (by rw [Nat.pow_succ']; gcongr; omega) ?_
    have firstError : (1 : ℝ) / 2 ^ (k + a * R) ≤ (c + 1) ^ R / 2 ^ k :=
      div_le_div₀ (by positivity) (one_le_pow₀ (by simp)) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (add_le_add firstError le_rfl).trans (le_of_eq (by ring))

/-- The universal sum is too large by the factor `n ^ 3`. If `n` is a large power of two, the number `R` of halvings
that remove this factor is tiny beside `n`. -/
theorem exists_few_halvings (C n₀ : ℕ) : ∃ n ≥ n₀, ∃ R > 0, n ^ 3 = 2 ^ R ∧ C * R ≤ n := by
  obtain ⟨t, large, square⟩ :=
    ((eventually_ge_atTop (n₀ + 3 * C + 1)).and (by growth : ∀ᶠ t : ℕ in atTop, t * t ≤ 2 ^ t)).exists
  refine ⟨2 ^ t, le_trans (by omega) Nat.lt_two_pow_self.le, 3 * t, by omega, by ring, ?_⟩
  linarith [Nat.mul_le_mul_right t (by omega : 3 * C ≤ t)]

/-- The input of the universal sum is short, and its sites are few, as `Halving` requires. -/
theorem universal_input_short {c n r : ℕ} (few : r + c < n) :
    c * (2 ^ (3 * n + r) * 2 ^ (19 * n) + 30 * n * 4 ^ (3 * n + r)) ≤ 2 ^ (23 * n + r) := by
  have input : 2 ^ (3 * n + r) * 2 ^ (19 * n) ≤ 2 ^ (22 * n + r) := by rw [← pow_add]; exact two_pow_le
  have sites : 30 * n * 4 ^ (3 * n + r) ≤ 2 ^ (22 * n + r) :=
    calc _ ≤ 2 ^ 5 * 2 ^ n * (2 ^ 2) ^ (3 * n + r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) Nat.lt_two_pow_self.le)
      _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact two_pow_le
  calc _ ≤ 2 ^ c * 2 ^ (22 * n + r + 1) := Nat.mul_le_mul Nat.lt_two_pow_self.le (by rw [pow_succ]; omega)
    _ ≤ _ := by rw [← pow_add]; exact two_pow_le

/-- **Lemma 8.6.** Invariant sums cannot be halved. -/
theorem no_halving (a c : ℕ) : ¬Halving a c := by
  intro halving
  obtain ⟨n₀, universal⟩ := eventually_atTop.1 universal_sum
  obtain ⟨n, large, R, R0, factor, few⟩ := exists_few_halvings (a + c + 2) n₀
  have cR : c ≤ c * R := Nat.le_mul_of_pos_right c R0
  simp only [Nat.add_mul] at few
  have fewPieces : (c + 1) ^ R * 4 ≤ 2 ^ n :=
    calc _ ≤ (2 ^ c) ^ R * 2 ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
      _ ≤ 2 ^ n := by rw [← pow_mul, ← pow_add]; exact two_pow_le
  have smallError : ((c : ℝ) + 1) ^ R / 2 ^ (3 * n) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast fewPieces.trans (two_pow_le (b := 3 * n))
  -- Take the universal sum, with enough sites for `R` halvings.
  obtain ⟨V, isSum, universal⟩ := universal n large (a * R) (by omega)
  -- Halve it until its pieces are small enough for it to run.
  obtain ⟨pieces, count, small, near⟩ := halving.iterate R (universal_input_short (by omega)) (by omega)
    (isSum.mono (le_of_eq (by rw [factor]; ring)))
  -- Feed it the descriptions of these pieces.
  obtain ⟨x, value⟩ := universal pieces (by have := Nat.two_pow_pos n; omega) small
  -- On this input it is close to their total, and it is also 1/2 more than their total.
  have close : NearModOne (1 / 4) (V x) (pieces.sum x) := (near x trivial).mono smallError
  exact not_nearModOne_half_add _ (value ▸ close)

end Superlinear
