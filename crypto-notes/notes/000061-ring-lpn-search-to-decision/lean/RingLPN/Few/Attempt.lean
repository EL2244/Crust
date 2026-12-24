import RingLPN.Detector.Efficient
import RingLPN.Few.Decode
import RingLPN.Few.Positions
import RingLPN.Solver.Attempt
import Shared.Complexity.PolyTime.Calculus.MoreNumbers
import Shared.LinearAlgebra.GrowthTactic

/-!
# The solver with few samples (Section 7)

The errors of the distinguisher are split into so many parts that, at some level `k`, one more part of background lengthens
the fingerprints by a factor of at most `1.001`. At that level Lemma 7.3 finds error-free positions, and elimination does the
rest. The paper estimates the `V_k` in order to choose `k` and the threshold. Here both are guessed, as `s(1)` is.
-/

noncomputable section
namespace RingLPN.Few
open Complexity Cryptography Filter

variable (c : ℕ)

/-- The number `K = Θ(log n)` of parts. It is so large that `1.001 ^ (K - 1) ≥ n ^ (2 c + 4)`. -/
def parts (n : ℕ) : ℕ := 1000 * ((Nat.log 2 n + 1) * (2 * c + 4)) + 1

/-- A guess consists of the hybrid `(i, t)`, the level `k`, the threshold `θ` and the parity `σ` of the secret. -/
abbrev Guess (p : Nat.Primes × ℕ) : Type :=
  Fin p.2 × Fin (p.1.val ^ 2) × Fin (parts c p.1) × Fin (p.1.val ^ (4 * c + 10) + 1) × F2

/-- There are `4 c + 11` groups of `ℓ` samples. -/
abbrev Index (p : Nat.Primes × ℕ) : Type := Fin (4 * c + 10 + 1) × Fin p.2

/-- The first four groups are searched for error-free positions. -/
def turn : Fin 4 → Fin (4 * c + 10 + 1) := Fin.castLE (by omega)

/-- The algorithm of Theorem 7.1, for one guess. One part consists of the errors of `4 c + 11` samples. -/
def attempt : Attempt (Guess c) (Index c) := fun p μ (i, t, k, θ, σ) D S =>
  let K := parts c p.1
  let estimate := estimateScore (symmetrized D i t) i K ((4 * c + 10 + 1 : ℕ) * μ) k (K - (k + 1))
  (decode (positions estimate i σ θ) (turn c) i σ fun t i => S (t, i)).map fun s => [s]

theorem attempt_implementable : (attempt c).Implementable := by
  intro α e Q _ O p μ g D S hp hμ hg hD hS
  simp only [attempt, decode, positions, totalScore]
  unfold combine mix shiftedSum equations parts
  ptime [Listed.piConst, PTime.sumInt]

theorem lg_le_parts (n : ℕ) : lg n ≤ parts c n := by
  have le : Nat.log 2 n + 1 ≤ parts c n := by
    have := Nat.le_mul_of_pos_right (Nat.log 2 n + 1) (Nat.succ_pos (2 * c + 3))
    unfold parts
    lia
  exact (Real.logb_lt_natLog_two_add_one n).le.trans (by exact_mod_cast le)

theorem parts_le {n : ℕ} (h : 1 ≤ lg n) : parts c n ≤ (4000 * c + 8001) * lg n := by
  have le : Nat.log 2 n + 1 ≤ 2 * lg n := by linarith [show _ ≤ lg n from Real.natLog_two_le_logb n]
  simp only [parts]
  push_cast
  linarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg c)]

/-- With that many parts, there is a level at which the fingerprints hardly grow. -/
theorem exists_flat_level {n : Nat.Primes} {ℓ : ℕ} {det : Detector n ℓ} (valid : det.Valid)
    (noticeable : 1 / (n : ℝ) ^ (2 * c + 4) ≤ det.V 1) :
    ∃ k, 1 ≤ k ∧ k < parts c n ∧ det.V (k + 1) ≤ 1.001 * det.V k := by
  have two : (2 : ℝ) ≤ 1.001 ^ 1000 := le_trans (by norm_num)
    ((one_add_mul_le_pow (a := (0.001 : ℝ)) (by norm_num) 1000).trans_eq (congrArg (· ^ 1000) (by norm_num)))
  have growth : (n : ℝ) ^ (2 * c + 4) ≤ 1.001 ^ (1000 * ((Nat.log 2 n + 1) * (2 * c + 4))) := by
    rw [pow_mul, pow_mul]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans ?_ (pow_le_pow_left₀ zero_le_two two _)) _
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n.val).le
  have power : (0 : ℝ) < (n : ℝ) ^ (2 * c + 4) := pow_pos cast_pos _
  obtain ⟨k, one, le, flat⟩ := valid.exists_level (ρ := 1.001) (m := 1000 * ((Nat.log 2 n + 1) * (2 * c + 4))) (by norm_num)
    (Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    (((div_le_iff₀' power).1 noticeable).trans
      (mul_le_mul_of_nonneg_right growth ((one_div_pos.2 power).le.trans noticeable)))
  exact ⟨k, one, Nat.lt_succ_of_le le, flat⟩

/-- The sizes (7.1): one part has `Ω(log² n)` errors, and `o(√n)`. -/
theorem part_sizes : ∀ᶠ n : ℕ in atTop, ∀ μ : ℝ, lg n ^ 3 ≤ parts c n * μ → parts c n * μ ≤ 3 * (c * √n) →
    1 ≤ μ ∧ 10 ^ 5 * Real.exp (-(μ / 3)) ≤ (1 / (n : ℝ) ^ (2 * c + 4)) ^ 2 ∧ 10 ^ 6 * μ ^ 2 + 1 ≤ n := by
  have sizes (C : ℝ) (pos : 0 < C) : ∀ᶠ n : ℕ in atTop, 1 ≤ lg n ∧ 1 ≤ lg n ^ 2 / C ∧
      10 ^ 5 * Real.exp (-(lg n ^ 2 / C / 3)) ≤ (1 / (n : ℝ) ^ (2 * c + 4)) ^ 2 ∧
      10 ^ 6 * (3 * (c * √n) / lg n) ^ 2 + 1 ≤ n := by
    unfold lg
    growth
  filter_upwards [sizes (4000 * c + 8001) (by positivity)] with n ⟨log, one, large, small⟩ μ least most
  have nonneg : 0 ≤ μ := nonneg_of_mul_nonneg_right (le_trans (by positivity) least) (by linarith [lg_le_parts c n])
  have lower : lg n ^ 2 / (4000 * c + 8001) ≤ μ := (div_le_iff₀ (by positivity)).2 (le_of_mul_le_mul_left
    (by linarith [mul_le_mul_of_nonneg_right (parts_le c log) nonneg]) (zero_lt_one.trans_le log))
  have upper : μ ≤ 3 * (c * √n) / lg n :=
    (le_div_iff₀' (by linarith)).2 ((mul_le_mul_of_nonneg_right (lg_le_parts c n) nonneg).trans most)
  exact ⟨one.trans lower, le_trans (by gcongr) large, le_trans (by gcongr) small⟩

/-- Some hybrid and some level meet the hypotheses of Lemma 7.3. -/
theorem exists_suitable : ∀ᶠ n : Nat.Primes in cofinite, ∀ (ℓ : ℕ) (μ μ₀ : ℝ) (D : Distinguisher n ℓ),
    μ = (4 * c + 10 + 1 : ℕ) * μ₀ → 1 ≤ ℓ → lg n ^ 3 ≤ parts c n * μ → parts c n * μ ≤ 3 * (c * √n) →
    ℓ / (2 * (n : ℝ) ^ c) ≤ decisionAdvantage D (poisson n (parts c n * μ)) →
      ∃ i, ∃ t < n.val ^ 2, ∃ k, Suitable (detector D i t (parts c n) μ) k (4 * c + 10) μ₀ := by
  have sizes : ∀ᶠ n : ℕ in atTop, (10 ^ 5 : ℝ) ≤ n ∧ 1 ≤ √n ∧ lg n ^ 2 ≤ lg n ^ 3 := by unfold lg; growth
  filter_upwards [sizes.primes, (part_sizes c).primes, exists_fingerprints c] with n ⟨big, root, cube⟩ sizes fingerprints
  intro ℓ μ μ₀ D part hℓ least most advantage
  have pos : (0 : ℝ) < n := cast_pos
  have tiny : (0 : ℝ) < 1 / (n : ℝ) ^ (2 * c + 4) := by positivity
  have mixtures : 10 ^ 5 * n ≤ (n : ℝ) ^ (4 * c + 10) * (1 / (n : ℝ) ^ (2 * c + 4)) ^ 2 :=
    (mul_le_mul_of_nonneg_right big pos.le).trans_eq (by field_simp; ring)
  obtain ⟨one, large, small⟩ := sizes μ least most
  obtain ⟨i, t, ht, noticeable⟩ := fingerprints ℓ (parts c n) μ D hℓ one (cube.trans least) advantage
  replace noticeable := (div_le_div_of_nonneg_right root (pow_pos pos _).le).trans noticeable
  have valid := detector_valid D i t (parts c n) one
  obtain ⟨k, first, level, flat⟩ := exists_flat_level c valid noticeable
  have long := noticeable.trans (valid.V_mono first level.le)
  have square := pow_le_pow_left₀ tiny.le long 2
  exact ⟨i, t, ht, k, valid, level, part, tiny.trans_le long, flat, large.trans square, small,
    mixtures.trans (mul_le_mul_of_nonneg_left square (pow_pos pos _).le)⟩

theorem estimates_estimateScore {n : Nat.Primes} {ℓ : ℕ} (D : Distinguisher n ℓ) (i : Fin ℓ) (t K : ℕ) (μ : ℝ) (k : ℕ) :
    Estimates (estimateScore (symmetrized D i t) i K μ k (K - (k + 1))) (detector D i t K μ) k :=
  ⟨fun j _ _ => abs_estimateScore_le (symmetrized D i t) i K μ k j, fun j => ex_estimateScore D i t K μ k j⟩

/-- With that hybrid and level, the threshold `V / 2` and the right parity, the attempt succeeds. -/
theorem exists_guess {n : Nat.Primes} {ℓ t k : ℕ} {D : Distinguisher n ℓ} {i : Fin ℓ} {μ : ℝ} (big : 100 ≤ n.val)
    (ht : t < n.val ^ 2) (h : Suitable (detector D i t (parts c n) ((4 * c + 10 + 1 : ℕ) * μ)) k (4 * c + 10) μ) (s : R n) :
    ∃ g, 4 / 5 ≤ (((sample (poisson n μ) s).iid (Index c (n, ℓ))).bind (attempt c (n, ℓ) μ g D)).pr (s ∈ ·) := by
  have threshold {V : ℝ} (le : V ≤ 1) : ⌈(n : ℝ) ^ (4 * c + 10) * (V / 2)⌉₊ < n.val ^ (4 * c + 10) + 1 :=
    Nat.lt_succ_of_le (Nat.ceil_le.2 (by push_cast; exact mul_le_of_le_one_right (pow_pos cast_pos _).le (by linarith)))
  have grouped (A : (Fin (4 * c + 10 + 1) → Samples n ℓ) → Law (R n)) :
      (((sample (poisson n μ) s).iid (Index c (n, ℓ))).bind fun S => (A fun t i => S (t, i)).map fun s => [s]).pr (s ∈ ·) =
        (((samples ℓ (poisson n μ) s).iid (Fin (4 * c + 10 + 1))).bind A).pr (· = s) := by
    rw [Law.iid, Law.pi_uncurry]
    simp only [Law.map_bind, Law.pr_bind, Law.pr_map, List.mem_singleton, eq_comm (a := s), samples]
  have estimates : Estimates _ (detector D i t (parts c n) ((4 * c + 10 + 1 : ℕ) * μ)) k := estimates_estimateScore ..
  have decodes := le_pr_decode (turn := turn c) big (Fin.castLE_injective _) h.pr_notMem_sure_le
    (h.pr_positions_le estimates (n.2.odd_of_ne_two (by omega)) s)
  rw [← grouped] at decodes
  exact ⟨(i, ⟨t, ht⟩, ⟨k, h.level⟩, ⟨_, threshold (h.valid.V_le_one k)⟩, s.parity), by unfold attempt; exact decodes⟩

theorem attempt_succeeds :
    (attempt c).Succeeds c (fun n => lg n ^ 3) (fun n => c * √n) fun n => parts c n * (4 * c + 10 + 1) := by
  filter_upwards [exists_suitable c, (eventually_ge_atTop 100).primes] with n suitable big ℓ μ D hℓ least most advantage
  rw [Nat.cast_mul, mul_assoc] at least most advantage
  obtain ⟨i, t, ht, k, h⟩ := suitable ℓ _ μ D rfl hℓ least most advantage
  exact exists_guess c big ht h

end RingLPN.Few
