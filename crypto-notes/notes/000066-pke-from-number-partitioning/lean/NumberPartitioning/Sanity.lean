import NumberPartitioning.Statements
import NumberPartitioning.Sanity.FewDigits
import NumberPartitioning.Sanity.LighterSide
import NumberPartitioning.Parameters.Choice
import NumberPartitioning.Scheme.Range
import Shared.Quantum.Circuits.Indist
import Shared.LinearAlgebra.GrowthTactic

/-!
# Checks on the definitions

Nothing here is needed for the theorems. These are the facts that a reader might want to see before believing that the
definitions mean what they should.
-/

namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum MeasureTheory Filter
variable {N t s : ℕ} {δ p : ℝ}

/-! ## The assumptions -/

/-- A circuit must read its input to refute Part(g). Whatever its size, a circuit that reads `t` digits of each number rarely
cancels many more than `t` bits. -/
theorem few_digits_do_not_partition (N_pos : 0 < N) (nonneg : 0 ≤ δ) (can : CanPartition N t s δ p) :
    p ≤ 2 ^ t * (2 * δ) := by
  obtain ⟨A, -, succeeds⟩ := can
  refine succeeds.trans (le_trans ?_ (integral_success_le A nonneg ⟨0, N_pos⟩))
  exact integral_mono (integrable_success A δ) (integrable_success A δ) fun a => Law.pr_mono _ fun x hx => ⟨hx.1 _, hx.2⟩

/-- The same for Bal(C). -/
theorem few_digits_do_not_balance (nonneg : 0 ≤ δ) (can : CanBalance N t s δ p) : p ≤ N * (2 ^ t * (2 * δ)) := by
  obtain ⟨A, -, succeeds⟩ := can
  have integrable (i : Fin N) (_ : i ∈ Finset.univ) := integrable_success (allowed := fun x => (x i).val ≠ 0) A δ
  have mean := ex_le_integral (G := 1) (φ := fun _ => p) (integrable_finsetSum _ integrable)
    (fun _ => Finset.sum_nonneg fun _ _ => Law.pr_nonneg _ _) fun _ a mem _ => (succeeds a mem).trans <|
      le_trans (Law.pr_mono _ fun x hx => hx.1.imp fun _ used => ⟨used, hx.2⟩) (Law.pr_exists_le _ _)
  rw [Law.ex_const, integral_finsetSum _ integrable] at mean
  exact mean.trans ((Finset.sum_le_sum fun i _ => integral_success_le A nonneg i).trans (by simp))

/-- The circuits can do what is easy. Putting each number on the lighter side reaches discrepancy 2, even from truncated
numbers. -/
theorem rough_partitions_are_easy : ¬PartitioningIsHard fun _ => -1 := by
  intro hard
  obtain ⟨a, greedy⟩ := lighter_side_on_the_grid
  obtain ⟨c, to_reals⟩ := from_grid_to_reals a
  obtain ⟨N₀, cannot⟩ := eventually_atTop.1 (hard (c + 2))
  obtain ⟨m, large, beyond⟩ : ∃ m, 4 ≤ m ∧ N₀ ≤ m := ⟨N₀ + 4, by omega, by omega⟩
  have can := to_reals (greedy (2 ^ m) m (by omega) Nat.one_le_two_pow) (by omega) Nat.one_le_two_pow le_rfl
  refine cannot (2 ^ m) (beyond.trans Nat.lt_two_pow_self.le) ?_
  rw [Nat.log_pow one_lt_two, neg_neg, Real.rpow_one]
  have digits : 3 * m + 1 ≤ m ^ 2 := by have := Nat.mul_le_mul_right m large; rw [sq]; omega
  have half : (1 : ℝ) / 2 ^ (2 * m) ≤ 1 / 2 ^ 1 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two (by omega))
  refine can.mono (digits.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))) ((div_le_iff₀ (by positivity)).2 ?_) (by linarith)
  push_cast
  linarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) (show m ≤ 3 * m by omega)]

/-- The same for balancing: a single number is at most 1. -/
theorem rough_balancing_is_easy : ¬BalancingIsHard 0 := by
  intro hard
  obtain ⟨N, cannot, large⟩ := ((hard 1).and (eventually_ge_atTop 16)).exists
  have log : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le one_lt_two large
  let first : Fin N := ⟨0, by omega⟩
  let x (i : Fin N) : Coeff 1 := if i = first then ⟨1, by omega⟩ else 0
  have value (i : Fin N) : ((x i).val : ℝ) = if i = first then 1 else 0 := by simp only [x]; split_ifs <;> simp
  refine cannot ⟨fun _ => .pure x, (((IsProj.const x).hasCirc (s := 0)).hasQCirc subset_rfl).mono ?_, fun a mem => ?_⟩
  · have := Nat.mul_le_mul_left N (Coeff.len_le 1)
    have := Nat.mul_le_mul_left N log
    rw [len_fun, Fintype.card_fin, pow_one]
    omega
  · refine le_trans (by norm_num) (ite_eq_left ⟨⟨first, by simp [x]⟩, ?_⟩).ge
    simpa [combination, value, abs_of_nonneg (mem first).1] using (mem first).2

/-- Part(g) is not contradictory. It holds for `g N = N`, since a circuit reads far fewer digits. -/
theorem too_many_bits_are_hard : PartitioningIsHard fun N => N := by
  intro c
  filter_upwards [eventually_gt_atTop 0, (by growth : ∀ᶠ N : ℕ in atTop, Nat.log 2 N ^ c + 3 ≤ N)] with N pos long can
  have bound := few_digits_do_not_partition pos (by positivity) can
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at bound
  have : (2 : ℝ) ^ (Nat.log 2 N ^ c + 3) ≤ 2 ^ N := pow_le_pow_right₀ one_le_two long
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at bound
  rw [pow_add] at this
  linarith [pow_pos (two_pos (α := ℝ)) (Nat.log 2 N ^ c)]

/-- Every list can be balanced, since two of its `2 ^ N` subset sums are within about `N / 2 ^ N`. -/
theorem balancing_exists {a : Fin N → ℝ} (mem : ∀ i, a i ∈ Set.Icc 0 1) (pos : 0 < δ) (room : N / δ + 1 < 2 ^ N) :
    ∃ x, IsBalancing δ a x := by
  have nonneg (S : Finset (Fin N)) : 0 ≤ (∑ i ∈ S, a i) / δ := div_nonneg (Finset.sum_nonneg fun i _ => (mem i).1) pos.le
  have le (S : Finset (Fin N)) : ∑ i ∈ S, a i ≤ N :=
    (Finset.sum_le_sum fun i _ => (mem i).2).trans (by simpa using S.card_le_univ)
  have few : ⌊N / δ⌋₊ + 1 < 2 ^ N := by
    exact_mod_cast lt_of_le_of_lt (add_le_add (Nat.floor_le (div_nonneg N.cast_nonneg pos.le)) le_rfl) room
  obtain ⟨S, -, T, -, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .univ) (t := .Iic ⌊N / δ⌋₊)
    (f := fun S : Finset (Fin N) => ⌊(∑ i ∈ S, a i) / δ⌋₊) (by simpa using few)
    fun S _ => Finset.mem_Iic.2 (Nat.floor_le_floor (div_le_div_of_nonneg_right (le S) pos.le))
  refine ⟨fun i => ⟨(if i ∈ S then 1 else 0) - if i ∈ T then 1 else 0, by split_ifs <;> omega⟩, ?_, ?_⟩
  · obtain ⟨i, differs⟩ := not_forall.1 (mt Finset.ext ne)
    exact ⟨i, by by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at differs ⊢⟩
  · have floors : ⌊(∑ i ∈ S, a i) / δ⌋ = ⌊(∑ i ∈ T, a i) / δ⌋ := by
      rw [← Int.natCast_floor_eq_floor (nonneg S), ← Int.natCast_floor_eq_floor (nonneg T), same]
    have near := (Int.abs_sub_lt_one_of_floor_eq_floor floors).le
    rw [← sub_div, abs_div, abs_of_pos pos, div_le_one pos] at near
    simpa [combination, sub_mul, Finset.sum_sub_distrib, apply_ite Int.cast] using near

/-- The norm in the hypothesis on block reduction is the Euclidean one. -/
theorem norm_is_euclidean {r : ℕ} (v : Fin r → ℤ) : ‖WithLp.toLp 2 v‖ = √(∑ i, (v i : ℝ) ^ 2) := by
  simp [PiLp.norm_eq_of_L2, Int.norm_eq_abs]

/-- What block reduction approximates exists: every lattice other than zero has a shortest nonzero vector. -/
theorem shortest_vector_exists {r : ℕ} {L : Submodule ℤ (Fin r → ℤ)} (ne : L ≠ ⊥) : ∃ v, IsNearlyShortest 1 L v := by
  obtain ⟨u, mem, nonzero⟩ := L.ne_bot_iff.1 ne
  obtain ⟨v, ⟨mem, nonzero⟩, least⟩ := exists_minimalFor_of_wellFoundedLT (fun v => v ∈ L ∧ v ≠ 0)
    (fun v => ∑ i, (v i).natAbs ^ 2) ⟨u, mem, nonzero⟩
  refine ⟨v, mem, nonzero, fun w hw ne => ?_⟩
  rw [one_mul, norm_is_euclidean, norm_is_euclidean]
  have cast (z : Fin r → ℤ) : ∑ i, (z i : ℝ) ^ 2 = (∑ i, (z i).natAbs ^ 2 : ℕ) := by simp
  rw [cast, cast]
  exact Real.sqrt_le_sqrt (Nat.cast_le.2 (le_of_not_gt fun lt => lt.not_ge (least ⟨hw, ne⟩ lt.le)))

/-- No vector is shorter than the shortest. -/
theorem IsNearlyShortest.one_le {r : ℕ} {γ : ℝ} {L : Submodule ℤ (Fin r → ℤ)} {v : Fin r → ℤ}
    (h : IsNearlyShortest γ L v) : 1 ≤ γ :=
  (le_mul_iff_one_le_left (norm_pos_iff.2 (by simpa using h.2.1))).1 (h.2.2 v h.1 h.2.1)

/-- The solvers of Theorem 6.1 exist once the list is longer than the modulus has bits, since two subset sums are equal. -/
theorem solver_exists {q M : ℕ} [NeZero q] (long : q < 2 ^ M) : ∃ S : Solver q (Fin M) 1, successRate S = 1 := by
  have relation (a : Fin M → ZMod q) : ∃ x : Fin M → Coeff 1, IsRelation a x := by
    obtain ⟨S, T, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun S : Finset (Fin M) => ∑ i ∈ S, a i)
      (by simpa using long)
    refine ⟨fun i => ⟨(if i ∈ S then 1 else 0) - if i ∈ T then 1 else 0, by split_ifs <;> omega⟩, ?_, ?_⟩
    · obtain ⟨i, differs⟩ := not_forall.1 (mt Finset.ext ne)
      exact ⟨i, by by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at differs ⊢⟩
    · simpa [combination, sub_mul, Finset.sum_sub_distrib, apply_ite Int.cast, sub_eq_zero] using same
  choose x hx using relation
  exact ⟨fun a => .pure (x a), (Law.ex_congr _ fun a => ite_eq_left (hx a)).trans (Law.ex_const _ 1)⟩

/-! ## The conclusion -/

/-- A scheme that sends the bit as it is never errs, and a circuit without gates breaks it. -/
theorem sending_the_bit_is_broken :
    let E : Encryption Unit Unit F2 F2 := ⟨.pure ((), ()), fun _ β => .pure β, fun _ c => some c⟩
    E.Correct 0 ∧ BrokenAtSize E 1 ∧ ∀ S ε, QuantumSecure E S ε → 1 ≤ ε := by
  intro E
  have reads : advantage (fun v : Unit × F2 => (Law.pure v).map Prod.snd) (E.view fun _ => 0) (E.view fun _ => 1) = 1 := by
    simp [advantage, Encryption.view, E, Law.pr, Law.pure]
  exact ⟨fun β => by simp [Encryption.error, E, Law.pr, Law.pure], ⟨_, hasQCirc_id.snd, by rw [reads]; norm_num⟩,
    fun S ε secure => reads.ge.trans (secure _ hasQCirc_id.snd)⟩

/-- A scheme that sends nothing about the bit is secure and unbroken, and errs at least half the time on one of the two
messages. -/
theorem ignoring_the_bit_is_wrong {PK SK C : Type} [Bits PK] [Bits C] (E : Encryption PK SK F2 C)
    (same : ∀ pk, E.enc pk 0 = E.enc pk 1) :
    (∀ S, QuantumSecure E S 0) ∧ (∀ B, 0 < B → ¬BrokenAtSize E B) ∧ ∀ ε, E.Correct ε → 1 / 2 ≤ ε := by
  have secure (S : ℕ) : QuantumSecure E S 0 := by simpa only [QuantumSecure, Encryption.view, same] using QIndist.refl _
  refine ⟨secure, fun B pos ⟨D, size, wins⟩ => ?_, fun ε correct => ?_⟩
  · exact (wins.trans (secure B D size)).not_gt (by positivity)
  · have either (k : PK × SK) : 1 ≤ E.error k 0 + E.error k 1 := by
      rw [Encryption.error, Encryption.error, same]
      exact (Law.pr_true _).ge.trans (Law.pr_le_add _ fun c _ => not_and_or.1 fun h => by simpa using h.1.symm.trans h.2)
    have := Law.const_le_ex E.gen either
    rw [Law.ex_add] at this
    linarith [correct 0, correct 1]

/-- Security against quantum circuits includes security against classical ones, so our conclusions imply the library's. -/
theorem PostQuantumEncryptionExists.encryptionExists (h : PostQuantumEncryptionExists Polynomially) :
    EncryptionExists Polynomially := by
  obtain ⟨p, s, t, E, efficient, good⟩ := h
  refine ⟨p, s, t, E, efficient, fun c => ?_⟩
  filter_upwards [good (c + 1), eventually_ge_atTop 11] with n ⟨correct, secure⟩ large
  have pos : 0 < n ^ c := Nat.pow_pos (by omega)
  have room : n ^ c * 11 ≤ n ^ (c + 1) := Nat.mul_le_mul_left _ large
  have inverse : (1 / (n ^ (c + 1) : ℕ) : ℝ) ≤ 1 / (n ^ c : ℕ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 (by omega))
  refine ⟨fun β => (correct β).trans inverse, fun β β' D size => ?_⟩
  have gap : |(((E n).view fun _ => 0).pr fun x => D x = 1) - ((E n).view fun _ => 1).pr fun x => D x = 1| ≤ _ :=
    (secure _ ((size.hasQCirc enoughGates).mono (by rw [len_F2]; omega))).trans inverse
  have bit : ∀ β : F2, β = 0 ∨ β = 1 := by decide
  obtain rfl | rfl := bit β <;> obtain rfl | rfl := bit β'
  exacts [by simp, gap, (abs_sub_comm _ _).trans_le gap, by simp]

theorem PostQuantumEncryptionExists.polynomially (h : PostQuantumEncryptionExists (AtSize (2 ^ ·))) :
    PostQuantumEncryptionExists Polynomially := by
  obtain ⟨p, s, t, E, efficient, good⟩ := h
  refine ⟨p, s, t, E, efficient, fun c => ?_⟩
  filter_upwards [good, eventually_ge_atTop 1, (by growth : ∀ᶠ n : ℕ in atTop, n ^ c ≤ 2 ^ n)]
    with n ⟨correct, secure⟩ pos le
  have inverse : (1 / (2 ^ n : ℕ) : ℝ) ≤ 1 / (n ^ c : ℕ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.pow_pos pos)) (Nat.cast_le.2 le)
  exact ⟨fun β => (correct β).trans inverse, fun D size => (secure D (size.mono le)).trans inverse⟩

/-! ## The scheme -/

/-- The scheme is a rounding of itself, so Theorem 4.2 covers it. -/
theorem scheme_is_a_rounding (P : Parameters) : P.IsRounding P.scheme :=
  ⟨.of_eq rfl (by positivity), fun _ _ => .of_eq rfl (by positivity), fun _ _ _ => rfl⟩

/-- The conditions of Theorem 4.2 on the parameters and on `B` can be met. -/
theorem range_is_not_empty : ∃ (P : Parameters) (B : ℕ), max P.R (P.m ^ P.k) ≤ B ∧ (B : ℝ) ≤ 2 ^ (P.m / 100 : ℝ) := by
  obtain ⟨P, -, choice⟩ := parameters_for_part_a le_rfl
  obtain ⟨ℓ, ⟨length, fits⟩, large⟩ := (choice.and (eventually_ge_atTop 100)).exists
  exact ⟨P ℓ, 2 ^ ℓ, fits,
    (Parameters.InRange.of_two_pow fits (by rw [length, one_mul, sq]; exact Nat.mul_le_mul_right ℓ large)).le_rpow⟩

end NumberPartitioning
