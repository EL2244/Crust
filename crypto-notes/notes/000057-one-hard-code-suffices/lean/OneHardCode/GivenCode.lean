import OneHardCode.Definitions
import OneHardCode.Objects.Code
import OneHardCode.Rules.Circuits
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.FixedWeight
import Shared.LinearAlgebra.GrowthTactic

/-!
# From the hypotheses to the code family

Each hypothesis implies the next: errors that are hard to find in a random code, a very hard code, a code with a sampler, and the
code family of the proof. For `k` bits of security, the family takes a good length `N` at which `c Nᵃ` is about `6k`. It deletes rows
and adds zero columns to reach powers of two.
-/

namespace OneHardCode
open Complexity Cryptography Matrix Filter

variable {a c c' : ℝ} {c₀ N : ℕ}

/-- A random code whose errors are exponentially hard to find is a very hard code, by the reduction from search to decision. -/
theorem veryHardCode_of_random (a0 : 0 < a) (a1 : a < 1) (c0 : 0 < c)
    (h : ∀ᶠ N : ℕ in atTop, WithBitsOfSecurity (c * (N : ℝ) ^ a) (RandomCodeIsHard N (N / 2) ⌈(N : ℝ) ^ a⌉₊)) :
    VeryHardCodeExists a := by
  obtain ⟨d, d0, quarter, less⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 4 ∧ d ≤ c / 46 :=
    ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  have large : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ d * N ≤ (N / 2 : ℕ) ∧ ⌈(N : ℝ) ^ a⌉₊ ≤ N ∧ ⌈(N : ℝ) ^ a⌉₊ ≤ 2 * (N : ℝ) ^ a ∧
    N ≤ (2 : ℝ) ^ (d * (N : ℝ) ^ a) := by growth
  refine ⟨d, 2, d0, ?_⟩
  filter_upwards [h, large] with N hard ⟨two, rows, fits, weight, short⟩
  have up := Nat.le_ceil ((2 : ℝ) ^ (d * (N : ℝ) ^ a))
  have long : N ≤ ⌈(2 : ℝ) ^ (d * (N : ℝ) ^ a)⌉₊ := Nat.cast_le.1 (short.trans up)
  -- The reduction takes the 23rd root of the hardness.
  have loss : (⌈(2 : ℝ) ^ (d * (N : ℝ) ^ a)⌉₊ : ℝ) ^ 23 ≤ 2 ^ (c * (N : ℝ) ^ a) := by
    have ceil_le_sq {x : ℝ} (big : 2 ≤ x) : ⌈x⌉₊ ≤ x ^ 2 := by
      linarith [Nat.ceil_lt_add_one (two_pos.le.trans big), mul_le_mul_of_nonneg_left big (two_pos.le.trans big)]
    refine (pow_le_pow_left₀ (by positivity) (ceil_le_sq (le_trans (by exact_mod_cast two) short)) 23).trans ?_
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    have := mul_le_mul_of_nonneg_right less (by positivity : 0 ≤ (N : ℝ) ^ a)
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  refine ⟨N / 2, unif _, fixedWeight N ⌈(N : ℝ) ^ a⌉₊, rows, fun e he => (mem_support_fixedWeight fits).1 he ▸ weight, ?_⟩
  rw [WithBitsOfSecurity, Real.rpow_neg two_pos.le, ← one_div] at hard ⊢
  rw [unif_prod_unif]
  exact Indist.mono (syndrome_pseudorandom_of_search (Unpredictable.mono hard (Nat.le_floor (by exact_mod_cast loss))
    (one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le (by positivity) up) _) loss)) (by omega) (by omega) long)
    (Nat.floor_le_ceil _) (one_div_le_one_div_of_le (by positivity) up)

/-- The first bits of a pseudorandom string are pseudorandom, given a part of the public information. -/
theorem indist_fewer_rows {Ω P P' : Type} [Bits P] [Bits P'] {R r S : ℕ} {ε : ℝ} {μ : Law Ω} {ν : Law P} {σ : Ω → P}
    {y : Ω → Str R} (h : μ.map (fun ω => (σ ω, y ω)) ≈[S, ε] ν.prod (unif _)) (le : r ≤ R) {part : P → P'} (free : IsProj part) :
    μ.map (fun ω => (part (σ ω), fun i : Fin r => y ω (i.castLE le))) ≈[S, ε] (ν.map part).prod (unif _) := by
  have cut : IsProj fun x : P × Str R => (part x.1, fun i : Fin r => x.2 (i.castLE le)) := by fun_prop
  rw [← law_onto (f := fun (y : Str R) (i : Fin r) => y (i.castLE le))
    fun y => ⟨fun i => if h : i.1 < r then y ⟨i, h⟩ else 0, by simp⟩]
  exact h.map_proj cut

/-- Independent errors are a special case: the public string is the matrix, and the sampler outputs its coins. -/
theorem VeryHardCodeOfLength.sampled (h : VeryHardCodeOfLength a c c' N) (large : c ≤ N) : SampledCodeOfLength a c c' 3 N := by
  obtain ⟨R, code, errors, rows, sparse, hard⟩ := h
  obtain ⟨r, enough, le, few⟩ : ∃ r : ℕ, c * N ≤ r ∧ r ≤ R ∧ r ≤ N * N :=
    ⟨_, Nat.le_ceil _, Nat.ceil_le.2 rows, Nat.ceil_le.2 (by push_cast; gcongr)⟩
  let write (H : Mat R N) (x : Fin (r * N)) : F2 := H ((finProdFinEquiv.symm x).1.castLE le) (finProdFinEquiv.symm x).2
  let read (σ : Str (r * N)) : Mat r N := .of fun i j => σ (finProdFinEquiv (i, j))
  have same (H : Mat R N) (e : Str N) : read (write H) *ᵥ e = fun i => (H *ᵥ e) (i.castLE le) := by
    simp only [read, write, Equiv.symm_apply_apply]
    rfl
  have writes : IsProj write := fun ⟨_, u⟩ => .inl ⟨⟨_, _, u⟩, rfl⟩
  have reads : IsProj read := fun ⟨_, _, u⟩ => .inl ⟨⟨_, u⟩, rfl⟩
  refine ⟨r * N, N, r, code.map write, errors, read, fun x => x.2, (Nat.mul_le_mul_right N few).trans_eq (by ring), reads.hasCirc,
    IsProj.id.snd.hasCirc, enough, fun x hx => sparse _ (Law.mem_support_prod.1 hx).2, ?_⟩
  have fewer := indist_fewer_rows (μ := code.prod errors) (σ := Prod.fst) (y := fun x => x.1 *ᵥ x.2) hard le writes
  simp only [← same] at fewer
  exact fewer

/-- A code with `6k` bits of security against ordinary circuits has `k` bits in the sense of the proof. The number `L` bounds its
dimensions. -/
theorem SampledCodeOfLength.hardCode {r w k L : ℕ} (h : SampledCodeOfLength a c c' c₀ N) (rows : r ≤ c * N)
    (weight : c' * (N : ℝ) ^ a ≤ w) (secure : 6 * k ≤ c * (N : ℝ) ^ a) (pos : 0 < k) (long : N < L) (tall : r < L)
    (small : 24 * (L ^ (c₀ + 3)) ^ 2 ≤ 2 ^ k) : HardCode N r w (1 / 2 ^ k) := by
  obtain ⟨p, q, R, string, coins, H, e, short, matrix, sampler, more, sparse, hard⟩ := h
  have le : r ≤ R := Nat.cast_le.1 (rows.trans more)
  have circuits : N ^ c₀ ≤ L ^ (c₀ + 3) := (Nat.pow_le_pow_left long.le _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have product : N * r * N < L ^ (c₀ + 3) := (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' long tall) long).trans_le
    (le_of_eq_of_le (by ring) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 3 c₀)))
  have rows_le : r ≤ L ^ (c₀ + 3) := tall.le.trans (Nat.le_self_pow (by omega) L)
  generalize L ^ (c₀ + 3) = m at small circuits product rows_le
  have two {i j : ℕ} (le : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos le
  have bits : ((2 ^ (6 * k) : ℕ) : ℝ) ≤ 2 ^ (c * (N : ℝ) ^ a) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact secure)
  -- Keep `r` rows, and count only AND gates.
  have one : Pseudorandom (1 / (2 ^ (2 * k) : ℕ)) (string.prod coins) (fun x => x.1)
      fun x => codeword (fun j (i : Fin r) => H x.1 (i.castLE le) j) (e (x.1, x.2)) := by
    refine (Near.of_indist (M := 2 ^ (2 * k)) (indist_fewer_rows hard le IsProj.id) (Nat.two_pow_pos _)
      (le_trans ?size (Nat.le_floor bits)) ?advantage).congr ?real (by reorder)
    case size =>
      have input : p + r ≤ 2 ^ (2 * k) := by linarith [Nat.le_self_pow two_ne_zero m, two (show k ≤ 2 * k by omega), m.zero_le]
      simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
      calc _ ≤ 2 * 2 ^ (2 * k) * (2 ^ (2 * k) + 2 ^ (2 * k)) := by gcongr
        _ = 2 ^ (4 * k + 2) := by ring
        _ ≤ _ := two (by omega)
    case advantage =>
      rw [Real.rpow_neg two_pos.le, one_div]
      exact inv_anti₀ (by positivity) ((Nat.cast_le.2 (two (by omega))).trans bits)
    case real =>
      reorder using exact Prod.ext rfl (funext fun i => by simp [codeword_def, Finset.sum_apply, mulVec, dotProduct, mul_comm])
  refine HardCode.mono (.of_sampler (G := fun σ j (i : Fin r) => H σ (i.castLE le) j) (e := fun σ c => e (σ, c)) one
    (fun x hx => Nat.cast_le.1 ((sparse x hx).trans weight))
    (((Ands.of_hasCirc matrix).post fun (H : Mat R N) j (i : Fin r) => H (i.castLE le) j).mono circuits)
    (fun c => ((Ands.of_hasCirc sampler).pre fun σ : Str p => (σ, c)).mono circuits) product) ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, two_mul, pow_add]
  exact_mod_cast Nat.mul_le_mul_right _ small

/-- If the good lengths have bounded ratios, then one of them lies just above `D kᵇ`. -/
theorem exists_length_near {good : ℕ → Prop} {B : ℕ} (h : ∀ᶠ N in atTop, ∃ N', N ≤ N' ∧ N' ≤ B * N ∧ good N') {b D : ℝ}
    (b1 : 1 < b) (D0 : 0 < D) : ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ N, good N ∧ D * (k : ℝ) ^ b ≤ N ∧ N ≤ E * (k : ℝ) ^ b := by
  have top : Tendsto (fun k : ℕ => ⌈D * (k : ℝ) ^ b⌉₊) atTop atTop := by growth
  have large : ∀ᶠ k : ℕ in atTop, 1 ≤ D * (k : ℝ) ^ b := by growth
  refine ⟨2 * (B + 1) * D, by positivity, ?_⟩
  filter_upwards [top.eventually h, large] with k ⟨N, long, short, good⟩ one
  refine ⟨N, good, Nat.ceil_le.1 long, ?_⟩
  calc (N : ℝ) ≤ (B + 1) * ⌈D * (k : ℝ) ^ b⌉₊ := by exact_mod_cast short.trans (Nat.mul_le_mul_right _ B.le_succ)
    _ ≤ (B + 1) * (2 * (D * (k : ℝ) ^ b)) := by gcongr; linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
    _ = _ := by ring

/-- At such a length, the largest power of two below `cN` is a number of checks that the family allows. -/
theorem exists_checks {b D E : ℝ} {C : ℕ} (c0 : 0 < c) (b1 : 1 < b) (D0 : 0 < D) (E0 : 0 < E) (higher : 2 ≤ (b - 1) * C)
    (lower : b + 1 ≤ C) (ratio : 2 ≤ c * 2 ^ C) : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, D * (k : ℝ) ^ b ≤ N → N ≤ E * (k : ℝ) ^ b →
      ∃ B, k ^ (C + 1) ≤ (2 ^ B) ^ C ∧ 2 ^ B ≤ k ^ C ∧ (2 ^ B : ℕ) ≤ c * N ∧ N ≤ 2 ^ (B + C) := by
  have large : ∀ᶠ k : ℕ in atTop,
    0 < k ∧ 2 * (k : ℝ) ^ ((b + 1) / 2) ≤ c * (D * (k : ℝ) ^ b) ∧ c * (E * (k : ℝ) ^ b) ≤ (k : ℝ) ^ C := by growth
  filter_upwards [large] with k ⟨pos, many, few⟩ N long short
  have k1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 pos
  replace many := many.trans (mul_le_mul_of_nonneg_left long c0.le)
  obtain ⟨B, below, above⟩ := exists_nat_pow_near (x := c * N) (y := 2)
    (by linarith [Real.one_le_rpow k1 (by linarith : 0 ≤ (b + 1) / 2)]) one_lt_two
  rw [pow_succ] at above
  replace few := below.trans ((mul_le_mul_of_nonneg_left short c0.le).trans few)
  refine ⟨B, (Nat.cast_le (α := ℝ)).1 ?_, by exact_mod_cast few, by exact_mod_cast below, (Nat.cast_le (α := ℝ)).1 ?_⟩ <;> push_cast
  · refine le_trans ?_ (pow_le_pow_left₀ (a := (k : ℝ) ^ ((b + 1) / 2)) (by positivity) (by linarith) C)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul k.cast_nonneg]
    exact Real.rpow_le_rpow_of_exponent_le k1 (by push_cast; linarith)
  · refine le_of_mul_le_mul_left ?_ c0
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left ratio (by positivity : (0 : ℝ) ≤ 2 ^ B)]

/-- **The hypothesis of Theorem 7.3 gives the code family,** even if it holds only at lengths of bounded ratio (Lemma 19.1). -/
theorem codeFamily_of_lengths {B : ℕ} (a0 : 0 < a) (a1 : a < 1) (c0 : 0 < c)
    (h : ∀ᶠ N in atTop, ∃ N', N ≤ N' ∧ N' ≤ B * N ∧ SampledCodeOfLength a c c' c₀ N') : ∃ C, CodeFamily C := by
  obtain ⟨b, b1, inverse⟩ : ∃ b : ℝ, 1 < b ∧ b * a = 1 := ⟨a⁻¹, (one_lt_inv₀ a0).2 a1, inv_mul_cancel₀ a0.ne'⟩
  obtain ⟨D, D0, hD⟩ : ∃ D : ℝ, 0 < D ∧ c * D ^ a = 6 :=
    ⟨(6 / c) ^ b, by positivity, by rw [← Real.rpow_mul (by positivity), inverse, Real.rpow_one]; field_simp⟩
  obtain ⟨E, E0, lengths⟩ := exists_length_near h b1 D0
  have gap : 0 < b - 1 := by linarith
  obtain ⟨C, higher, lower, ratio, weight⟩ :=
    (show ∀ᶠ C : ℕ in atTop, 2 ≤ (b - 1) * C ∧ b + 1 ≤ C ∧ 2 ≤ c * 2 ^ C ∧ (|c'| + 1) * E ^ a ≤ C by growth).exists
  have polynomial (j : ℕ) : ∀ᶠ k : ℕ in atTop, 24 * k ^ j ≤ 2 ^ k := by growth
  refine ⟨C, ?_⟩
  filter_upwards [lengths, exists_checks c0 b1 D0 E0 higher lower ratio, polynomial ((C + 1) * (c₀ + 3) * 2),
    eventually_gt_atTop (2 ^ C)] with k ⟨N, hard, long, short⟩ checks small large
  obtain ⟨B, many, few, rows, length⟩ := checks N long short
  have pos : 0 < k := C.two_pow_pos.trans large
  have below : 2 ^ (B + C) < k ^ (C + 1) := by
    rw [pow_add, pow_succ]
    exact Nat.mul_lt_mul_of_le_of_lt few large (Nat.pow_pos pos)
  have root {x : ℝ} (h : 0 < x) : (x * (k : ℝ) ^ b) ^ a = x ^ a * k := by
    rw [Real.mul_rpow h.le (by positivity), ← Real.rpow_mul k.cast_nonneg, inverse, Real.rpow_one]
  have errors : c' * (N : ℝ) ^ a ≤ (C * k : ℕ) := calc
    _ ≤ (|c'| + 1) * (E * (k : ℝ) ^ b) ^ a := by gcongr; linarith [le_abs_self c']
    _ ≤ _ := by rw [root E0, ← mul_assoc, Nat.cast_mul]; gcongr
  have secure : 6 * k ≤ c * (N : ℝ) ^ a := calc
    _ = c * (D * (k : ℝ) ^ b) ^ a := by rw [root D0, ← mul_assoc, hD]
    _ ≤ _ := by gcongr
  exact ⟨B, many, few, HardCode.longer (hard.hardCode rows errors secure pos (length.trans_lt below)
    ((Nat.pow_le_pow_right two_pos (B.le_add_right C)).trans_lt below) (by rwa [← pow_mul, ← pow_mul, ← mul_assoc])) length⟩

end OneHardCode
