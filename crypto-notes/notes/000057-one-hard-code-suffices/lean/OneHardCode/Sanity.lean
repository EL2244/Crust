import OneHardCode.Definitions
import OneHardCode.GivenCode
import Shared.Cryptography.Indist
import Shared.Algebra.Codes.Random
import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.Noise.Sanity
import Shared.Probability.Entropy.Binary
import Shared.Probability.RandomLinear
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Concentration.HammingBall
import Shared.LinearAlgebra.GrowthTactic

/-!
# The definitions mean what their names say

The hypotheses of Theorems 1.1 and 7.3 can be met when `a = 1`. For `a < 1` no hypothesis and neither part of the conclusion holds
for lack of information: in each case a large enough circuit succeeds. Gaussian elimination and Prange's algorithm are small circuits.
They bound the hardness that can be assumed, and they refute the conclusion for `log n` errors and for the noise rate `1 / k`. The
usual conjecture about random codes implies the hypothesis of Theorem 1.2 here, and that of Theorem 1.1 in `GivenCode`.
-/

namespace OneHardCode
open Complexity Cryptography Matrix Filter

/-! ## The given code -/

private theorem veryHardCode_one (N : ℕ) : VeryHardCodeOfLength 1 1 1 N :=
  ⟨N, .pure 1, unif _, by simp, fun e _ => by simpa using hammingNorm_le_card_fintype (x := e),
    (Close.of_eq (by simp [syndromes, Law.prod]) (by positivity)).indist⟩

/-- With linearly many errors a syndrome can be truly uniform. This is why the theorems ask for `a < 1`. -/
theorem veryHardCodeExists_one : VeryHardCodeExists 1 := ⟨1, 1, one_pos, .of_forall veryHardCode_one⟩

/-- Rows can be deleted without a gate. So `VeryHardCodeExists` is the printed hypothesis, with exactly `⌈cN⌉` rows and `c' > 0`, also
where it is the conclusion of Theorem 1.2. -/
theorem veryHardCodeExists_iff {a : ℝ} : VeryHardCodeExists a ↔ ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ᶠ N : ℕ in atTop,
    ∃ (code : Law (Mat ⌈c * N⌉₊ N)) (errors : Law (Str N)), (∀ e ∈ errors.support, (hammingNorm e : ℝ) ≤ c' * (N : ℝ) ^ a) ∧
      WithBitsOfSecurity (c * (N : ℝ) ^ a) fun S ε => syndromes code errors ≈[S, ε] code.prod (unif _) := by
  refine ⟨fun ⟨c, c', c0, h⟩ => ⟨c, max c' 1, c0, by positivity, h.mono fun N ⟨R, code, errors, rows, sparse, hard⟩ => ?_⟩,
    fun ⟨c, c', c0, _, h⟩ => ⟨c, c', c0, h.mono fun N ⟨code, errors, h⟩ => ⟨_, code, errors, Nat.le_ceil _, h⟩⟩⟩
  have le : ⌈c * N⌉₊ ≤ R := Nat.ceil_le.2 rows
  have free : IsProj fun H : Mat R N => H.submatrix (Fin.castLE le) id := IsProj.id.submatrix _ _
  exact ⟨code.map _, errors, fun e he => (sparse e he).trans (by gcongr; exact le_max_left _ _),
    indist_fewer_rows (μ := code.prod errors) (σ := Prod.fst) (y := fun x => x.1 *ᵥ x.2) hard le free⟩

/-- Without errors the syndrome is zero, and one of its bits gives it away. -/
theorem no_hard_code_without_errors {a c : ℝ} (a0 : 0 < a) (c0 : 0 < c) : ∀ᶠ N : ℕ in atTop, ¬VeryHardCodeOfLength a c 0 N := by
  have large : ∀ᶠ N : ℕ in atTop, 0 < c * N ∧ (2 : ℝ) ^ (-(c * (N : ℝ) ^ a)) < 1 / 2 := by growth
  refine large.mono fun N ⟨pos, small⟩ ⟨r, code, errors, rows, sparse, hard⟩ => ?_
  let i : Fin r := ⟨0, Nat.cast_pos.1 (pos.trans_le rows)⟩
  have test := hard (fun x : Mat r N × Str r => x.2 i) (IsProj.hasCirc (by fun_prop))
  have real : ((syndromes code errors).pr fun x => x.2 i = 1) = 0 := by
    refine Law.pr_eq_zero_iff.2 fun x hx => ?_
    simp only [syndromes, Law.mem_support_bind, Law.mem_support_map] at hx
    obtain ⟨H, -, e, he, rfl⟩ := hx
    obtain rfl : e = 0 := by simpa using sparse e he
    simp
  have ideal : ((code.prod (unif (Str r))).pr fun x => x.2 i = 1) = 1 / 2 := by
    have bit := law_onto (f := fun y : Str r => y i) fun b => ⟨fun _ => b, rfl⟩
    simp [Law.pr_prod, pr_eq_of_unif bit 1]
  rw [real, ideal, zero_sub, abs_neg, abs_of_pos one_half_pos] at test
  exact small.not_ge test

/-- A union bound over the vectors of weight at most `w`. -/
private theorem pr_exists_light {Ω : Type} (μ : Law Ω) {n w r : ℕ} {E : Str n → Ω → Prop} (rare : ∀ e, μ.pr (E e) ≤ 1 / 2 ^ r)
    (room : (Nat.log 2 n + 1) * w + 1 ≤ r) : (μ.pr fun ω => ∃ e, hammingNorm e ≤ w ∧ E e ω) ≤ 1 / 2 := by
  refine le_trans
    (μ.pr_mono fun ω ⟨e, light, h⟩ => (exists_positions light).imp fun σ same => by rwa [← same, codeword_def, ← pi_eq_sum_univ'])
    ((μ.pr_exists_le_card_mul_const fun σ : Fin w → Option (Fin n) => rare (∑ i, (σ i).elim 0 (Pi.single · 1))).trans ?_)
  have := (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n) w).trans (pow_mul _ _ _).ge
  rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    Fintype.card_fin]
  exact_mod_cast (Nat.mul_le_mul_right 2 this).trans (Nat.pow_le_pow_right two_pos room)

/-- Large circuits recognize the syndromes of every code that the hypothesis allows. -/
theorem syndromes_are_recognizable {a c c' : ℝ} (a0 : 0 < a) (a1 : a < 1) (c0 : 0 < c) (c1 : 0 < c') :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (code : Law (Mat r N)) (errors : Law (Str N)), c * N ≤ r →
      (∀ e ∈ errors.support, (hammingNorm e : ℝ) ≤ c' * (N : ℝ) ^ a) →
      ∃ S, ¬syndromes code errors ≈[S, 1 / 4] code.prod (unif _) := by
  classical
  have room : ∀ᶠ N : ℕ in atTop, (Nat.log 2 N + 1) * ⌊c' * (N : ℝ) ^ a⌋₊ + 1 ≤ ⌊c * N⌋₊ := by growth
  refine room.mono fun N room r code errors rows sparse => ⟨_, fun h => absurd (h _ (HasCirc.table
    fun x : Mat r N × Str r => if ∃ e, hammingNorm e ≤ ⌊c' * (N : ℝ) ^ a⌋₊ ∧ x.2 = x.1 *ᵥ e then 1 else 0)) ?_⟩
  have real : ((syndromes code errors).pr fun x => ∃ e, hammingNorm e ≤ ⌊c' * (N : ℝ) ^ a⌋₊ ∧ x.2 = x.1 *ᵥ e) = 1 := by
    refine (syndromes code errors).pr_eq_one_iff.2 fun x hx => ?_
    simp only [syndromes, Law.mem_support_bind, Law.mem_support_map] at hx
    obtain ⟨H, -, e, he, rfl⟩ := hx
    exact ⟨e, Nat.le_floor (sparse e he), rfl⟩
  have ideal := pr_exists_light (code.prod (unif (Str r))) (E := fun e x => x.2 = x.1 *ᵥ e)
    (fun e => code.ex_le_const fun H => (pr_unif_eq (H *ᵥ e)).trans_le (by simp)) (room.trans (Nat.floor_le_of_le rows))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, real, abs_le]
  exact fun h => by linarith [h.2]

/-- Prange's guess. Cut the columns into `M` intervals of length `ℓ`, and guess the intervals that contain errors. -/
private theorem prange_guess {N w ℓ M : ℕ} {errors : Law (Str N)} (sparse : ∀ e ∈ errors.support, hammingNorm e ≤ w)
    (cover : N ≤ M * ℓ) : ∃ T : Finset (Fin N), Fintype.card T ≤ w * ℓ ∧ 1 / 2 ^ M ≤ errors.pr fun e => ∀ j ∉ T, e j = 0 := by
  classical
  let place (j : Fin N) : Fin M × Fin ℓ := finProdFinEquiv.symm (j.castLE cover)
  let hit (e : Str N) : Finset (Fin M) := (Finset.univ.filter (e · ≠ 0)).image fun j => (place j).1
  obtain ⟨A, -, likely⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun _ => (1 / 2 ^ M : ℝ))
    (g := fun A => (errors.map hit).pr (· = A)) (by rw [Law.sum_pr]; simp)
  obtain ⟨e₀, he₀, rfl⟩ := Law.pr_pos_iff.1 (lt_of_lt_of_le (by positivity) (likely.trans_eq (Law.pr_map ..)))
  let T := Finset.univ.filter fun j => (place j).1 ∈ hit e₀
  have mem (j : Fin N) : j ∈ T ↔ (place j).1 ∈ hit e₀ := by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨T, ?_, likely.trans (errors.pr_mono fun e (same : hit e = hit e₀) j outside => not_not.1 fun ne => outside ?_)⟩
  · exact (Fintype.card_le_of_injective (fun j : T => ((⟨_, (mem j).1 j.2⟩ : hit e₀), (place j).2))
      fun i j h => Subtype.ext (Fin.castLE_injective cover (finProdFinEquiv.symm.injective
        (Prod.ext (congrArg (·.1.1) h) (congrArg (·.2) h))))).trans
      (by simpa using Nat.mul_le_mul_right ℓ (Finset.card_image_le.trans (sparse e₀ he₀)))
  · exact (mem j).2 (same ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, ne⟩))

/-- After a right guess, only the columns in `T` contribute to the syndrome. -/
private theorem mulVec_of_guess {r N : ℕ} {T : Finset (Fin N)} (H : Mat r N) {e : Str N} (right : ∀ j ∉ T, e j = 0) :
    H *ᵥ e = H.submatrix id (Subtype.val : T → Fin N) *ᵥ fun j => e j := funext fun i => by
  show ∑ j, H i j * e j = ∑ j : T, H i j * e j
  rw [Finset.sum_coe_sort T fun j => H i j * e j]
  exact (Finset.sum_subset T.subset_univ fun j _ outside => by simp [right j outside]).symm

section
variable {X κ : Type} [Bits X] [Fintype κ] [DecidableEq κ] {r N : ℕ} {A : X → Matrix (Fin r) κ F2} {y : X → Str r}

/-- Gaussian elimination, applied to a matrix and a string that are parts of the input. -/
private theorem hasCirc_solve (matrix : IsProj A) (string : IsProj y) (rows : r ≤ N) (columns : Fintype.card κ ≤ N) :
    HasCirc (fun x => Noise.generalizedInverse (A x) *ᵥ y x) (21 * N ^ 5 + 2 * N ^ 2) :=
  (ringCirc_F2.mulVec ((Noise.hasCirc_generalizedInverse (n := N) ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) .id .id) (by simpa)
    columns).comp_proj matrix) (string.hasCirc (s := 0))).mono (by
      simp only [Fintype.card_fin]
      nlinarith [Nat.mul_le_mul rows columns])

/-- The test whether the string lies in the span of the columns. -/
private theorem hasCirc_inSpan (matrix : IsProj A) (string : IsProj y) (rows : r ≤ N) (columns : Fintype.card κ ≤ N) :
    HasCirc (fun x => if A x *ᵥ Noise.generalizedInverse (A x) *ᵥ y x = y x then (1 : F2) else 0) (21 * N ^ 5 + 6 * N ^ 2) :=
  ((ringCirc_F2.mulVec (matrix.hasCirc (s := 0)) (hasCirc_solve matrix string rows columns)).eqTest
    (string.hasCirc (s := 0))).mono (by
      simp only [len_fun, len_F2, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul rows columns, Nat.le_self_pow two_ne_zero N])

/-- A uniform string rarely passes the test. -/
private theorem pr_inSpan {t : ℕ} (B : Matrix (Fin r) κ F2) (room : Fintype.card κ + t ≤ r) :
    ((unif (Str r)).pr fun s => B *ᵥ Noise.generalizedInverse B *ᵥ s = s) ≤ 1 / 2 ^ t := by
  refine ((unif _).pr_mono fun s h => ⟨_, h.symm⟩).trans
    (((unif (Str r)).pr_exists_le_card_mul_const fun z : κ → F2 => (pr_unif_eq (B *ᵥ z)).le).trans ?_)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two room

end

/-- Prange's test: does the string lie in the span of the guessed columns? -/
private theorem prange_test {r N w ℓ M t : ℕ} {code : Law (Mat r N)} {errors : Law (Str N)} {ε : ℝ}
    (hard : syndromes code errors ≈[21 * N ^ 5 + 6 * N ^ 2, ε] code.prod (unif _)) (rows : r ≤ N)
    (sparse : ∀ e ∈ errors.support, hammingNorm e ≤ w) (cover : N ≤ M * ℓ) (room : w * ℓ + t ≤ r) : 1 / 2 ^ M - 1 / 2 ^ t ≤ ε := by
  obtain ⟨T, few, likely⟩ := prange_guess sparse cover
  let cut (H : Mat r N) : Matrix (Fin r) T F2 := H.submatrix id Subtype.val
  have test := hard _ (hasCirc_inSpan (A := fun x : Mat r N × Str r => cut x.1) (IsProj.id.fst.submatrix _ _) IsProj.id.snd rows
    (by omega))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at test
  have real : 1 / 2 ^ M ≤ (syndromes code errors).pr fun x => cut x.1 *ᵥ Noise.generalizedInverse (cut x.1) *ᵥ x.2 = x.2 := by
    refine code.const_le_ex fun H => likely.trans (errors.pr_mono fun e right => ?_)
    show cut H *ᵥ Noise.generalizedInverse (cut H) *ᵥ H *ᵥ e = H *ᵥ e
    rw [mulVec_of_guess H right, mulVec_mulVec, mulVec_mulVec, Noise.mul_generalizedInverse_mul]
  have ideal : ((code.prod (unif (Str r))).pr fun x => cut x.1 *ᵥ Noise.generalizedInverse (cut x.1) *ᵥ x.2 = x.2) ≤ 1 / 2 ^ t :=
    code.ex_le_const fun H => pr_inSpan (cut H) (by omega)
  linarith [(abs_le.1 test).2]

/-- No code with linearly many rows and `O(Nᵃ)` errors has more than `O(Nᵃ)` bits of security. So the hypothesis of Theorem 1.1 asks
for the greatest possible hardness, up to the constant in the exponent. -/
theorem prange_limits_the_hardness {a c c' : ℝ} (a0 : 0 < a) (a1 : a < 1) (c0 : 0 < c) (c1 : 0 < c') :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (code : Law (Mat r N)) (errors : Law (Str N)), c * N ≤ r →
      (∀ e ∈ errors.support, (hammingNorm e : ℝ) ≤ c' * (N : ℝ) ^ a) →
      ¬WithBitsOfSecurity (K * (N : ℝ) ^ a) fun S ε => syndromes code errors ≈[S, ε] code.prod (unif _) := by
  obtain ⟨d, d0, less, half⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ c ∧ d ≤ 1 / 2 := ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ℓ, ℓ0, fits⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ c' * ℓ < d := ⟨d / (2 * c'), by positivity, by field_simp; linarith⟩
  obtain ⟨M, M0, covers⟩ : ∃ M : ℝ, 0 < M ∧ 1 < M * ℓ := ⟨2 / ℓ, by positivity, by field_simp; linarith⟩
  have large : ∀ᶠ N : ℕ in atTop, ⌊d * N⌋₊ ≤ N ∧ N ≤ ⌈M * (N : ℝ) ^ a⌉₊ * ⌈ℓ * (N : ℝ) ^ (1 - a)⌉₊ ∧
    ⌊c' * (N : ℝ) ^ a⌋₊ * ⌈ℓ * (N : ℝ) ^ (1 - a)⌉₊ + (⌈M * (N : ℝ) ^ a⌉₊ + 1) ≤ ⌊d * N⌋₊ ∧
    21 * N ^ 5 + 6 * N ^ 2 ≤ ⌊(2 : ℝ) ^ ((M + 1) * (N : ℝ) ^ a)⌋₊ ∧
    (2 : ℝ) ^ (-((M + 1) * (N : ℝ) ^ a)) < 1 / 2 ^ (⌈M * (N : ℝ) ^ a⌉₊ + 1) := by growth
  refine ⟨M + 1, large.mono fun N ⟨rows, cover, room, size, small⟩ r code errors many sparse hard => small.not_ge ?_⟩
  have le : ⌊d * N⌋₊ ≤ r := Nat.floor_le_of_le (le_trans (by gcongr) many)
  have free : IsProj fun H : Mat r N => H.submatrix (Fin.castLE le) id := IsProj.id.submatrix _ _
  refine le_of_eq_of_le (by ring) (prange_test (code := code.map _) (Indist.mono
    (indist_fewer_rows (μ := code.prod errors) (σ := Prod.fst) (y := fun x => x.1 *ᵥ x.2) hard le free) size le_rfl) rows
    (fun e he => Nat.le_floor (sparse e he)) cover room)

/-! ## Errors that are sampled from public information -/

/-- The hypothesis of Theorem 7.3 can be met when `a = 1`. -/
theorem sampledCode_one : ∀ᶠ N : ℕ in atTop, SampledCodeOfLength 1 1 1 3 N :=
  (eventually_ge_atTop 1).mono fun N pos => (veryHardCode_one N).sampled (Nat.one_le_cast.2 pos)

/-- For `a < 1`, large circuits recognize the syndromes from the public string. -/
theorem sampled_syndromes_are_recognizable {a c c' : ℝ} (a0 : 0 < a) (a1 : a < 1) (c0 : 0 < c) (c1 : 0 < c') :
    ∀ᶠ N : ℕ in atTop, ∀ (p q r : ℕ) (string : Law (Str p)) (coins : Law (Str q)) (H : Str p → Mat r N) (e : Str p × Str q → Str N),
      c * N ≤ r → (∀ x ∈ (string.prod coins).support, (hammingNorm (e x) : ℝ) ≤ c' * (N : ℝ) ^ a) →
      ∃ S, ¬(string.prod coins).map (fun x => (x.1, H x.1 *ᵥ e x)) ≈[S, 1 / 4] string.prod (unif _) := by
  classical
  have room : ∀ᶠ N : ℕ in atTop, (Nat.log 2 N + 1) * ⌊c' * (N : ℝ) ^ a⌋₊ + 1 ≤ ⌊c * N⌋₊ := by growth
  refine room.mono fun N room p q r string coins H e rows sparse => ⟨_, fun h => absurd (h _ (HasCirc.table
    fun x : Str p × Str r => if ∃ y, hammingNorm y ≤ ⌊c' * (N : ℝ) ^ a⌋₊ ∧ x.2 = H x.1 *ᵥ y then 1 else 0)) ?_⟩
  have real : (((string.prod coins).map fun x => (x.1, H x.1 *ᵥ e x)).pr
      fun x => ∃ y, hammingNorm y ≤ ⌊c' * (N : ℝ) ^ a⌋₊ ∧ x.2 = H x.1 *ᵥ y) = 1 :=
    (Law.pr_map ..).trans (Law.pr_eq_one_iff.2 fun x hx => ⟨e x, Nat.le_floor (sparse x hx), rfl⟩)
  have ideal := pr_exists_light (string.prod (unif (Str r))) (E := fun y x => x.2 = H x.1 *ᵥ y)
    (fun y => string.ex_le_const fun σ => (pr_unif_eq (H σ *ᵥ y)).trans_le (by simp)) (room.trans (Nat.floor_le_of_le rows))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, real, abs_le]
  exact fun h => by linarith [h.2]

/-! ## The conclusion -/

/-- Exhaustive search for an error of weight at most `w`. -/
private noncomputable def search {r n : ℕ} (w : ℕ) (x : Mat r n × Str r) : Str n :=
  Classical.epsilon fun e => hammingNorm e ≤ w ∧ x.1 *ᵥ e = x.2

private theorem search_spec {r n w : ℕ} (H : Mat r n) {e : Str n} (light : hammingNorm e ≤ w) :
    hammingNorm (search w (H, H *ᵥ e) - e) ≤ w + w ∧ H *ᵥ (search w (H, H *ᵥ e) - e) = 0 := by
  have found := Classical.epsilon_spec (p := fun x => hammingNorm x ≤ w ∧ H *ᵥ x = H *ᵥ e) ⟨e, light, rfl⟩
  refine ⟨le_trans (Finset.card_le_card fun i => ?_) ((Finset.card_union_le _ _).trans (Nat.add_le_add found.1 light)),
    (mulVec_sub _ _ _).trans (sub_eq_zero.2 found.2)⟩
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun ne => not_and_or.1 fun h => ne (sub_eq_zero.2 (h.1.trans h.2.symm))

/-- Large circuits decode the random codes of the conclusion. -/
theorem random_codes_are_decodable {ρ δ : ℝ} (ρ0 : 0 < ρ) (δ0 : 0 < δ) (δ1 : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ S, ¬RandomCodeIsHard n ⌊ρ * n⌋₊ ⌈(n : ℝ) ^ δ⌉₊ S (1 / 4) := by
  have room : ∀ᶠ n : ℕ in atTop,
    ⌈(n : ℝ) ^ δ⌉₊ ≤ n ∧ (Nat.log 2 n + 1) * (⌈(n : ℝ) ^ δ⌉₊ + ⌈(n : ℝ) ^ δ⌉₊) + 1 ≤ ⌊ρ * n⌋₊ := by growth
  refine room.mono fun n ⟨fits, room⟩ => ⟨_, fun h => absurd (h _ (HasCirc.table (search ⌈(n : ℝ) ^ δ⌉₊))) ?_⟩
  have rare := pr_exists_light (unif (Mat ⌊ρ * n⌋₊ n)) (E := fun z H => z ≠ 0 ∧ H *ᵥ z = 0) (fun z => by
    by_cases zero : z = 0
    · simp [zero]
    · exact (Law.pr_mono _ fun _ => And.right).trans_eq ((pr_eq_of_unif (_root_.law_mulVec zero) 0).trans (by simp))) room
  have fails : ((syndromeDecoding ⌊ρ * n⌋₊ (fixedWeight n ⌈(n : ℝ) ^ δ⌉₊)).pr fun p => ¬search ⌈(n : ℝ) ^ δ⌉₊ p.1 = p.2) ≤ 1 / 2 := by
    refine (Law.pr_prod' (unif (Mat ⌊ρ * n⌋₊ n)) (fixedWeight n ⌈(n : ℝ) ^ δ⌉₊)
      fun p => ¬search ⌈(n : ℝ) ^ δ⌉₊ (p.1, p.1 *ᵥ p.2) = p.2).trans_le
      (Law.ex_le_const_support _ fun e he => le_trans (Law.pr_mono _ fun H wrong => ?_) rare)
    obtain ⟨light, zero⟩ := search_spec H ((mem_support_fixedWeight fits).1 he).le
    exact ⟨_, light, sub_ne_zero.2 wrong, zero⟩
  rw [Law.pr_not] at fails
  exact fun h => by linarith

/-- Prange's decoder: solve for an error in the guessed columns. -/
private theorem prange_decoder {r n w ℓ M : ℕ} {ε : ℝ} (hard : RandomCodeIsHard n r w (21 * n ^ 5 + 2 * n ^ 2) ε) (rows : r ≤ n)
    (fits : w ≤ n) (cover : n ≤ M * ℓ) (room : w * ℓ + 1 ≤ r) : 1 / 2 ^ (M + 1) ≤ ε := by
  obtain ⟨T, few, likely⟩ := prange_guess (fun e he => ((mem_support_fixedWeight fits).1 he).le) cover
  let cut (H : Mat r n) : Matrix (Fin r) T F2 := H.submatrix id Subtype.val
  have wins := hard _ ((IsProj.id.extend (Subtype.val : T → Fin n) (.const 0)).comp_circ
    (hasCirc_solve (A := fun x : Mat r n × Str r => cut x.1) (IsProj.id.fst.submatrix _ _) IsProj.id.snd rows (by omega)))
  have independent : 1 / 2 ≤ (unif (Mat r n)).pr fun H => ∀ s, cut H *ᵥ s = 0 → s = 0 := by
    have rare := Noise.pr_dependent_columns (F := F2) (ι := Fin r) (κ := T)
    have half : (2 : ℝ) ^ Fintype.card T / 2 ^ r ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos, one_mul, ← pow_succ]
      exact pow_le_pow_right₀ one_le_two (by omega)
    simp only [Law.pr_not, Fintype.card_fin, ZMod.card, Nat.cast_ofNat] at rare
    rw [pr_unif_comp (Noise.law_submatrix Function.injective_id Subtype.val_injective) fun B => ∀ s, B *ᵥ s = 0 → s = 0]
    linarith
  refine le_trans (le_of_eq_of_le (by ring) (mul_le_mul independent likely (by positivity) (Law.pr_nonneg _ _)))
    ((Law.pr_prod_and ..).ge.trans (le_trans (Law.pr_mono _ (E' := fun p : Mat r n × Str n =>
      Function.extend Subtype.val (Noise.generalizedInverse (cut p.1) *ᵥ p.1 *ᵥ p.2) 0 = p.2) fun ⟨H, e⟩ ⟨good, right⟩ => ?_) wins))
  show Function.extend Subtype.val (Noise.generalizedInverse (cut H) *ᵥ H *ᵥ e) 0 = e
  rw [mulVec_of_guess H right, Noise.generalizedInverse_mulVec good]
  refine funext fun j => ?_
  by_cases inside : j ∈ T
  · exact Subtype.val_injective.extend_apply _ _ ⟨j, inside⟩
  · exact (Function.extend_apply' _ _ _ fun ⟨i, same⟩ => inside (same ▸ i.2)).trans (right j inside).symm

/-- A circuit of polynomial size finds `t` errors in a random code of constant rate with probability `2 ^ (-O(t))`. So the hypothesis of
Corollary 7.4 asks for the greatest possible hardness, up to the constant in the exponent. -/
theorem prange_decodes_random_codes {ρ : ℝ} (ρ0 : 0 < ρ) : ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r t : ℕ, ρ * n ≤ r → r ≤ n → 0 < t →
    K * t ≤ n → ¬RandomCodeIsHard n r t (n ^ 6) (1 / 2 ^ (K * t)) := by
  obtain ⟨L, L0, many⟩ : ∃ L : ℕ, 0 < L ∧ 2 < ρ * L := ⟨⌈3 / ρ⌉₊, by positivity, by
    linarith [(div_le_iff₀' ρ0).1 (Nat.le_ceil (3 / ρ))]⟩
  have large : ∀ᶠ n : ℕ in atTop, 21 * n ^ 5 + 2 * n ^ 2 ≤ n ^ 6 ∧ (2 * n + L : ℝ) ≤ ρ * L * n := by growth
  refine ⟨L + 2, large.mono fun n ⟨size, room⟩ r t long rows t0 few hard => ?_⟩
  have pos : 0 < L * t := Nat.mul_pos L0 t0
  have space : 2 * n + L ≤ L * r := by
    have : (2 * n + L : ℝ) ≤ L * r := room.trans (by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
    exact_mod_cast this
  have wins := prange_decoder (ℓ := n / (L * t) + 1) (M := L * t) (hard.mono size le_rfl) rows (by nlinarith)
    (Nat.lt_mul_div_succ n pos).le (Nat.le_of_mul_le_mul_left (c := L) (by nlinarith [Nat.mul_div_le n (L * t)]) L0)
  exact wins.not_gt (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two (by nlinarith)))

/-- With `log n` errors the conclusion fails. -/
theorem few_errors_are_decodable {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ < 1) :
    ¬Polynomially fun n => RandomCodeIsHard n ⌊ρ * n⌋₊ (Nat.log 2 n) := fun hard => by
  obtain ⟨K, easy⟩ := prange_decodes_random_codes (half_pos ρ0)
  have large : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ρ / 2 * n ≤ ⌊ρ * n⌋₊ ∧ ⌊ρ * n⌋₊ ≤ n ∧ K * Nat.log 2 n ≤ n := by growth
  obtain ⟨n, hard, easy, two, long, rows, few⟩ := ((hard (K + 6)).and (easy.and large)).exists
  refine easy _ _ long rows (Nat.log_pos one_lt_two two) few (hard.mono (Nat.pow_le_pow_right (by omega) (by omega))
    (one_div_le_one_div_of_le (by positivity) ?_))
  have : 2 ^ (K * Nat.log 2 n) ≤ n ^ (K + 6) := by
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) K).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact_mod_cast this

/-- Large circuits tell `k²` samples of the conclusion from uniform. -/
theorem lpn_samples_are_recognizable {φ : ℝ} (φ0 : 0 < φ) :
    ∀ᶠ k : ℕ in atTop, ∃ S, ¬(lpn k (k ^ 2) ((k : ℝ) ^ (-φ))).DecisionHard S (1 / 4) := by
  classical
  have large : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-φ) + 2 * (1 / 8) ≤ 1 / 2 ∧
    (2 ^ k + 1) * Real.exp (-(2 * (k ^ 2 : ℕ) * (1 / 8) ^ 2)) ≤ 1 / 2 := by growth
  refine large.mono fun k ⟨low, far⟩ => by_contra fun none => ?_
  have close : Close (1 / 4) (lpn k (k ^ 2) ((k : ℝ) ^ (-φ))).sample (unif _) := fun E => by
    simpa [lpn, unif_prod_unif] using not_not.1 (not_exists.1 none _) _ (HasCirc.table fun x => if E x then (1 : F2) else 0)
  linarith [lpn_far (k := k) (m := k ^ 2) (by positivity) (by norm_num) low, close.statDist_le]

/-- At the noise rate `1 / k` the conclusion fails: `2k` samples are often free of noise, and Gaussian elimination notices. -/
theorem lpn_is_easy_at_rate_one_over_k : ¬DecisionLPN Polynomially fun k => (k : ℝ) ^ (-1 : ℝ) := fun hard => by
  have large : ∀ᶠ k : ℕ in atTop, 0 < k ∧ 2 * k ≤ k ^ 6 ∧ 21 * (2 * k) ^ 5 + 6 * (2 * k) ^ 2 ≤ k ^ 6 ∧
    (1 : ℝ) / (k ^ 6 : ℕ) + 1 / 2 ^ k < 1 / 9 := by growth
  have clean := (Real.tendsto_one_add_div_pow_exp (-1)).eventually_const_le
    (show (1 / 3 : ℝ) < _ by linarith [Real.exp_neg_one_gt_d9])
  obtain ⟨k, hard, clean, pos, samples, size, small⟩ := ((hard 6).and (clean.and large)).exists
  have p := IsProj.id (α := Matrix (Fin (2 * k)) (Fin k) F2 × Str (2 * k))
  have test := hard _ samples _ ((hasCirc_inSpan p.fst p.snd le_rfl (by simp; omega)).mono size)
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at test
  have real : 1 / 9 ≤ (lpn k (2 * k) ((k : ℝ) ^ (-1 : ℝ))).sample.pr
      fun x => x.1 *ᵥ Noise.generalizedInverse x.1 *ᵥ x.2 = x.2 := by
    simp only [NoisyEquations.sample_eq, Law.pr_bind, Law.pr_map]
    refine Law.const_le_ex _ fun A => Law.const_le_ex _ fun s => le_trans ?_
      ((bernoulliBits (Fin (2 * k)) ((k : ℝ) ^ (-1 : ℝ))).mass_le_pr (a := 0) ?_)
    · rw [mass_bernoulli_eq_pow (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast pos) (by norm_num)),
        Real.rpow_neg_one, hammingNorm_zero, Fintype.card_fin, pow_zero, one_mul, Nat.sub_zero, mul_comm 2 k, pow_mul]
      rw [neg_div, ← sub_eq_add_neg, one_div (k : ℝ)] at clean
      nlinarith
    · show A *ᵥ Noise.generalizedInverse A *ᵥ (A *ᵥ s + 0) = A *ᵥ s + 0
      rw [add_zero, mulVec_mulVec, mulVec_mulVec, Noise.mul_generalizedInverse_mul]
  have ideal : (((lpn k (2 * k) ((k : ℝ) ^ (-1 : ℝ))).matrix.prod (unif (Str (2 * k)))).pr
      fun x => x.1 *ᵥ Noise.generalizedInverse x.1 *ᵥ x.2 = x.2) ≤ 1 / 2 ^ k :=
    (Law.pr_prod ..).trans_le (Law.ex_le_const _ fun A => pr_inSpan A (by simp [two_mul]))
  linarith [(abs_le.1 test).2]

/-! ## Worst-case codes -/

/-- One large circuit decodes every code of linear distance. -/
theorem worst_case_codes_are_decodable {a γ : ℝ} (a0 : 0 < a) (a1 : a < 1) (γ0 : 0 < γ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ S, ¬WorstCaseCodeIsHard N (γ * N) ((N : ℝ) ^ (a - 1)) S ((N : ℝ) ^ (-C)) := by
  have rate : a - 1 < 0 := by linarith
  have room : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (a - 1) ≤ 1 ∧ 6 * (N * (N : ℝ) ^ (a - 1)) ≤ ⌊γ / 3 * N⌋₊ ∧
    (⌊γ / 3 * N⌋₊ + ⌊γ / 3 * N⌋₊ : ℕ) < γ * N ∧ (2 : ℝ) ^ (-(⌊γ / 3 * N⌋₊ : ℝ)) ≤ (N : ℝ) ^ (-C) := by growth
  refine room.mono fun N ⟨η1, far, short, rare⟩ =>
    ⟨_, fun h => (h _ (HasCirc.table (search ⌊γ / 3 * N⌋₊))).elim fun H ⟨distance, fails⟩ => ?_⟩
  refine fails.not_ge ((Law.pr_mono _ fun e wrong => Nat.cast_le.2 (le_of_not_ge fun light => ?_)).trans
    (((subPoisson_hammingNorm (Fin N) (by positivity) η1).six_times (by simpa using far) (Nat.cast_nonneg _)).trans rare))
  obtain ⟨light, zero⟩ := search_spec H light
  exact short.not_ge ((distance _ zero (sub_ne_zero.2 wrong)).trans (Nat.cast_le.2 light))

/-- If the distance exceeds the length, only the zero code is left, and Gaussian elimination decodes it. -/
theorem worst_case_needs_codewords {N : ℕ} {η κ : ℝ} (κ0 : 0 ≤ κ) :
    ¬WorstCaseCodeIsHard N (N + 1) η (21 * N ^ 5 + 2 * N ^ 2) κ := fun h => by
  obtain ⟨H, distance, fails⟩ := h _ (hasCirc_solve IsProj.id.fst IsProj.id.snd le_rfl (by simp))
  have injective (s : Str N) (zero : H *ᵥ s = 0) : s = 0 := distance.eq_zero zero
    (by exact_mod_cast Nat.lt_succ_of_le (by simpa using hammingNorm_le_card_fintype (x := s)))
  rw [Law.pr_eq_zero _ fun e => not_not.2 (Noise.generalizedInverse_mulVec injective e)] at fails
  exact fails.not_ge κ0

/-- Errors of rate `x / N` have the weight `⌈x⌉` with noticeable probability. -/
private theorem le_mass_ceil {N : ℕ} {x : ℝ} (one : 1 ≤ x) (fits : ⌈x⌉₊ ≤ N) :
    1 / (8 * (N + 1) : ℝ) ≤ (binomial N (x / N)).mass ⌈x⌉₊ := by
  have up := Nat.le_ceil x
  have near := (Nat.ceil_lt_add_one (zero_le_one.trans one)).le
  generalize ⌈x⌉₊ = w at *
  have x0 : 0 < x := one_pos.trans_le one
  have long : (w : ℝ) ≤ N := Nat.cast_le.2 fits
  have N0 : (0 : ℝ) < N := x0.trans_le (up.trans long)
  have mean := Noise.le_mass_binomial fits
  have ratio : (w / x) ^ w ≤ 8 := calc
    _ ≤ Real.exp (1 / x) ^ w := by
      gcongr
      exact ((div_le_iff₀ x0).2 (by field_simp; linarith)).trans (Real.add_one_le_exp _)
    _ = Real.exp (w * (1 / x)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1 + 1) := by
      gcongr
      rw [mul_one_div, div_le_iff₀ x0]
      linarith
    _ ≤ 8 := by rw [Real.exp_add]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [mass_binomial (by positivity) ((div_le_one N0).2 long)] at mean
  rw [mass_binomial (by positivity) ((div_le_one N0).2 (up.trans long))]
  have rest : 0 ≤ 1 - (w : ℝ) / N := sub_nonneg.2 ((div_le_one N0).2 long)
  have compare : ((w : ℝ) / N) ^ w * (1 - (w : ℝ) / N) ^ (N - w) ≤ 8 * (x / N) ^ w * (1 - x / N) ^ (N - w) := by
    rw [show (w : ℝ) / N = w / x * (x / N) by field_simp, mul_pow, show w / x * (x / N) = (w : ℝ) / N by field_simp]
    gcongr
  calc 1 / (8 * (N + 1) : ℝ) = 1 / (N + 1) / 8 := by field_simp
    _ ≤ N.choose w * (8 * (x / N) ^ w * (1 - x / N) ^ (N - w)) / 8 := by
      gcongr
      exact mean.trans (mul_le_mul_of_nonneg_left compare (Nat.cast_nonneg _))
    _ = _ := by ring

/-- A decoder for all codes of distance `d` decodes a random code, unless that code has a smaller distance. -/
private theorem worstCase_of_random_at {N r w S : ℕ} {d η ε β π κ : ℝ} (le : r ≤ N) (hard : RandomCodeIsHard N r w S ε)
    (close : (unif (Mat r N)).pr (fun H => ¬(LinearCode.ofParityCheck H).DistanceAtLeast d) ≤ β) (η0 : 0 ≤ η) (η1 : η ≤ 1)
    (π0 : 0 < π) (likely : π ≤ (binomial N η).mass w) (κ0 : 0 ≤ κ) (room : ε + β + κ / π < 1) :
    WorstCaseCodeIsHard N d η S κ := fun decoder small => by
  by_contra! good
  let pad {V : Type} [Zero V] (v : Fin r → V) (i : Fin N) : V := if h : i.1 < r then v ⟨i, h⟩ else 0
  have syndrome (H : Mat r N) (e : Str N) : (Matrix.of (pad H) : Mat N N) *ᵥ e = pad (H *ᵥ e) := funext fun i => by
    simp only [pad, mulVec, of_apply]
    split_ifs <;> simp
  have free : IsProj fun x : Mat r N × Str r => ((Matrix.of (pad x.1) : Mat N N), pad x.2) := by
    have p := IsProj.id (α := Mat r N × Str r)
    exact .prodMk (.matrixOf (.pi fun i => .dite _ (fun h => (IsProj.apply _).comp p.fst) fun _ => .const 0))
      (.pi fun i => .dite _ (fun h => (IsProj.apply _).comp p.snd) fun _ => .const 0)
  have wins := hard _ (small.comp_proj free)
  have pos := π0.trans_le likely
  have weight : (bernoulliBits (Fin N) η).pr (hammingNorm · = w) = (binomial N η).mass w := by
    rw [pr_bernoulli_hammingNorm η0 η1 (· = w), Fintype.card_fin, Law.mass]
  have fails : ((syndromeDecoding r (fixedWeight N w)).pr fun p => ¬decoder (Matrix.of (pad p.1.1), pad p.1.2) = p.2) ≤ κ / π + β := by
    refine ((unif (Mat r N)).ex_le_add_pr (φ := fun H => (fixedWeight N w).pr fun e => ¬decoder (Matrix.of (pad H), pad (H *ᵥ e)) = e)
      (by positivity) (fun _ => Law.pr_le_one _ _) fun H far => ?_).trans (add_le_add le_rfl close)
    have distance : (LinearCode.ofParityCheck (Matrix.of (pad H) : Mat N N)).DistanceAtLeast d := fun e zero =>
      not_not.1 far e (funext fun i => by simpa [pad] using congrFun ((syndrome H e).symm.trans zero) (i.castLE le))
    have rare := good _ distance
    simp only [syndrome] at rare
    rw [← bernoulli_cond_weight η0 η1 pos]
    exact (Law.pr_cond_le (weight ▸ pos) _).trans (div_le_div₀ κ0 rare π0 (weight ▸ likely))
  rw [Law.pr_not] at fails
  linarith

/-- The usual conjecture about random codes, which is the hypothesis of Corollary 7.4, implies the hypothesis of Theorem 1.2. -/
theorem worstCase_of_random {a c : ℝ} (a0 : 0 < a) (a1 : a < 1) (c0 : 0 < c)
    (h : ∀ᶠ N : ℕ in atTop, WithBitsOfSecurity (c * (N : ℝ) ^ a) (RandomCodeIsHard N (N / 2) ⌈(N : ℝ) ^ a⌉₊)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      WorstCaseCodeIsHard N (γ * N) ((N : ℝ) ^ (a - 1)) ⌊(2 : ℝ) ^ (c * (N : ℝ) ^ a)⌋₊ ((N : ℝ) ^ (-2 : ℝ)) := by
  classical
  obtain ⟨γ, γ0, half, entropy⟩ := exists_binaryEntropy_le (ε := 1 / 4) (by norm_num)
  have large : ∀ᶠ N : ℕ in atTop, 0 < N ∧ 1 ≤ (N : ℝ) ^ a ∧ ⌈(N : ℝ) ^ a⌉₊ ≤ N ∧ (2 : ℝ) ^ (-(c * (N : ℝ) ^ a)) ≤ 1 / 4 ∧
    (2 : ℝ) ^ (N * (1 / 4 : ℝ)) / 2 ^ (N / 2) ≤ 1 / 4 ∧ (N : ℝ) ^ (-2 : ℝ) / (1 / (8 * (N + 1))) ≤ 1 / 4 := by growth
  refine ⟨γ, γ0, ?_⟩
  filter_upwards [h, large] with N hard ⟨pos, one, fits, secure, rare, small⟩
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have rate : (N : ℝ) ^ (a - 1) = (N : ℝ) ^ a / N := Real.rpow_sub_one N0.ne' a
  have rate1 : (N : ℝ) ^ a / N ≤ 1 := (div_le_one N0).2 (Nat.ceil_le.1 fits)
  rw [rate]
  refine worstCase_of_random_at (β := 1 / 4) (N.div_le_self 2) hard ?_ (by positivity) rate1 (by positivity) (le_mass_ceil one fits)
    (by positivity) (by linarith)
  let light : Finset (Str N) := Finset.univ.filter fun e => (hammingNorm e : ℝ) ≤ γ * N
  have few : (light.card : ℝ) ≤ 2 ^ (N * (1 / 4 : ℝ)) :=
    (card_hammingBall_le_two_rpow γ0.le half 0 light fun e he => by simpa [light, mul_comm] using he).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by simpa using mul_le_mul_of_nonneg_left (entropy γ γ0.le le_rfl) N0.le))
  refine (Law.pr_mono _ fun H close => ?_).trans ((LinearCode.pr_exists_syndrome_eq_zero_le light).trans (le_trans ?_ rare))
  · by_contra! none
    exact close fun e zero ne => le_of_not_ge fun le => none e (by simpa [light] using le) ne zero
  · simp only [ZMod.card, Fintype.card_fin, Nat.cast_ofNat]
    gcongr

end OneHardCode
