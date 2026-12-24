import DecodingToLWE.Attackers.ChosenPlaintexts
import DecodingToLWE.Statements
import DecodingToLWE.Translation.RegularVectors
import Shared.Cryptography.Noise.Elimination
import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.Noise.UniformMatrices
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Gaussian.Modular
import Shared.Probability.RandomLinear

/-! # Tests of the definitions

Nothing here is used in the proof. These are the things that a reader of the statements might wonder about. -/

noncomputable section
namespace DecodingToLWE.Sanity
open Complexity Cryptography Filter Matrix

/-! ## The hypotheses are not absurd -/

/-- An attacker that guesses the errors is right with probability at most 1 / (N choose t). For t = √N that is far below what
the assumption allows. -/
theorem guessing_fails {N t : ℕ} (le : t ≤ N) (guess : Str N) :
    ((halfRateDecoding N t).pr fun p => p.2 = guess) ≤ 1 / (N.choose t : ℝ) := by
  refine (unif (Matrix (Fin (N / 2)) (Fin N) F2)).ex_le_const (φ := fun _ => (fixedWeight N t).mass guess) fun _ => ?_
  rw [mass_fixedWeight le]
  split
  exacts [le_rfl, by positivity]

/-- **The assumption is about computation.** A large enough attacker of any kind finds the errors, by a table, since few
vectors of weight `t` share a syndrome. For t = √N the bound on `δ` tends to 1. -/
theorem large_attackers_decode (𝒜 : Attackers) {N t : ℕ} (le : t ≤ N) {δ : ℝ} (lt : δ < 1 - N.choose t / 2 ^ (N / 2)) :
    ∃ S, ¬ 𝒜.Unpredictable (halfRateDecoding N t) S δ := by
  classical
  let search (p : Matrix (Fin (N / 2)) (Fin N) F2 × Str (N / 2)) : Str N :=
    Classical.epsilon fun e => hammingNorm e = t ∧ p.1 *ᵥ e = p.2
  refine ⟨_, fun h => absurd (h.classical _ (HasCirc.table search)) (not_le.2 (lt.trans_le ?_))⟩
  have fails : ((halfRateDecoding N t).pr fun p => ¬search p.1 = p.2) ≤ N.choose t / 2 ^ (N / 2) := by
    refine (Law.pr_prod' (unif (Matrix (Fin (N / 2)) (Fin N) F2)) (fixedWeight N t)
      fun p => ¬search (p.1, p.1 *ᵥ p.2) = p.2).trans_le (Law.ex_le_const_support _ fun e he => ?_)
    have weight := (mem_support_fixedWeight le).1 he
    have other (e' : Str N) : ((unif (Matrix (Fin (N / 2)) (Fin N) F2)).pr fun H => e' - e ≠ 0 ∧ H *ᵥ (e' - e) = 0) ≤
        1 / 2 ^ (N / 2) := by
      by_cases zero : e' - e = 0
      · simp [zero]
      · exact (Law.pr_mono _ fun _ => And.right).trans_eq ((pr_eq_of_unif (_root_.law_mulVec zero) 0).trans (by simp))
    refine (Law.pr_mono _ fun H wrong => ?_).trans (((unif _).pr_exists_mem_le_card_mul
      (Finset.univ.filter fun e' : Str N => hammingNorm e' = t) fun e' _ => other e').trans_eq ?_)
    · have found := Classical.epsilon_spec (p := fun x => hammingNorm x = t ∧ H *ᵥ x = H *ᵥ e) ⟨e, weight, rfl⟩
      exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, found.1⟩, sub_ne_zero.2 wrong,
        (mulVec_sub _ _ _).trans (sub_eq_zero.2 found.2)⟩
    · rw [Noise.card_weight, mul_one_div]
  rw [Law.pr_not] at fails
  linarith

/-- **Prange's algorithm** is an attacker of polynomial size. One try bets that all errors lie in a set `T` of positions, and
solves for them. With N / 2 - 1 positions and t = √N it wins with probability about 2 ^ (-t). -/
theorem prange_decodes (𝒜 : Attackers) {N t : ℕ} (le : t ≤ N) (T : Finset (Fin N)) {δ : ℝ}
    (lt : δ < (1 - 2 ^ T.card / 2 ^ (N / 2)) * (T.card.choose t / N.choose t)) :
    ¬ 𝒜.Unpredictable (halfRateDecoding N t) (1200 * (23 * N ^ 5 + N)) δ := fun hard => by
  classical
  let part (H : Matrix (Fin (N / 2)) (Fin N) F2) : Matrix (Fin (N / 2)) T F2 := H.submatrix id (↑)
  let attempt (p : Matrix (Fin (N / 2)) (Fin N) F2 × Str (N / 2)) : Str N :=
    Function.extend (↑) (Noise.generalizedInverse (part p.1) *ᵥ p.2) 0
  have p := IsProj.id (α := Matrix (Fin (N / 2)) (Fin N) F2 × Str (N / 2))
  have few : Fintype.card T ≤ N := by simpa using T.card_le_univ
  have inverse := (Noise.hasCirc_generalizedInverse (ι := Fin (N / 2)) (n := N) ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) .id .id)
    (by simpa using Nat.div_le_self N 2) few).comp_proj (f := fun p : _ × Str (N / 2) => part p.1) (p.fst.submatrix _ _)
  have circuit : HasCirc attempt (23 * N ^ 5) :=
    ((IsProj.extend _ .id (.const 0)).comp_circ (ringCirc_F2.mulVec inverse (p.snd.hasCirc (s := 0)))).mono (by
      have : Fintype.card T * (N / 2) ≤ N * N := Nat.mul_le_mul few (Nat.div_le_self N 2)
      have : N * N ≤ N ^ 5 := by nlinarith [Nat.le_self_pow (show 4 ≠ 0 by norm_num) N]
      rw [Fintype.card_fin]
      nlinarith)
  refine not_le.2 lt (le_trans ?_ (Attackers.Unpredictable.classical (by simpa using hard) _ circuit))
  have independent := Noise.pr_dependent_columns (F := F2) (ι := Fin (N / 2)) (κ := T)
  rw [← pr_unif_comp (e := part) (Noise.law_submatrix Function.injective_id Subtype.val_injective), Law.pr_not] at independent
  have inside : (T.card.choose t / N.choose t : ℝ) ≤ (fixedWeight N t).pr fun e => ∀ j ∉ T, e j = 0 := by
    let indicator (U : Finset (Fin N)) : Str N := fun j => if j ∈ U then 1 else 0
    have injective : indicator.Injective := fun U V same => Finset.ext fun j => by
      have := congrFun same j
      by_cases j ∈ U <;> by_cases j ∈ V <;> simp_all [indicator]
    refine le_trans ?_ (Law.pr_mono _ (E := (· ∈ (T.powersetCard t).image indicator)) fun e mem j out => ?_)
    · rw [Law.pr_mem, Finset.sum_image injective.injOn, Finset.sum_congr rfl (g := fun _ => 1 / (N.choose t : ℝ))]
      · simp [div_eq_mul_inv]
      · intro U mem
        rw [mass_fixedWeight le, ite_eq_left (by simpa [hammingNorm, indicator] using (Finset.mem_powersetCard.1 mem).2)]
    · obtain ⟨U, subset, rfl⟩ := Finset.mem_image.1 mem
      exact ite_eq_right fun h => out ((Finset.mem_powersetCard.1 subset).1 h)
  refine (mul_le_mul (by simpa using sub_le_comm.1 independent) inside (by positivity) (Law.pr_nonneg _ _)).trans
    ((Law.pr_prod_and _ _ (fun H => ∀ s, part H *ᵥ s = 0 → s = 0) _).ge.trans
      (Law.pr_mono ((unif _).prod (fixedWeight N t)) (E' := fun p => attempt (p.1, p.1 *ᵥ p.2) = p.2) fun ⟨H, e⟩ ⟨good, inside⟩ => ?_))
  dsimp only at good inside
  have syndrome : H *ᵥ e = part H *ᵥ fun j => e j := funext fun i =>
    (Finset.sum_subset T.subset_univ fun j _ out => by simp [inside j out]).symm.trans (Finset.sum_coe_sort T _).symm
  funext j
  simp only [attempt, syndrome, Noise.generalizedInverse_mulVec good]
  by_cases mem : j ∈ T
  · exact Subtype.val_injective.extend_apply _ _ ⟨j, mem⟩
  · rw [Function.extend_apply' _ _ _ (by simpa using mem), inside j mem, Pi.zero_apply]

/-- So the assumption of Theorem 1.1 fails for γ = 3. -/
theorem exponent_is_bounded (𝒜 : Attackers) :
    ¬ AtSize (fun N => ⌊(2 : ℝ) ^ (3 * √N)⌋₊) fun N => 𝒜.Unpredictable (halfRateDecoding N ⌈√N⌉₊) := fun hard => by
  simp only [AtSize, Real.sqrt_eq_rpow] at hard
  have size : ∀ᶠ N : ℕ in atTop, 1200 * (23 * N ^ 5 + N) ≤ ⌊(2 : ℝ) ^ (3 * (N : ℝ) ^ (1 / 2 : ℝ))⌋₊ := by growth
  have few : ∀ᶠ N : ℕ in atTop, 4 * ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊ + 4 ≤ N := by growth
  have tries : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (2 * (N : ℝ) ^ (1 / 2 : ℝ) + 4) ≤ ⌊(2 : ℝ) ^ (3 * (N : ℝ) ^ (1 / 2 : ℝ))⌋₊ := by growth
  obtain ⟨N, hard, size, few, tries⟩ := (hard.and (size.and (few.and tries))).exists
  have weight := (Nat.ceil_lt_add_one (Real.rpow_nonneg N.cast_nonneg (1 / 2))).le
  generalize ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊ = t at hard few weight
  generalize (N : ℝ) ^ (1 / 2 : ℝ) = x at hard size tries weight
  obtain ⟨T, -, card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (n := N / 2 - 1) (by simp; omega)
  refine prange_decodes 𝒜 (by omega) T ?_ (hard.mono size le_rfl)
  have half : (1 : ℝ) - 2 ^ T.card / 2 ^ (N / 2) = 1 / 2 := by
    rw [show N / 2 = T.card + 1 by omega, pow_succ]
    field_simp
    norm_num
  have quarter : (1 / 4 : ℝ) ^ t ≤ T.card.choose t / N.choose t := by
    have room : (N : ℝ) ≤ 4 * (T.card + 1 - t : ℕ) := by exact_mod_cast (by omega : N ≤ 4 * (T.card + 1 - t))
    rw [le_div_iff₀ (Nat.cast_pos.2 (Nat.choose_pos (by omega)))]
    refine (mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div t N) (by positivity)).trans (le_trans ?_ (Nat.pow_le_choose t _))
    rw [← mul_div_assoc, ← mul_pow]
    gcongr
    linarith
  have four : (4 : ℝ) ^ t ≤ 2 ^ (2 * x + 2) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul_natCast zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  rw [show 2 * x + 4 = 2 * x + 2 + 2 by ring, Real.rpow_add two_pos, Real.rpow_two] at tries
  rw [half]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left quarter (by norm_num))
  rw [_root_.one_div_pow, one_div_mul_one_div]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [pow_pos (show (0 : ℝ) < 4 by norm_num) t])

/-- The encryption scheme has admissible parameters, even for messages of growing length. -/
theorem exists_schemeParameters : ∃ p : SchemeParameters, Tendsto p.l atTop atTop := by
  have large : ∀ᶠ n : ℕ in atTop, 4 * ⌈(n : ℝ) ^ (1 / 20 : ℝ)⌉₊ ≤ ⌈(n : ℝ) ^ (1 / 10 : ℝ)⌉₊ := by growth
  have room : ∀ᶠ n : ℕ in atTop,
      2 * (8 * (⌈(n : ℝ) ^ (1 / 10 : ℝ)⌉₊ : ℝ) * Real.logb 2 n * Real.logb 2 n) ≤ ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ := by growth
  have pos : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ := by growth
  have grows : Tendsto (fun n : ℕ => ⌈(n : ℝ) ^ (1 / 20 : ℝ)⌉₊) atTop atTop := by growth
  refine ⟨⟨fun n => Nat.log 2 ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊, fun n => ⌈(n : ℝ) ^ (1 / 10 : ℝ)⌉₊, fun n => ⌈(n : ℝ) ^ (1 / 20 : ℝ)⌉₊,
    fun n => Real.logb 2 n, 1 / 10, by norm_num, ?_⟩, grows⟩
  filter_upwards [large, room, pos] with n large room pos
  have floor := Nat.floor_le (show 0 ≤ (n : ℝ) ^ (2 / 5 : ℝ) by positivity)
  generalize ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ = x at room pos floor
  have below : (2 : ℝ) ^ Nat.log 2 x ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have above : (x : ℝ) < 2 ^ (Nat.log 2 x + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two x
  rw [pow_succ] at above
  exact ⟨(below.trans floor).trans_eq (by norm_num), Nat.le_ceil _, le_rfl, by linarith, large⟩

/-! ## The conclusions are not trivial -/

/-- Attackers of every kind can at least read their input. More generally, quantum attackers can do all that Boolean circuits
can (`Attackers.Indist.classical` and `Attackers.Unpredictable.classical`). -/
theorem attackers_can_distinguish (𝒜 : Attackers) : ¬ 𝒜.Indist (pure 1) (pure (0 : F2)) 1200 (1 / 2) := fun h => by
  have := Attackers.Indist.classical (S := 0) h id ⟨0, le_rfl, _, .start, fun j => .inl ⟨j, rfl⟩⟩
  simp [Law.pr] at this
  norm_num at this

/-- Large attackers of every kind tell apart what is statistically far apart, by a table. -/
theorem large_attackers_distinguish (𝒜 : Attackers) {X : Type} [Bits X] [Faithful X] [Finite X] {μ ν : Law X} {δ : ℝ}
    (far : δ < statDist μ ν) : ∃ S, ¬ 𝒜.Indist μ ν S δ := by
  classical
  have := Fintype.ofFinite X
  refine ⟨1200 * (Fintype.card X * (len X + 2 * len F2) + 1), fun h => not_le.2 far (Close.statDist_le fun E => ?_)⟩
  simpa using h.classical _ (HasCirc.table fun x => if E x then (1 : F2) else 0)

/-- **The errors do not hide the secret statistically.** At width `s` and a modulus q ≥ `4 B`, the two cases of LWE are almost
disjoint once there are many more than n log q samples, as long as (B / s)² is well above log m.
For q / s ≈ n ^ (1/4), a polynomial q and m = n², the bound tends to 1. -/
theorem lwe_far_from_uniform {q B : ℕ} [NeZero q] {s : ℝ} (hs : 0 < s) (hq : 4 * B ≤ q) (n m : ℕ) :
    1 - m * (2 * gaussianWeight s B) - (q : ℝ) ^ n * (1 / 2) ^ m ≤
      statDist (gaussianLWE q n m s).sample ((unif _).prod (unif (Fin m → ZMod q))) := by
  let Small (r : ZMod q) := ∃ z : ℤ, (z : ZMod q) = r ∧ |z| < B
  let Explained (p : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) := ∃ x, ∀ i, Small (-(p.1 *ᵥ x) i + p.2 i)
  have tail : (discreteGaussianMod q s).pr (¬ Small ·) ≤ 2 * gaussianWeight s B :=
    pr_discreteGaussianMod_le (NeZero.pos q) hs B.cast_nonneg fun z large => by
      exact_mod_cast not_lt.1 fun lt => large ⟨z, rfl, lt⟩
  have half : (unif (ZMod q)).pr Small ≤ 1 / 2 := by
    have := (unif (ZMod q)).pr_le_one fun r => Small r ∨ Small ((2 * B : ℤ) + r)
    rw [Law.pr_or_of_disjoint, pr_unif_comp (law_add_left _) Small] at this
    · linarith
    rintro _ ⟨z, rfl, hz⟩ ⟨z', e, hz'⟩
    rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    rw [abs_lt] at hz hz'
    have := Int.le_of_dvd (by omega) e
    omega
  have real : (gaussianLWE q n m s).sample.pr (¬ Explained ·) ≤ m * (2 * gaussianWeight s B) := by
    simp only [NoisyEquations.sample, NoisyEquations.planted, Law.pr_map, Law.pr_bind]
    refine Law.ex_le_const _ fun A => Law.ex_le_const _ fun x => ?_
    have each (i : Fin m) := (Law.pr_pi_apply (fun _ => discreteGaussianMod q s) i fun r : ZMod q => ¬ Small r).trans_le tail
    refine (Law.pr_mono _ fun e h => ?_).trans ((Law.pr_exists_le_card_mul_const _ each).trans (by rw [Fintype.card_fin]))
    exact not_forall.1 fun all => h ⟨x, fun i => by simpa only [Pi.add_apply, neg_add_cancel_left] using all i⟩
  have uniform : ((unif _).prod (unif _)).pr Explained ≤ (q : ℝ) ^ n * (1 / 2) ^ m := by
    rw [Law.pr_prod]
    refine Law.ex_le_const _ fun A => (Law.pr_exists_le_card_mul_const _ (p := (1 / 2) ^ m) fun x => ?_).trans
      (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow])
    refine (pr_unif_comp (law_add_left (-(A *ᵥ x))) fun y => ∀ i, Small (y i)).trans_le ?_
    rw [unif_fun, Law.pr_iid_forall, Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg _ _) half m
  rw [Law.pr_not] at real
  linarith [(close_statDist (gaussianLWE q n m s).sample ((unif _).prod (unif _))).pr_le Explained]

/-- So a large enough attacker of any kind solves LWE with these parameters, and only the size is at issue. -/
theorem large_attackers_solve_lwe (𝒜 : Attackers) {q B n m : ℕ} [NeZero q] {s δ : ℝ} (hs : 0 < s) (hq : 4 * B ≤ q)
    (lt : δ < 1 - m * (2 * gaussianWeight s B) - (q : ℝ) ^ n * (1 / 2) ^ m) : ∃ S, ¬ 𝒜.DecisionHard (gaussianLWE q n m s) S δ :=
  large_attackers_distinguish 𝒜 (lt.trans_le (lwe_far_from_uniform hs hq n m))

/-- **Gaussian elimination** modulo a prime is an attacker of polynomial size. It solves LWE when the errors are too narrow. -/
theorem elimination_solves_narrow_lwe (𝒜 : Attackers) {q n m : ℕ} [NeZero q] (prime : q.Prime) (le : n ≤ m) {s δ : ℝ} (hs : 0 < s)
    (lt : δ < 1 - m * (2 * gaussianWeight s 1) - (q : ℝ) ^ n / q ^ m) {S : ℕ} (size : 1200 * (200 * q ^ 3 * m ^ 5 + 1) ≤ S) :
    ¬ 𝒜.DecisionHard (gaussianLWE q n m s) S δ := fun hard => by
  classical
  have := Fact.mk prime
  let Exact (p : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) := p.1 *ᵥ (Noise.generalizedInverse p.1 *ᵥ p.2) = p.2
  have digits : Nat.clog 2 q ≤ q := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have ring : RingCirc (ZMod q) (4 * q ^ 3) :=
    have table := ringCirc_table (ZMod q)
    have size : 4 * Fintype.card (ZMod q) ^ 2 * len (ZMod q) ≤ 4 * q ^ 3 := by rw [ZMod.card, len_zmod]; nlinarith
    ⟨table.add.mono size, table.sub.mono size, table.mul.mono size⟩
  have inv : HasCirc (fun x : ZMod q => x⁻¹) (4 * q ^ 3) :=
    (HasCirc.table _).mono (by rw [ZMod.card, len_zmod]; nlinarith [Nat.pow_le_pow_right prime.pos (show 2 ≤ 3 by norm_num)])
  have p := IsProj.id (α := Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q))
  have inverse := (Noise.hasCirc_generalizedInverse (n := m) ring inv (by simp) (by simpa)).comp_proj p.fst
  have test := (ring.mulVec (p.fst.hasCirc (s := 0)) (ring.mulVec inverse (p.snd.hasCirc (s := 0)))).eqTest (p.snd.hasCirc (s := 0))
  have close := (Attackers.Indist.mono hard size le_rfl).classical _ (test.mono (by
    simp only [Fintype.card_fin, len_fun, len_zmod]
    have : m ≤ m ^ 5 := Nat.le_self_pow (by norm_num) m
    have : m * m ≤ m ^ 5 := by nlinarith [Nat.le_self_pow (show 4 ≠ 0 by norm_num) m]
    have : q ≤ q ^ 3 := Nat.le_self_pow (by norm_num) q
    have : q ^ 3 * (m * n) ≤ q ^ 3 * m ^ 5 := Nat.mul_le_mul_left _ (by nlinarith)
    have : m * Nat.clog 2 q ≤ m ^ 5 * q ^ 3 := Nat.mul_le_mul (by omega) (by omega)
    nlinarith))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at close
  have real : (gaussianLWE q n m s).sample.pr (¬ Exact ·) ≤ m * (2 * gaussianWeight s 1) := by
    simp only [NoisyEquations.sample, NoisyEquations.planted, Law.pr_map, Law.pr_bind]
    refine Law.ex_le_const _ fun A => Law.ex_le_const _ fun x => ?_
    have tail : (discreteGaussianMod q s).pr (· ≠ 0) ≤ 2 * gaussianWeight s 1 :=
      pr_discreteGaussianMod_le prime.pos hs zero_le_one fun z nonzero => by
        exact_mod_cast Int.one_le_abs fun zero => nonzero (by simp [zero])
    have each (i : Fin m) := (Law.pr_pi_apply (fun _ => discreteGaussianMod q s) i (· ≠ 0)).trans_le tail
    refine (Law.pr_mono _ fun e h => ?_).trans ((Law.pr_exists_le_card_mul_const _ each).trans (by rw [Fintype.card_fin]))
    refine Function.ne_iff.1 fun zero : e = 0 => h ?_
    simp only [Exact, zero, add_zero, mulVec_mulVec, ← Matrix.mul_assoc, Noise.mul_generalizedInverse_mul]
  have uniform : ((unif _).prod (unif _)).pr Exact ≤ (q : ℝ) ^ n / q ^ m := by
    rw [Law.pr_prod]
    refine Law.ex_le_const _ fun A => (Law.pr_mono _ fun y (h : Exact (A, y)) => (⟨_, h.symm⟩ : ∃ x, y = A *ᵥ x)).trans
      ((Law.pr_exists_le_card_mul_const _ fun x => (pr_unif_eq (A *ᵥ x)).le).trans_eq (by simp [div_eq_mul_inv]))
  rw [Law.pr_not] at real
  linarith [show _ - ((unif _).prod (unif _)).pr Exact ≤ δ from (abs_le.1 close).2]

/-- So the lower bound on the width cannot be dropped from `HighNoiseLWE`. -/
theorem width_is_needed (𝒜 : Attackers) : ¬ ∀ ε > (0 : ℝ), ∀ c : ℕ, Polynomially fun n S δ =>
    ∀ (q m : ℕ) [NeZero q] (s : ℝ), q ≤ 2 ^ n ^ c → m ≤ n ^ c → q / s ≤ (n : ℝ) ^ (1 / 2 - ε) → 0 < s ∧ q.isPowerOfTwo →
      𝒜.DecisionHard (gaussianLWE q n m s) S δ := fun hard => by
  have size : ∀ᶠ n : ℕ in atTop, 1200 * (200 * 2 ^ 3 * (2 * n) ^ 5 + 1) ≤ n ^ 6 := by growth
  have small : ∀ᶠ n : ℕ in atTop, 16 * (n : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 / 2 : ℝ) / 8) := by growth
  obtain ⟨n, hard, size, small, large⟩ :=
    ((hard (1 / 4) (by norm_num) 2 6).and (size.and (small.and (eventually_ge_atTop 4)))).exists
  have pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have root := Real.rpow_pos_of_pos pos (1 / 4)
  have ratio : ((2 : ℕ) : ℝ) / (2 / (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 2 - 1 / 4 : ℝ) := by norm_num
  refine elimination_solves_narrow_lwe 𝒜 Nat.prime_two (by omega) (by positivity) ?_ size
    (hard 2 (2 * n) _ (Nat.le_self_pow (by positivity) 2) (by nlinarith) ratio ⟨by positivity, 1, rfl⟩)
  have weight : gaussianWeight (2 / (n : ℝ) ^ (1 / 4 : ℝ)) 1 = (Real.exp ((n : ℝ) ^ (1 / 2 : ℝ) / 8))⁻¹ := by
    rw [gaussianWeight, ← Real.exp_neg, show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add pos]
    congr 1
    field_simp
    norm_num
  have errors : ((2 * n : ℕ) : ℝ) * (2 * gaussianWeight (2 / (n : ℝ) ^ (1 / 4 : ℝ)) 1) ≤ 1 / 4 := by
    rw [weight, ← mul_assoc, mul_inv_le_iff₀ (Real.exp_pos _)]
    push_cast
    linarith
  have few : ((2 : ℕ) : ℝ) ^ n / (2 : ℕ) ^ (2 * n) ≤ 1 / 4 := by
    rw [two_mul, pow_add, div_mul_cancel_left₀ (by positivity), ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large.trans Nat.lt_two_pow_self.le)
  have tiny : (1 : ℝ) / (n ^ 6 : ℕ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large.trans (Nat.le_self_pow (by norm_num) n))
  linarith

/-- **A sparse subset sum is far from uniform** if there are fewer choices of `w` columns than targets. -/
theorem regularSum_far_from_uniform {q N w : ℕ} [NeZero q] (u : ℕ) (pos : 0 < w) (le : w ≤ N) :
    1 - (N.choose w : ℝ) / q ^ u ≤ statDist (regularSum q u N w).sample ((unif _).prod (unif (Fin u → ZMod q))) := by
  let Explained (p : Matrix (Fin u) (Fin N) (ZMod q) × (Fin u → ZMod q)) :=
    ∃ T ∈ Finset.univ.powersetCard w, p.2 = p.1 *ᵥ fun j => if j ∈ T then 1 else 0
  have real : (regularSum q u N w).sample.pr Explained = 1 := by
    refine Law.pr_eq_one_iff.2 fun p drawn => ?_
    simp only [NoisyEquations.sample, NoisyEquations.planted, Law.mem_support_map, Law.mem_support_bind] at drawn
    obtain ⟨_, ⟨H, -, x, regular, e, zero, rfl⟩, rfl⟩ := drawn
    obtain ⟨T, size, rfl⟩ := exists_set_of_regular pos le regular
    obtain rfl : e = 0 := by simpa [regularSum] using zero
    exact ⟨T, Finset.mem_powersetCard_univ.2 size, add_zero _⟩
  have uniform : ((unif _).prod (unif _)).pr Explained ≤ (N.choose w : ℝ) / q ^ u := by
    rw [Law.pr_prod]
    refine Law.ex_le_const _ fun H => (Law.pr_exists_mem_le_card_mul _ (Finset.univ.powersetCard w) fun T _ =>
      (pr_unif_eq (H *ᵥ fun j => if j ∈ T then 1 else 0)).le).trans_eq ?_
    simp [div_eq_mul_inv]
  exact sub_le_comm.1 (sub_le_iff_le_add.2 (real.ge.trans ((close_statDist _ _).pr_le Explained)) |>.trans uniform)

/-- **Rounding does not hide the secret statistically** either, once there are many more than n log q samples. -/
theorem lwr_far_from_uniform {q p : ℕ} [NeZero q] [NeZero p] (even : 2 ∣ q) (two : 2 ≤ p) (n m : ℕ) :
    1 - (q : ℝ) ^ n * (1 / 2) ^ m ≤ statDist (lwrReal q p n m) (lwrUniform q p n m) := by
  obtain ⟨h, hq⟩ := even
  let Explained (s : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)) := ∃ x, ∀ i, s.2 i = roundDown p ((s.1 *ᵥ x) i)
  have below (a : ZMod q) : p * a.val / q < p :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm q]; exact Nat.mul_lt_mul_of_pos_left a.val_lt (NeZero.pos p))
  have apart {a b : ZMod q} (far : a.val + h ≤ b.val) : roundDown p a ≠ roundDown p b := fun same => by
    have same := CharP.natCast_injOn_Iio (ZMod p) p (below a) (below b) same
    have : p * a.val / q + 1 ≤ p * b.val / q := by
      rw [← Nat.add_div_right _ (NeZero.pos q)]
      exact Nat.div_le_div_right (by nlinarith)
    omega
  have half (k : ZMod p) : ((unif (ZMod q)).pr fun z => roundDown p z = k) ≤ 1 / 2 := by
    have := (unif (ZMod q)).pr_le_one fun z => roundDown p z = k ∨ roundDown p ((h : ZMod q) + z) = k
    rw [Law.pr_or_of_disjoint, pr_unif_comp (law_add_left _) fun z => roundDown p z = k] at this
    · linarith
    intro z first second
    have small : h < q := by have := NeZero.pos q; omega
    have sum : ((h : ZMod q) + z).val = (h + z.val) % q := by rw [ZMod.val_add, ZMod.val_cast_of_lt small]
    have := z.val_lt
    rcases lt_or_ge (h + z.val) q with inside | outside
    · exact apart (by rw [sum, Nat.mod_eq_of_lt inside]; omega) (first.trans second.symm)
    · exact apart (by rw [sum, Nat.mod_eq_sub_mod outside, Nat.mod_eq_of_lt (by omega)]; omega) (second.trans first.symm)
  have real : (lwrReal q p n m).pr Explained = 1 := Law.pr_eq_one_iff.2 fun s drawn => by
    obtain ⟨A, -, drawn⟩ := Law.mem_support_bind.1 drawn
    obtain ⟨x, -, drawn⟩ := Law.mem_support_bind.1 drawn
    obtain rfl : s = (A, roundDown p ∘ (A *ᵥ x)) := by simpa using drawn
    exact ⟨x, fun _ => rfl⟩
  have uniform : (lwrUniform q p n m).pr Explained ≤ (q : ℝ) ^ n * (1 / 2) ^ m := by
    refine (unif (Matrix (Fin m) (Fin n) (ZMod q))).ex_le_const
      (φ := fun A => (unif (Fin m → ZMod q)).pr fun y => Explained (A, roundDown p ∘ y)) fun A => ?_
    refine (Law.pr_exists_le_card_mul_const (unif (Fin m → ZMod q)) (p := (1 / 2) ^ m)
      (E := fun (x : Fin n → ZMod q) y => ∀ i, roundDown p (y i) = roundDown p ((A *ᵥ x) i)) fun x => ?_).trans
      (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow])
    rw [unif_fun, Law.pr_pi_forall _ fun i z => roundDown p z = roundDown p ((A *ᵥ x) i)]
    exact (Finset.prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun i _ => half _).trans_eq (by simp)
  linarith [(close_statDist (lwrReal q p n m) (lwrUniform q p n m)).pr_le Explained]

/-! ## The game for encryption can be won -/

section
open Classical Shared.Quantum DecodingToLWE.Quantum
variable {PK SK C : Type} [Bits PK] [Bits C]

/-- Let a quantum attacker write down the messages `μ` and then output bit `j` of the ciphertext. The game accepts exactly when
that bit is 1. -/
theorem accepts_of_ket {G : Set QGate} {l : ℕ} (A : ChosenPlaintextAttacker G PK C l) (μ : F2 → Str l) {j : Idx C}
    (chooses : ∀ pk : PK, ∃ z, A.choose.op *ᵥ inputState (toBools pk) A.start = ket z ∧ ∀ a i, z (A.messages (a, i)) ↔ μ a i = 1)
    (idle : A.guess = []) (output : A.output = .inl j) (E : Encryption PK SK (Str l) C) (b : F2) :
    A.accepts E b = (E.view fun _ => μ b).pr fun p => bit j p.2 = 1 := by
  refine E.gen.ex_congr fun keys => ?_
  obtain ⟨z, state, holds⟩ := chooses keys.1
  have measured (P : (Idx PK ⊕ Fin A.ancillas → Bool) → Prop) : proj P *ᵥ ket z = if P z then ket z else 0 := funext fun y => by
    rw [proj_mulVec]
    by_cases e : y = z <;> by_cases p : P z <;> simp [e, p, ket_def]
  have chosen (c : C) : A.branch keys.1 μ c = if bit j c = 1 then 1 else 0 := by
    rw [ChosenPlaintextAttacker.branch, state, idle, output, measured, ite_eq_left holds, QCircuit.op_nil, one_mulVec, inputState_eq,
      sideBySide_ket, outcomeProb_ket]
    simp [toBools]
  have others (μ' : F2 → Str l) (ne : μ' ≠ μ) (c : C) : A.branch keys.1 μ' c = 0 := by
    have fails : ¬ ∀ a i, z (A.messages (a, i)) ↔ μ' a i = 1 := fun h => ne <| funext fun a => funext fun i =>
      (by decide : ∀ x y : F2, (x = 1 ↔ y = 1) → x = y) _ _ ((h a i).symm.trans (holds a i))
    rw [ChosenPlaintextAttacker.branch, state, idle, measured, ite_eq_right fails, QCircuit.op_nil, one_mulVec]
    simp [outcomeProb, inputState]
  refine (Finset.sum_eq_single μ (fun μ' _ ne => ?_) (by simp)).trans ?_
  · exact ((E.enc keys.1 (μ' b)).ex_congr (others μ' ne)).trans (Law.ex_const _ _)
  · exact (E.enc keys.1 (μ b)).ex_congr fun c => (chosen c).trans (Law.pr_pure (bit j c) (· = 1)).symm

/-- **Attackers of every kind break a scheme whose ciphertext shows its message** in some bit `j`. The quantum attacker spends 133
gates on one NOT, so that its two ancillas hold the messages 0 and 1. -/
theorem leaking_scheme_is_broken (𝒜 : Attackers) {E : Encryption PK SK (Str 1) C} (j : Idx C)
    (leaks : ∀ pk μ, ∀ c ∈ (E.enc pk μ).support, bit j c = μ 0) : ¬ 𝒜.CPA E 135 (1 / 2) := fun secure => by
  have shown (b : F2) : ((E.view fun _ _ => b).pr fun p => bit j p.2 = 1) = (Law.pure b).pr (· = 1) :=
    (E.gen.ex_congr fun keys => ((E.enc keys.1 fun _ => b).ex_congr_support fun c hc =>
      congrArg (fun x => (Law.pure x).pr (· = 1)) (leaks _ _ c hc)).trans (Law.ex_const _ _)).trans (Law.ex_const _ _)
  suffices |((E.view fun _ _ => 0).pr fun p => bit j p.2 = 1) - (E.view fun _ _ => 1).pr fun p => bit j p.2 = 1| ≤ 1 / 2 by
    rw [shown, shown, Law.pr_pure, Law.pr_pure, ite_eq_right zero_ne_one, ite_eq_left rfl] at this
    norm_num at this
  cases 𝒜 with
  | «classical» => exact secure _ _ (IsProj.const _).hasCirc (IsProj.const _).hasCirc _ (IsProj.id.snd.bit j).hasCirc
  | quantum G gates advice =>
    obtain ⟨flip, short, op⟩ := (expresses_standardGates gates.hadamard gates.piOverEight gates.cnot .not
      (.inl (.inl rfl))).relabel (wire₁ (.inr 1 : Idx PK ⊕ Fin 2))
    let place : F2 × Fin 1 ↪ Fin 2 := ⟨fun p => if p.1 = 1 then 1 else 0, by unfold Function.Injective; decide⟩
    let A : ChosenPlaintextAttacker G PK C 1 := ⟨2, zeros, flip, place.trans .inr, [], .inl j⟩
    have chooses (pk : PK) : ∃ z, flip.op *ᵥ inputState (toBools pk) zeros = ket z ∧ ∀ a i, z (.inr (place (a, i))) ↔ a = 1 := by
      rw [op, onWires_not, inputState_zeros, basisMap_mulVec_ket, show wire₁ (.inr 1 : Idx PK ⊕ Fin 2) 0 = .inr 1 from rfl]
      exact ⟨_, rfl, fun a _ => by by_cases e : a = 1 <;> simp [place, e]⟩
    have accepts := accepts_of_ket A (fun a _ => a) chooses rfl rfl E
    rw [← accepts 0, ← accepts 1]
    exact secure A (Advice.allows_iff.2 Advice.permits_zeros) (Nat.add_le_add_right short 2)

/-- In particular they break the scheme that sends its message as it is. -/
theorem plaintext_is_broken (𝒜 : Attackers) :
    ¬ 𝒜.CPA (⟨pure ((), ()), fun _ => pure, fun _ => some⟩ : Encryption Unit Unit (Str 1) (Str 1)) 135 (1 / 2) :=
  leaking_scheme_is_broken 𝒜 ⟨0, ()⟩ fun _ μ c h => congrFun (show c = μ by simpa using h) 0

end

end DecodingToLWE.Sanity
