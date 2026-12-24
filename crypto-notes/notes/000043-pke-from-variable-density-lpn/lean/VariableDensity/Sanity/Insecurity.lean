import Shared.Cryptography.Noise.Elimination
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Fourier.Bias
import VariableDensity.Conjectures.MatrixForm
import VariableDensity.Monotonicity
import VariableDensity.Reduction.Masks
import VariableDensity.Scheme.Correctness

/-!
# The notions of security can fail

They do not hold for free: textbook attackers break the function, LPN and the scheme at the parameters where they should. And
the scheme has the weakness that Section 3.2 points out.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Filter Finset

variable {w D N h : ℕ} {L : ℝ}

/-- The terms of the strings of one bit are linear. Add them to the labels of two samples, and add the results. What remains
is the sum of the matches of longer strings, whose bias does not depend on the key. -/
theorem IsPseudorandom.two_samples (pseudorandom : IsPseudorandom w (D + 1) L) (gates : 2 * (w + 2) ≤ size L) :
    (∏ i : Fin D, (1 - 1 / 2 ^ (i.val + 1) : ℝ)) ^ (2 * w) ≤ 2 * 2 ^ (-L) := by
  let rest (z : Strings w (D + 1) × F2) : F2 := ∑ j, z.1 j 0 0 + z.2
  have cheap : HasCirc (fun z : Fin 2 → Strings w (D + 1) × F2 => ∑ s, rest (z s)) (size L) := by
    refine (HasCirc.sum (s := w + 1) univ fun s _ => ?_).mono (by simpa using gates)
    simpa using (HasCirc.sum univ fun (j : Fin w) _ => IsProj.hasCirc (s := 0)
      (f := fun z : Fin 2 → Strings w (D + 1) × F2 => (z s).1 j 0 0) (by fun_prop)).add
      ((IsProj.apply s).snd.hasCirc (s := 0))
  have advantage := fewer_samples pseudorandom (show 2 ≤ size L by omega) _ cheap
  have ideal : ((unif (Fin 2 → Strings w (D + 1) × F2)).pr fun z => ∑ s, rest (z s) = 1) = 1 / 2 := by
    have fair : ((unif _).pr fun z => rest z = 1) = 1 / 2 :=
      (pr_unif_comp (law_prod_const fun x : Strings w (D + 1) => law_add_left (∑ j, x j 0 0)) (· = 1)).trans
        (by simp [pr_unif_eq])
    rw [unif_pi, piling_up_pr _ _ fun _ => rest, fair]
    norm_num
  have real : ((samples w (D + 1) 2).pr fun z => ∑ s, rest (z s) = 1) =
      (1 - (∏ i : Fin D, (1 - 1 / 2 ^ (i.val + 1) : ℝ)) ^ (2 * w)) / 2 := by
    rw [samples, Law.pr_bind]
    refine (Law.ex_congr _ fun k => ?_).trans (Law.ex_const _ _)
    have linear : ∀ x k : Str 1, x 0 + (if x = k then 1 else 0) = k 0 + 1 := by decide
    have split (x : Strings w (D + 1)) :
        rest (x, F k x) = ∑ j, (k j 0 0 + 1) + ∑ j, ∑ i ∈ Ioi 0, if x j i = k j i then 1 else 0 := by
      simp only [rest, F, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_succ, Fin.sum_Ioi_zero, ← add_assoc]
      exact congrArg (· + _) (linear (x j 0) (k j 0))
    have bias : ((unif (Strings w (D + 1))).ex fun x => bitSign (∑ j, ∑ i ∈ Ioi 0, if x j i = k j i then 1 else 0 : F2)) =
        (∏ i : Fin D, (1 - 1 / 2 ^ (i.val + 1) : ℝ)) ^ w := by
      rw [unif_pi, piling_up _ _ fun j (x : (i : Fin (D + 1)) → Str (i + 1)) => ∑ i ∈ Ioi 0, if x i = k j i then 1 else 0]
      refine (prod_congr rfl fun j _ => ?_).trans (by rw [prod_const, card_univ, Fintype.card_fin])
      rw [unif_pi, piling_up _ _ fun (i : Fin (D + 1)) (x : Str (i + 1)) => if x = k j i then 1 else 0, Fin.prod_Ioi_zero]
      refine prod_congr rfl fun i _ => ?_
      simp [Law.ex_bitSign, pr_unif_eq, pow_succ]
    simp only [examples, pr_law]
    rw [unif_pi, piling_up_pr _ _ fun _ x => rest (x, F k x)]
    simp only [← Law.ex_bitSign, split, bitSign_add, Law.ex_const_mul, bias, Fin.prod_univ_two]
    rw [mul_mul_mul_comm, ← bitSign_add, CharTwo.add_self_eq_zero, bitSign_zero, one_mul, ← pow_add, two_mul]
  rw [real, ideal] at advantage
  linarith [(abs_le.1 advantage).1]

/-- With strings of one bit only, the function is linear, and two samples give it away. -/
theorem linear_case_is_broken (large : 2 * (w + 2) ≤ size L) : ¬IsPseudorandom w 1 L := fun pseudorandom => by
  have advantage := pseudorandom.two_samples large
  have four : (4 : ℝ) ≤ 2 ^ L := mod_cast le_size_iff.1 (show 4 ≤ size L by omega)
  rw [Fin.prod_univ_zero, one_pow, Real.rpow_neg zero_le_two] at advantage
  linarith [inv_anti₀ four_pos four]

/-- At any depth the bias is at least `16 ^ (-w)`. So the function has at most about `4 w` bits of security, and `w` has to grow
in proportion to `L`. -/
theorem narrow_case_is_broken (large : 4 * w + 2 ≤ L) : ¬IsPseudorandom w (D + 1) L := fun pseudorandom => by
  have product (d : ℕ) : (1 / 4 + 1 / 2 ^ (d + 2) : ℝ) ≤ ∏ i : Fin (d + 1), (1 - 1 / 2 ^ (i.val + 1) : ℝ) := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      have quarter : (1 / 2 ^ (d + 2) : ℝ) ≤ 1 / 2 ^ 2 :=
        one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two (by omega))
      rw [Fin.prod_univ_castSucc, pow_succ _ (d + 2), ← div_div]
      simp only [Fin.val_castSucc, Fin.val_last]
      have pos : (0 : ℝ) ≤ 1 / 2 ^ (d + 2) := by positivity
      nlinarith only [ih, quarter, pos]
  have quarter : (1 / 4 : ℝ) ≤ ∏ i : Fin D, (1 - 1 / 2 ^ (i.val + 1) : ℝ) := by
    rcases D with _ | d
    exacts [by norm_num, (le_add_of_nonneg_right (by positivity)).trans (product d)]
  have gates : 2 * (w + 2) ≤ size L := by
    refine le_size_iff.2 (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two large))
    exact_mod_cast show 2 * (w + 2) ≤ 2 ^ (4 * w + 2) by
      have := (4 * w).lt_two_pow_self
      rw [pow_add]
      omega
  have advantage := pseudorandom.two_samples gates
  have bias := pow_le_pow_left₀ (by norm_num) quarter (2 * w)
  have small : (2 : ℝ) ^ (-L) ≤ (1 / 4) ^ (2 * w) / 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg large)).trans_eq <| by
      rw [Real.rpow_neg zero_le_two, show (4 * w + 2 : ℝ) = (2 * (2 * w + 1) : ℕ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, ← inv_pow, pow_succ]
      norm_num [div_eq_mul_inv]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 4) (2 * w)]

open Matrix Noise in
/-- Gaussian elimination tests whether the labels lie in the span of the columns. Uniform labels rarely do. -/
theorem exists_span_test {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} (rows : Fintype.card ι ≤ n)
    (columns : Fintype.card κ ≤ n) : ∃ test : Matrix ι κ F2 × (ι → F2) → F2, HasCirc test (27 * n ^ 5) ∧
      (∀ A s, test (A, A *ᵥ s) = 1) ∧
      ∀ A, ((unif _).pr fun y => test (A, y) = 1) ≤ 2 ^ Fintype.card κ / 2 ^ Fintype.card ι := by
  classical
  refine ⟨fun p => if p.1 *ᵥ generalizedInverse p.1 *ᵥ p.2 = p.2 then 1 else 0, ?_, fun A s => ite_eq_left ?_, fun A => ?_⟩
  · have p := IsProj.id (α := Matrix ι κ F2 × (ι → F2))
    have inverse := (hasCirc_generalizedInverse (ι := ι) (κ := κ) ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) .id .id) rows
      columns).comp_proj p.fst
    refine ((ringCirc_F2.mulVec (p.fst.hasCirc (s := 0)) (ringCirc_F2.mulVec inverse (p.snd.hasCirc (s := 0)))).eqTest
      (p.snd.hasCirc (s := 0))).mono ?_
    have square : n * n ≤ n ^ 5 := (Nat.mul_le_mul_left n (Nat.le_self_pow (n := 4) (by norm_num) n)).trans_eq (by ring)
    simp only [len_fun, len_F2]
    linarith only [square, Nat.mul_le_mul rows columns, rows, Nat.le_self_pow (n := 5) (by norm_num) n]
  · simp only [mulVec_mulVec, ← Matrix.mul_assoc, mul_generalizedInverse_mul]
  · refine le_trans (Law.pr_mono _ fun y passes => ?_)
      ((Law.pr_exists_le_card_mul_const _ fun s : κ → F2 => (pr_unif_eq (A *ᵥ s)).le).trans_eq (by simp [div_eq_mul_inv]))
    exact ⟨_, (of_not_not fun fails => zero_ne_one ((ite_eq_right fails).symm.trans passes) :
      A *ᵥ generalizedInverse A *ᵥ y = y).symm⟩

open Matrix Noise in
/-- With more samples than a row of runs has bits, the labels of `F` pass that test. So `D` has to grow in proportion to
`L`. -/
theorem shallow_case_is_broken (large : 30 * (w * 2 ^ (D + 1) + 2) ^ 5 ≤ size L) : ¬IsPseudorandom w D L := by
  intro pseudorandom
  let Column := Fin w × Σ i : Fin D, Str (i + 1)
  have columns : Fintype.card Column ≤ w * 2 ^ (D + 1) := by
    have sum (d : ℕ) : ∑ i : Fin d, 2 ^ (i.val + 1) ≤ 2 ^ (d + 1) := by
      induction d with
      | zero => simp
      | succ d ih => rw [Fin.sum_univ_castSucc, pow_succ _ (d + 1)]; simp only [Fin.val_castSucc, Fin.val_last]; omega
    simpa [Column] using Nat.mul_le_mul_left w (sum D)
  have bits (j : Fin w) : D ≤ w * 2 ^ (D + 1) :=
    (D.le_succ.trans Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_left _ j.pos)
  generalize w * 2 ^ (D + 1) = m at large columns bits
  obtain ⟨inSpan, span, passes, fails⟩ := exists_span_test (ι := Fin (m + 2)) (κ := Column) (n := m + 2) (by simp) (by omega)
  let A (x : Fin (m + 2) → Strings w D) : Matrix (Fin (m + 2)) Column F2 := .of fun s => runs (x s)
  let test (z : Fin (m + 2) → Strings w D × F2) : F2 := inSpan (A fun s => (z s).1, fun s => (z s).2)
  have cheap : HasCirc test (size L) := by
    have rows : HasCirc (fun z : Fin (m + 2) → Strings w D × F2 => A fun s => (z s).1) _ :=
      hasCirc_matrix (s := m) fun s ⟨j, i, u⟩ => ((hasCirc_eq_const u).comp_proj
        (f := fun z : Fin (m + 2) → Strings w D × F2 => (z s).1 j i) (by fun_prop)).mono (by simpa using i.isLt.trans_le (bits j))
    have labels : HasCirc (fun (z : Fin (m + 2) → Strings w D × F2) s => (z s).2) 0 := IsProj.hasCirc (by fun_prop)
    refine (span.comp (rows.prodMk labels)).mono (le_trans ?_ large)
    have cube : (m + 2) ^ 3 ≤ (m + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have entries : (m + 2) * (Fintype.card Column * m) ≤ (m + 2) * ((m + 2) * (m + 2)) := by gcongr <;> omega
    simp only [Fintype.card_fin]
    linarith only [cube, entries, ((m + 2) ^ 5).zero_le]
  have real : (samples w D (m + 2)).pr (test · = 1) = 1 := by
    refine (Law.ex_congr _ fun k => Law.pr_eq_one (unif (Fin (m + 2) → Strings w D))
      (E := fun x => inSpan (A x, fun s => F k (x s)) = 1) fun x => ?_).trans (Law.ex_const _ _)
    have labels : (fun s => F k (x s)) = A x *ᵥ runs k := funext fun s => F_eq_dotProduct k (x s)
    rw [labels, passes]
  have ideal : (unif _).pr (test · = 1) ≤ 1 / 4 := by
    rw [← pr_unif_equiv (Equiv.arrowProdEquivProdArrow (Fin (m + 2)) (fun _ => Strings w D) fun _ => F2).symm, pr_unif_prod]
    refine Law.ex_le_const _ fun x => (fails (A x)).trans ?_
    rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) (by norm_num), pow_add]
    linarith only [pow_le_pow_right₀ (one_le_two (α := ℝ)) columns]
  have enough : m + 2 ≤ size L ∧ 2 ≤ size L := by
    have := Nat.le_self_pow (n := 5) (by norm_num) (m + 2)
    omega
  have advantage := fewer_samples pseudorandom enough.1 test cheap
  have two : (2 : ℝ) ≤ 2 ^ L := mod_cast le_size_iff.1 enough.2
  rw [real, Real.rpow_neg zero_le_two] at advantage
  linarith [le_abs_self (1 - (unif _).pr (test · = 1)), inv_anti₀ two_pos two]

open NoisyEquations in
/-- The labels of `N + k` samples of LPN pass the test whenever the noise misses them all, whatever the weight of the
secret. -/
theorem lpn_is_broken_by_elimination {η : ℝ} {k : ℕ} (nonneg : 0 ≤ η) (le_one : η ≤ 1) (large : 30 * (N + k) ^ 5 ≤ size L)
    (rare : 2 ^ (-L) + 1 / 2 ^ k < (1 - η) ^ (N + k)) : ¬LPNIsHard N h η L := fun hard => by
  obtain ⟨test, cheap, passes, fails⟩ := exists_span_test (ι := Fin (N + k)) (κ := Fin N) (n := N + k) (by simp) (by simp)
  have power := Nat.le_self_pow (n := 5) (by norm_num) (N + k)
  have advantage := fewer_equations (m' := N + k) hard (by omega) test (cheap.mono (by omega))
  have real : (1 - η) ^ (N + k) ≤ (sparseSecretLPN N h η (N + k)).sample.pr (test · = 1) := by
    simp only [sample_eq, Law.pr_bind, Law.pr_map]
    refine Law.const_le_ex _ fun A => Law.const_le_ex _ fun s => le_trans ?_
      (Law.pr_mono (E := (· = 0)) _ fun e none => by rw [none, add_zero, passes])
    exact (mass_bernoulli_eq_pow nonneg le_one (0 : Str (N + k))).ge.trans' (by simp)
  have ideal : ((sparseSecretLPN N h η (N + k)).matrix.prod (unif _)).pr (test · = 1) ≤ 1 / 2 ^ k := by
    simp only [Law.prod, Law.pr_bind, Law.pr_map]
    refine Law.ex_le_const _ fun A => (fails A).trans_eq ?_
    simp only [Fintype.card_fin, pow_add]
    field_simp
  linarith [(le_abs_self _).trans advantage]

/-- So without noise, LPN is not hard beyond a polynomial size. -/
theorem noiseless_lpn_is_easy (large : 30 * (N + 1) ^ 5 ≤ size L) : ¬LPNIsHard N h 0 L := by
  refine lpn_is_broken_by_elimination le_rfl zero_le_one large ?_
  have four : (4 : ℝ) ≤ 2 ^ L := mod_cast le_size_iff.1 (show 4 ≤ size L by linarith [Nat.one_le_pow 5 _ N.succ_pos])
  rw [Real.rpow_neg zero_le_two, sub_zero, one_pow]
  linarith [inv_anti₀ four_pos four]

/-- And at the noise rate of the scheme, it is not `2 ^ N ^ (4/5)`-hard. -/
theorem lpn_of_scheme_is_subexponential : ∀ᶠ N : ℕ in atTop, ¬LPNIsHard N (h₀ N) (η₀ N) (N ^ (4 / 5 : ℝ)) := by
  have large : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ (30 * (N + N) ^ 5 : ℕ) ≤ (2 : ℝ) ^ (N : ℝ) ^ (4 / 5 : ℝ) ∧
      2 ^ (-(N : ℝ) ^ (4 / 5 : ℝ)) + 1 / 2 ^ N < (2 : ℝ) ^ (-((N : ℝ) ^ (4 / 5 : ℝ) / 2)) := by growth
  filter_upwards [large] with N ⟨pos, gates, rare⟩
  refine lpn_is_broken_by_elimination (η₀_pos N).le (η₀_le_one N) (le_size_iff.2 gates) (rare.trans_le ?_)
  have one : (1 : ℝ) ≤ h₀ N := Nat.one_le_cast.2 (one_le_h₀ pos)
  have low : η₀ N * (16 * h₀ N) ≤ 1 := (le_div_iff₀ (by linarith)).1 (η₀_between pos).2
  have small : η₀ N * N ≤ N ^ (4 / 5 : ℝ) / 16 := by
    have split : (N : ℝ) = N ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.2 pos)]; norm_num
    have weight : η₀ N * N ^ (1 / 5 : ℝ) ≤ 1 / 16 := by
      linarith only [low, mul_le_mul_of_nonneg_left (show (N : ℝ) ^ (1 / 5 : ℝ) ≤ h₀ N from Nat.le_ceil _) (η₀_pos N).le]
    linarith only [congrArg (η₀ N * ·) split, mul_le_mul_of_nonneg_right weight (Real.rpow_nonneg N.cast_nonneg (4 / 5))]
  have miss : Real.exp (-(2 * η₀ N)) ≤ 1 - η₀ N := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have half : η₀ N ≤ 1 / 2 := by nlinarith only [low, one, η₀_pos N]
    nlinarith only [Real.add_one_le_exp (2 * η₀ N), half, η₀_pos N]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le miss _)
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
  push_cast
  linarith only [small, mul_le_mul_of_nonneg_right Real.half_lt_log_two.le (Real.rpow_nonneg N.cast_nonneg (4 / 5))]

/-- A circuit that is large enough for a table decrypts with the best secret key for the public key that it sees. -/
theorem scheme_is_broken_by_table (long : 12 ≤ N)
    (large : Fintype.card (PublicKey N × Ciphertext N) * (len (PublicKey N × Ciphertext N) + 2) ≤ size L) :
    ¬SchemeIsSecure N L := fun secure => by
  let gap (pk : PublicKey N) (v : SecretKey N) : ℝ :=
    (((scheme N).enc pk 1).pr fun c => decrypt v c = 1) - ((scheme N).enc pk 0).pr fun c => decrypt v c = 1
  choose best isBest using fun pk => Finite.exists_max (gap pk)
  have advantage := secure 1 0 (fun p => decrypt (best p.1) p.2) ((HasCirc.table _).mono (by simpa using large))
  simp only [Encryption.view, Law.pr_bind, Law.pr_map, ← Law.ex_sub] at advantage
  have honest (k : PublicKey N × SecretKey N) : 1 - (scheme N).error k 1 - (scheme N).error k 0 ≤ gap k.1 (best k.1) := by
    have one : (scheme N).error k 1 = 1 - ((scheme N).enc k.1 1).pr fun c => decrypt k.2 c = 1 :=
      (Law.pr_congr _ fun c => Option.some_inj.not).trans (Law.pr_not _ _)
    have zero : (scheme N).error k 0 = ((scheme N).enc k.1 0).pr fun c => decrypt k.2 c = 1 :=
      Law.pr_congr _ fun c => Option.some_inj.not.trans (by generalize decrypt k.2 c = b; revert b; decide)
    exact le_trans (by rw [one, zero, sub_sub_cancel]) (isBest k.1 k.2)
  have average := ((scheme N).gen.ex_mono honest).trans ((le_abs_self _).trans advantage)
  simp only [Law.ex_sub, Law.ex_const] at average
  have twelve : (12 : ℝ) ≤ N := mod_cast long
  have error : (2 : ℝ) ^ (-(N : ℝ) / 4) ≤ 1 / 8 :=
    (Real.rpow_le_rpow_of_exponent_le (z := -3) one_le_two (by linarith)).trans (by norm_num)
  have two : (2 : ℝ) ≤ 2 ^ L :=
    mod_cast le_size_iff.1 (((Nat.le_add_left 2 _).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)).trans large)
  rw [Real.rpow_neg zero_le_two] at average
  linarith [scheme_is_correct N 0, scheme_is_correct N 1, inv_anti₀ two_pos two]

/-- Flipping every `c` turns an encryption of `m` into an encryption of `m + 1`. This is why the paper claims no security
against chosen ciphertexts. -/
theorem flip_ciphertext (pk : PublicKey N) (m : F2) :
    (((scheme N).enc pk m).map fun c r => ((c r).1, (c r).2 + 1)) = (scheme N).enc pk (m + 1) := by
  refine (Law.pi_map _ fun _ (c : Str N × F2) => (c.1, c.2 + 1)).symm.trans (congrArg Law.pi (funext fun r => ?_))
  simp only [encOnce, add_right_comm _ (1 : F2)]
  rfl

end VariableDensity
