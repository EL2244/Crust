import SparseSearchToDecision.Estimator
import SparseSearchToDecision.Lpn.Blinding

/-!
# A test that depends on few bits of the key (Section 6.1)

The test is a vote on the sign of one component of the blinded predictor, at a target and a few written samples. Its
acceptance probability depends only on the bits of the key in these tuples. By Proposition 5.7, some component can be
measured at tuples that contain no cover. Their equations are then linearly independent, so some change of the key flips
its sum on the target and preserves its sum on every written tuple. That change reverses the vote.
-/

noncomputable section
namespace SparseSearchToDecision.Lpn
open Complexity Cryptography Finset Function

variable {ι K : Type} {n m k b L : ℕ} {S : Finset ι} {a : Tuple n k} {z : ι → Sample n k}

/-! ## Tuples without a cover are independent equations -/

/-- If a partial assignment contains no cover, then some shift flips the target and fixes the written samples. -/
theorem exists_flipping_shift (free : CoverFree k S a z) :
    ∃ Δ : Str n, (∀ i ∈ S, parity Δ (z i).1 = 0) ∧ parity Δ a = 1 := by
  by_contra no_shift
  let form (a : Tuple n k) : Str n →ₗ[F2] F2 := F2.linearMap (.mk' (parity · a) fun x y => parity_add x y a)
  -- Otherwise the equation of the target is a sum of written equations, and with them it forms a cover.
  have spanned : form a ∈ Submodule.span F2 ((fun i => form (z i).1) '' S) := by
    rw [Set.image_eq_range]
    exact mem_span_of_iInf_ker_le_ker fun Δ fixes => F2.ne_one_iff.1 fun flips =>
      no_shift ⟨Δ, fun i mem => (Submodule.mem_iInf _).1 fixes ⟨i, mem⟩, flips⟩
  obtain ⟨c, sums⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F2).1 spanned
  have target (Δ : Str n) : form a Δ = ∑ i ∈ S with c i = 1, form (z i).1 Δ := by
    have selects : ∀ c p : F2, c • p = if c = 1 then p else 0 := by decide
    simp only [← sums, LinearMap.sum_apply, LinearMap.smul_apply, selects, sum_filter]
  refine free (insertNone {i ∈ S | c i = 1}) (insertNone.monotone (filter_subset _ _))
    (isCover_iff_sum_eq_zero.2 ⟨⟨none, none_mem_insertNone⟩, fun Δ => ?_⟩)
  rw [sum_insertNone, CharTwo.add_eq_zero]
  exact target Δ

/-! ## The test -/

variable [DecidableEq ι] [Fintype ι] [Fintype K] [Nonempty K]

/-- The test takes the majority of `Q` runs of the estimator, all on the same lists `W`. -/
def test (Q : ℕ) (a : Tuple n k) (A : (ι → Sample n k) → Law F2) (S : Finset ι) (z : ι → Sample n k)
    (W : ι → K → Sample n k) : Law F2 :=
  vote Q (estimate (blind a A) S z W)

variable {Q : ℕ} {A : (ι → Sample n k) → Law F2}

/-- The test reads only the written samples of `z`. -/
theorem test_congr {z' : ι → Sample n k} (same : ∀ i ∈ S, z i = z' i) :
    test (K := K) Q a A S z = test Q a A S z' := by
  have input (i : ι) (kept : Prop) [Decidable kept] (w : Sample n k) :
      (if i ∈ S ∧ kept then z i else w) = if i ∈ S ∧ kept then z' i else w :=
    ite_congr rfl (fun written => same i written.1) fun _ => rfl
  funext W
  simp only [test, estimate, input]

variable [NeZero n] {model : Positions} {η : ℝ}

/-- The acceptance probability depends only on the bits of the key in the target and the written tuples. -/
theorem dependsOn_acceptance :
    DependsOn (acceptance model η (test (K := K) Q a A S z)) (positions (withTarget a z) (insertNone S)) := by
  intro x y agree
  have invisible (i : Option ι) (mem : i ∈ insertNone S) : parity (y - x) (withTarget a z i) = 0 :=
    sum_eq_zero fun e _ => sub_eq_zero.2 (agree _ (mem_positions.2 ⟨i, mem, e, rfl⟩)).symm
  have same_runs (W : ι → K → Sample n k) :
      (estimate (blind a A) S z fun i j => shift (y - x) (W i j)) = estimate (blind a A) S z W := by
    apply meanSign_injective
    rw [meanSign_estimate_shift a A fun i mem => invisible (some i) (some_mem_insertNone.2 mem),
      show parity (y - x) a = 0 from invisible none none_mem_insertNone, bitSign_zero, one_mul]
  rw [← add_sub_cancel x y, acceptance_add]
  exact congrArg (acceptance model η · x) (funext fun W => congrArg (vote Q) (same_runs W).symm)

/-- If the vote is clear for the key `x`, then a shift that flips the target and fixes the written samples reverses
it. -/
theorem acceptance_reverses {x Δ : Str n} {f κ : ℝ} (fixes : ∀ i ∈ S, parity Δ (z i).1 = 0) (flips : parity Δ a = 1)
    (runs : 24 ≤ Q * κ)
    (clear : 16 * squaredError (lists (model.sample (noisyXor η) x) ι K) (estimate (blind a A) S z) f + κ ≤ f ^ 2) :
    2 / 5 ≤ |acceptance model η (test (K := K) Q a A S z) x -
      acceptance model η (test (K := K) Q a A S z) (x + Δ)| := by
  have same_error : squaredError (lists (model.sample (noisyXor η) (x + Δ)) ι K) (estimate (blind a A) S z) (-f) =
      squaredError (lists (model.sample (noisyXor η) x) ι K) (estimate (blind a A) S z) f := by
    rw [← sample_map_shift, lists_map, squaredError, squaredError, Law.ex_map]
    refine Law.ex_congr _ fun W => ?_
    rw [meanSign_estimate_shift a A fixes, flips, bitSign_one]
    ring
  exact vote_separates runs clear (by rwa [same_error])

/-! ## Choosing the component -/

/-- A term of the sum in Proposition 5.7, with `χ = 16`: for some key, and at most `L` written samples without a cover,
the mean `f` of a run of the estimator stands well above its error. -/
theorem exists_clear_estimate {P : Predicate k} {t : ℕ} {A : Tuple n k → (ι → Sample n k) → Law F2}
    (h : IsPredictor model P t b L fun a z => meanSign (A a z)) (large : 2 * k ^ 2 ≤ n) (b_pos : 0 < b) (L_pos : 0 < L)
    (inputs : Fintype.card ι + 1 = m) (rare : m * L * closedBound k t n (2 * k * L) ≤ 1 / 64)
    (long : 2 ^ 19 * b * L ≤ Fintype.card K) :
    ∃ S x a z f, #S ≤ L ∧ CoverFree t S a z ∧
      16 * squaredError (lists (model.sample P x) ι K) (estimate (A a) S z) f + 3 / 4 / (4 * b * m) ^ L ≤ f ^ 2 := by
  have one_le_b : (1 : ℝ) ≤ b := mod_cast b_pos
  have m_pos : 0 < m := by omega
  replace inputs : (Fintype.card ι + 1 : ℝ) = m := mod_cast inputs
  replace long : (2 ^ 19 * b * L : ℝ) ≤ Fintype.card K := mod_cast long
  have β_nonneg : (0 : ℝ) ≤ 1 / (32 * 16 * b) := by positivity
  have q_nonneg := closedBound_nonneg k t n (2 * k * L)
  have total := h.components_measurable K (χ := 16) large b_pos L_pos
    (le_trans (by gcongr ?_ * _ * _; linarith) rare) (by norm_num) rfl (by linarith)
  obtain ⟨S, small, term⟩ := exists_large_term (c := 3 / 4 * (1 / (b : ℝ) ^ L)) β_nonneg
    (by rw [div_le_one (by linarith)]; linarith) (by positivity)
    (le_trans (by linarith [h.le_meanStability β_nonneg]) total)
  obtain ⟨x, term⟩ := (Law.exists_ex_le _ _).imp fun _ => term.trans
  obtain ⟨a, term⟩ := (Law.exists_ex_le _ _).imp fun _ => term.trans
  obtain ⟨z, term⟩ := (Law.exists_ex_le _ _).imp fun _ => term.trans
  simp only [inputs] at term
  have free : CoverFree t S a z := by
    by_contra cover
    rw [ind_neg cover, zero_mul] at term
    exact absurd term (not_le.2 (by positivity))
  rw [ind_pos free, one_mul] at term
  set f := component (model.sample P x) (fun z => meanSign (A a z)) S z
  set v := (lists (model.sample P x) ι K).variance (plugIn (fun z => meanSign (A a z)) S z)
  have square : ((2 : ℝ) ^ #S) ^ 2 = 4 ^ #S := by rw [pow_right_comm]; norm_num
  have error : squaredError (lists (model.sample P x) ι K) (estimate (A a) S z) (f / 2 ^ #S) = v / 4 ^ #S := by
    simp only [squaredError, meanSign_estimate, ← sub_div, div_pow, square, Law.ex_div_const, v, f, Law.variance,
      ex_plugIn]
  refine ⟨S, x, a, z, f / 2 ^ #S, small, free, ?_⟩
  rw [error, div_pow, square, ← le_sub_iff_add_le']
  calc (3 / 4 / (4 * b * m) ^ L : ℝ) = 3 / 4 * (1 / (b : ℝ) ^ L) / m ^ L / 4 ^ L := by rw [mul_pow, mul_pow]; field_simp
    _ ≤ (f ^ 2 - 16 * v) / 4 ^ #S :=
        div_le_div₀ (le_trans (by positivity) term) term (pow_pos four_pos _) (pow_le_pow_right₀ (by norm_num) small)
    _ = f ^ 2 / 4 ^ #S - 16 * (v / 4 ^ #S) := by rw [sub_div, mul_div_assoc]

/-! ## Lemma 6.2 -/

/-- The function `acc` of the key depends on at most `d` bits, and somewhere it drops by `δ` when one bit is flipped. -/
def IsSensitive (d : ℕ) (δ : ℝ) (acc : Str n → ℝ) : Prop :=
  ∃ V : Finset (Fin n), #V ≤ d ∧ DependsOn acc V ∧ ∃ u ξ, δ ≤ acc ξ - acc (ξ + Pi.single u 1)

omit [NeZero n] in
/-- A function of few bits that takes two distant values is sensitive to one of them. -/
theorem isSensitive_of_gap {acc : Str n → ℝ} {V : Finset (Fin n)} {d : ℕ} {δ : ℝ} {x y : Str n} (few : #V ≤ d)
    (junta : DependsOn acc V) (nonneg : 0 ≤ δ) (gap : d * δ < |acc x - acc y|) : IsSensitive d δ acc := by
  rw [← junta fun v (mem : v ∈ V) => V.piecewise_eq_of_mem y x mem] at gap
  obtain ⟨u, -, ξ, -, step⟩ := exists_sensitive_bit acc (V := V) nonneg (fun v outside => by simp [outside])
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) nonneg).trans_lt gap)
  have flipped (c : F2) : update ξ u c + Pi.single u 1 = update ξ u (c + 1) := by
    funext v
    by_cases same : v = u <;> simp [same]
  refine ⟨V, few, junta, u, ?_⟩
  obtain down | up := lt_abs.1 step
  · exact ⟨update ξ u 1, by rw [flipped]; exact down.le⟩
  · exact ⟨update ξ u 0, by rw [flipped, zero_add]; linarith⟩

/-- The length `K` of a list. It is `2¹⁹ b L` rounded up to a power of two, so that fair coins can pick a member. -/
def listLength (b L : ℕ) : ℕ := 2 ^ (Nat.log 2 (b * L) + 20)

instance : NeZero (listLength b L) := ⟨(Nat.two_pow_pos _).ne'⟩

theorem le_listLength (b L : ℕ) : 2 ^ 19 * b * L ≤ listLength b L := by
  have below : b * L < 2 ^ Nat.log 2 (b * L) * 2 := Nat.lt_pow_succ_log_self one_lt_two _
  rw [listLength, pow_add 2 _ 20]
  linarith

theorem listLength_le (b_pos : 0 < b) (L_pos : 0 < L) : listLength b L ≤ 2 ^ 20 * b * L := by
  rw [listLength, pow_add 2 _ 20]
  linarith [Nat.pow_log_le_self 2 (Nat.mul_pos b_pos L_pos).ne']

/-- The number `Q` of runs in a vote. -/
def voteSize (m b L : ℕ) : ℕ := 32 * (4 * b * m) ^ L

/-- The hypotheses of Theorem 6.1, in the form in which they are used. -/
structure Hypotheses (model : Positions) (η : ℝ) (b L : ℕ) (D : Samples n m k → Law F2) : Prop where
  k_pos : 0 < k
  m_pos : 0 < m
  b_pos : 0 < b
  L_pos : 0 < L
  large : 4 * k ^ 2 ≤ n
  rare : m * L * closedBound k k n (2 * k * L) ≤ 1 / 64
  η_nonneg : 0 ≤ η
  η_lt : η < 1 / 2
  distinguishes :
    m * (b : ℝ) ^ (-(L : ℝ) / 2) ≤ labelAdvantage (model.hypergraph n m k) (noisyXor η) (rejectCovers k L D)

/-- **Lemma 6.2.** For some hybrid `j`, some target and at most `L` written samples, the acceptance probability of the
test depends on at most `2 k L` bits of the key, and flipping one of them changes it by `1 / (6 k L)`. -/
theorem exists_sensitive_test {D : Samples n m k → Law F2} (h : Hypotheses model η b L D) :
    ∃ j a S z, #S ≤ L ∧ IsSensitive (2 * k * L) (1 / (6 * k * L)) (acceptance model η
      (test (K := Fin (listLength b L)) (voteSize m b L) a (predictor (unif F2) (rejectCovers k L D) j a) S z)) := by
  obtain ⟨k_pos, m_pos, b_pos, L_pos, large, rare, η_nonneg, η_lt, distinguishes⟩ := h
  have balanced := nullLabel_noisyXor k_pos η
  obtain ⟨j, predicts⟩ := exists_predictor m_pos (distinguishes.trans_eq (labelAdvantage_eq balanced _ _))
  rw [balanced] at predicts
  obtain ⟨S, x, a, z, f, small, free, clear⟩ := exists_clear_estimate (K := Fin (listLength b L)) (m := m)
    (isPredictor_blind k_pos η_nonneg (by linarith) predicts) (by omega) b_pos L_pos
    (by rw [Fintype.card_fin]; omega) rare (by rw [Fintype.card_fin]; exact le_listLength b L)
  obtain ⟨Δ, fixes, flips⟩ := exists_flipping_shift free
  have runs : (voteSize m b L : ℝ) * (3 / 4 / (4 * b * m) ^ L) = 24 := by
    push_cast [voteSize]
    field_simp
    norm_num
  have few : #(positions (withTarget a z) (insertNone S)) ≤ 2 * k * L :=
    calc _ ≤ k * (#S + 1) := by simpa only [card_insertNone] using card_positions_le (withTarget a z) (insertNone S)
      _ ≤ k * (L + L) := Nat.mul_le_mul_left k (by omega)
      _ = 2 * k * L := by ring
  have steps : ((2 * k * L : ℕ) : ℝ) * (1 / (6 * k * L)) = 1 / 3 := by
    push_cast
    field_simp
    norm_num
  exact ⟨j, a, S, z, small, isSensitive_of_gap few dependsOn_acceptance (by positivity)
    (lt_of_lt_of_le (by linarith) (acceptance_reverses fixes flips runs.ge clear))⟩

end SparseSearchToDecision.Lpn
