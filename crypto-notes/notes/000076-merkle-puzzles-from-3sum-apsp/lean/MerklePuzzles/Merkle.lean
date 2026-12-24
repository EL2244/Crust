import MerklePuzzles.Merkle.Binary
import MerklePuzzles.Merkle.Invertible
import MerklePuzzles.Merkle.ManyValues
import MerklePuzzles.Merkle.ReductionCosts

/-!
# From an eavesdropper to an inverter (Section 9)

This is the first of the three links of the proof. It holds for any nearly injective function `Φ`. Merkle's protocol for
`Φ` has negligible error, and its parties cost about as much as an index and `T` evaluations. An eavesdropper with a
polynomially small advantage gives an inverter for `Φ` of almost the same cost. So does an attacker on the one-way
function.

The paper amplifies the inverter's success to 1/8. Here it stays a small negative power of `n`, which is enough for the
next link and changes only the constant `x` in the bound on the advantage.
-/

noncomputable section
namespace MerklePuzzles
open Filter Merkle

variable [Scale] {S J V : ℕ → Type} [∀ N, Finite (S N)] [∀ N, Nonempty (S N)] [∀ N, Fintype (J N)]
  [∀ N, Nonempty (J N)] {Φ : ∀ N, S N → J N → Option (V N)} {T : ℕ → ℕ}

variable (Φ T) in
/-- The hypotheses of Corollary 9.5: the function is `λ⁻²`-almost injective, and `T²` is of the order of the number of
points. -/
structure Suitable : Prop where
  injective : ∀ᶠ N in atTop, AlmostInjective (Φ N) (1 / (repetitions N : ℝ) ^ 2)
  long : ∀ᶠ N in atTop, 2 * Fintype.card (J N) ≤ T N * T N
  short : ∀ᶠ N in atTop, T N * T N ≤ 300 * Fintype.card (J N)

/-- The expected number of common points is bounded. -/
theorem Suitable.pairs_le (suitable : Suitable Φ T) : ∀ᶠ N in atTop, (T N * T N / Fintype.card (J N) : ℝ) ≤ 300 :=
  suitable.short.mono fun N short => (div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).2 (by exact_mod_cast short)

/-! ## The error -/

/-- **The parties agree** except with negligible probability. A batch goes wrong with probability at most `300 / λ`. -/
theorem Suitable.error (suitable : Suitable Φ T) [∀ N, Numbered (J N)] :
    Negligible fun N => (merkle (Φ N) (T N) (repetitions N)).error := by
  have small := Negligible.pow_repetitions (Real.exp_pos (-(1 / 8))) (Real.exp_lt_one_iff.2 (by norm_num))
  refine small.of_eventually_le ?_
  filter_upwards [suitable.injective, suitable.pairs_le, eventually_le_repetitions 1200] with N injective pairs many
  replace many : (1200 : ℝ) ≤ repetitions N := by exact_mod_cast many
  have pos : (0 : ℝ) < repetitions N := by linarith
  unfold merkle
  refine Exchange.error_protocol _ _ ?_
  calc _ ≤ repetitions N * (run (T N) (Φ N)).error := Exchange.error_batch _
    _ ≤ repetitions N * (T N * T N * (1 / (repetitions N : ℝ) ^ 2 / Fintype.card (J N))) :=
        mul_le_mul_of_nonneg_left (error_run _ _ injective (by positivity)) pos.le
    _ = (T N * T N / Fintype.card (J N) : ℝ) / repetitions N := by field_simp
    _ ≤ 1 / 4 := (div_le_iff₀ pos).2 (by linarith)

variable [Model] [∀ N, Stored (S N)] [∀ N, Stored (J N)] [∀ N, Stored (V N)] {good : Filter ℕ} {a e x : ℝ}

/-- To invert `Φ`, it is enough to find some preimage. -/
theorem Suitable.invertible_of_preimage (suitable : Suitable Φ T) (large : good ≤ atTop)
    (h : Achievable good e x fun N => anyPreimage (Φ N)) : Invertible Φ good e (2 * x) := by
  obtain ⟨inverter, cost, success⟩ := h
  refine ⟨inverter, cost, success.sq.of_le large (fun _ => 2) (fun _ => two_pos) .zero ?_⟩
  filter_upwards [suitable.injective] with N h
  have le : 1 / (repetitions N : ℝ) ^ 2 ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (Nat.one_le_cast.2 (repetitions_pos N)))
  have injective : AlmostInjective (Φ N) 1 := ⟨h.defined, fun x x' ne => (h.collisions x x' ne).trans (by gcongr)⟩
  push_cast
  linarith [anyPreimage_sq_le injective zero_le_one (inverter N)]

/-! ## The one-way function

From here on, drawing an index costs `n ^ (a + o(1))`, and drawing a point or evaluating `Φ` costs `n ^ o(1)`. -/

variable [index : Drawable S a] [point : Drawable J 0] [Sized V 0]

/-- **The one-way function is fast.** -/
theorem manyValues_cost (hΦ : Local fun N (p : S N × J N) => Φ N p.1 p.2) :
    (Samples a fun N (_ : Unit) => unif (Fin (repetitions N) → S N × J N)) ∧
      Fast a fun N => manyValues (Φ N) (repetitions N) := by
  have := index.samples.nonneg
  have : Sized S a := index.samples.output
  have : Sized J 0 := point.samples.output
  exact ⟨Samples.unif, Fast.of_local⟩

/-- **An attacker on the one-way function gives an inverter** (Lemma 9.6). -/
theorem Suitable.invertible_of_attacker (suitable : Suitable Φ T) (hΦ : Local fun N (p : S N × J N) => Φ N p.1 p.2)
    (large : good ≤ atTop) (le : a ≤ e) (pos : 0 < x)
    {attacker : ∀ N, (Fin (repetitions N) → S N × Option (V N)) → Law (Fin (repetitions N) → S N × J N)}
    (cost : Samples e attacker)
    (success : ∀ᶠ N in good, (scale N : ℝ) ^ (-x) ≤ (unif (Fin (repetitions N) → S N × J N)).ex fun d =>
      (attacker N (manyValues (Φ N) _ d)).pr (manyValues (Φ N) _ · = manyValues (Φ N) _ d)) :
    Invertible Φ good e (4 * x) := by
  rw [show 4 * x = 2 * (2 * x) by ring]
  refine suitable.invertible_of_preimage large ⟨fun N => invertOne (Φ N) (attacker N), ?cost, ?success⟩
  case cost =>
    have := index.samples.nonneg
    have : Sized S a := index.samples.output
    have : Sized J 0 := point.samples.output
    have : Drawable (fun N => S N × J N) e := ⟨Samples.unif⟩
    have : Sized (fun N => S N × J N) e := Sized.infer
    have one := samples_oneOfMany (f := fun N => withValue (Φ N)) Fast.of_local cost
    exact (one.call fun N (p : S N × V N) => (p.1, some p.2)).step fun N _ d => d.2
  case success =>
    exact (Noticeable.of_rpow large pos.le (by linarith) success).of_le large repetitions repetitions_pos
      (.pow_repetitions (p := 3 / 4) (by norm_num) (by norm_num))
      (suitable.injective.mono fun N => inversion_manyValues (Φ N) (attacker N))

/-! ## The key exchange -/

variable [∀ N, Numbered (J N)] [Index J] [∀ N, Numbered (V N)] [Index V] [Param T] [Grows T a]

/-- **The parties are fast.** -/
theorem merkle_cost (hΦ : Local fun N (p : S N × J N) => Φ N p.1 p.2) :
    (Samples a fun N (_ : Unit) => (merkle (Φ N) (T N) (repetitions N)).alice) ∧
    (Samples a fun N => (merkle (Φ N) (T N) (repetitions N)).bob) ∧
    Fast a fun N => (merkle (Φ N) (T N) (repetitions N)).aliceBit := by
  have batch := (efficient_run T hΦ).batch repetitions
  have code : Local fun N (points : Fin (repetitions N) → Option (J N))
      (p : Fin (repetitions N) × Fin (bitCount (J N))) => toBits (points p.1) p.2 := by locality
  unfold merkle
  exact ⟨batch.alice repetitions, batch.bob repetitions code, batch.aliceBit repetitions code⟩

/-- Steps 1 and 2 of Theorem 9.4. Whoever guesses Bob's bit finds all the points of a batch. -/
theorem Merkle.finds_batch (hΦ : Local fun N (p : S N × J N) => Φ N p.1 p.2) (large : good ≤ atTop) (le : a ≤ e)
    (h : Achievable good e x fun N => (merkle (Φ N) (T N) (repetitions N)).advantage) :
    Achievable good (2 * x + e) (3 * x) fun N => ((run (T N) (Φ N)).batch (repetitions N)).success := by
  obtain ⟨eve, cost, advantage⟩ := h
  -- The predictor for one batch has the advantage `2 / A`, where `A` is about `n ^ x`.
  obtain ⟨A, _, grows, pos, advantage⟩ : Noticeable good x fun N =>
      (merkle (Φ N) (T N) (repetitions N)).advantage (eve N) / repetitions N / 2 := by
    refine advantage.of_le large (fun N => repetitions N * 2) (fun N => Nat.mul_pos (repetitions_pos N) two_pos) .zero
      (.of_forall fun N => le_of_eq ?_)
    have : (0 : ℝ) < repetitions N := Nat.cast_pos.2 (repetitions_pos N)
    push_cast
    field_simp
    ring
  have := grows.nonneg
  -- The decoder asks `2 ^ h`, or about `A²`, questions about each bit.
  obtain ⟨h, _, _, _, enough⟩ := exists_two_pow_ge (x := 2 * x)
    (fun N => 2 * (repetitions N * bitCount (J N)) * (A N * A N)) Grows.infer
  have : Param fun N => 2 ^ h N := Param.pow (m := fun _ => 2) (.infer _)
  have decoder := (((efficient_run T hΦ).batch repetitions).mono le).attackKey
    (ι := fun N => Fin (repetitions N) × Fin (bitCount (J N))) (code := fun N points p => toBits (points p.1) p.2)
    (uncode := fun N w t => ofBits fun l => w (t, l)) (by locality) (by locality) cost h
  -- It succeeds with probability `1 / (A 2 ^ (h + 1))`, or about `A⁻³`.
  refine ⟨_, decoder, fun N => A N * (2 ^ h N * 2), inferInstance, Grows.infer,
    fun N => Nat.mul_pos (pos N) (by positivity), advantage.mono fun N advantage => ?_⟩
  have hA : (0 : ℝ) < A N := Nat.cast_pos.2 (pos N)
  push_cast
  rw [← div_div, div_le_iff₀' (by positivity), ← pow_succ]
  refine Exchange.le_success_attackKey _ _ _ (fun points => funext fun t => ofBits_toBits (points t)) (by positivity) ?_
    ((le_div_iff₀' two_pos).1 advantage)
  rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), pow_two, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  exact_mod_cast enough N

omit [∀ N, Numbered (J N)] [Index J] in
/-- Step 3 of Theorem 9.4. Whoever finds all the points of a batch finds the point of one run in which there is a match,
since a batch almost always has such a run. -/
theorem Suitable.finds_point (suitable : Suitable Φ T) (hΦ : Local fun N (p : S N × J N) => Φ N p.1 p.2)
    [∀ N, NeZero (T N)] (large : good ≤ atTop) (le : a ≤ e)
    (h : Achievable good e x fun N => ((run (T N) (Φ N)).batch (repetitions N)).success) :
    Achievable good e x fun N => (run (T N) (Φ N)).successOn (· ≠ none) := by
  obtain ⟨attacker, cost, success⟩ := h
  refine ⟨_, ((efficient_run T hΦ).mono le).attackOne cost,
    success.of_le large repetitions repetitions_pos (.pow_repetitions (p := 7 / 8) (by norm_num) (by norm_num)) ?_⟩
  filter_upwards [suitable.injective, suitable.long] with N injective long
  refine (Exchange.success_batch _ _ (· ≠ none)).trans (add_le_add (pow_le_pow_left₀ (Law.pr_nonneg ..) ?_ _) le_rfl)
  rw [Law.pr_not]
  linarith [pr_match _ _ injective long]

/-- Steps 4 and 5 of Theorem 9.4. Whoever finds the point of a run finds a preimage of a value that is planted in
Alice's list. -/
theorem Suitable.finds_preimage (suitable : Suitable Φ T) (hΦ : Local fun N (p : S N × J N) => Φ N p.1 p.2)
    [∀ N, NeZero (T N)] (large : good ≤ atTop) (le : a ≤ e)
    (h : Achievable good e x fun N => (run (T N) (Φ N)).successOn (· ≠ none)) :
    Achievable good e x fun N => anyPreimage (Φ N) := by
  obtain ⟨attacker, cost, success⟩ := h
  obtain ⟨fallback, _⟩ := exists_local_point (J := J)
  refine ⟨fun N => invertByRun (Φ N) (attacker N) (fallback N ()), ?cost, ?success⟩
  case cost =>
    have := index.samples.nonneg
    have : Sized S a := index.samples.output
    have : Sized J 0 := point.samples.output
    have planted := cost.call fun N (p : (S N × V N) × Fin (T N) × (Fin (T N) → J N)) =>
      ((p.1.1, fun i => if i = p.2.1 then some p.1.2 else Φ N p.1.1 (p.2.2 i)), some p.2.1)
    exact Samples.draw (Ω := fun N => Fin (T N) × (Fin (T N) → J N))
      (planted.step fun N _ found => found.getD (fallback N ()))
  case success =>
    refine success.of_le large (fun _ => 300) (fun _ => by decide) .zero (suitable.pairs_le.mono fun N pairs => ?_)
    rw [zero_add, Nat.cast_ofNat]
    exact (successOn_run _ _ (fallback N ())).trans (mul_le_mul_of_nonneg_right pairs (anyPreimage_nonneg _))

/-- **An eavesdropper gives an inverter** (Theorem 9.4(b) and Corollary 9.5). -/
theorem Suitable.invertible_of_eavesdropper (suitable : Suitable Φ T) (hΦ : Local fun N (p : S N × J N) => Φ N p.1 p.2)
    [∀ N, NeZero (T N)] (large : good ≤ atTop) (le : a ≤ e) (pos : 0 < x) {eve}
    (cost : Samples e (Y := fun _ => Bool) eve)
    (advantage : ∀ᶠ N in good, (scale N : ℝ) ^ (-x) ≤ (merkle (Φ N) (T N) (repetitions N)).advantage (eve N)) :
    Invertible Φ good (e + 4 * x) (12 * x) := by
  have bit : Achievable good e (2 * x) fun N => (merkle (Φ N) (T N) (repetitions N)).advantage :=
    ⟨eve, cost, .of_rpow large pos.le (by linarith) advantage⟩
  have batch := finds_batch hΦ large le bit
  have point := suitable.finds_point hΦ large (by linarith) batch
  have preimage := suitable.finds_preimage hΦ large (by linarith) point
  rw [show e + 4 * x = 2 * (2 * x) + e by ring, show 12 * x = 2 * (3 * (2 * x)) by ring]
  exact suitable.invertible_of_preimage large preimage

end MerklePuzzles
