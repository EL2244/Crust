import CircuitBounds.Statements
import CircuitBounds.Seeded
import CircuitBounds.Lifting
import CircuitBounds.Algebraic
import CircuitBounds.UpperBound
import CircuitBounds.Barrier
/-!
# Circuit lower bounds are hard to prove

A refutation of Circuit_s(f) has to rule out every small circuit, so we confront it with one that it cannot make sense of
(`Seeded.lean`).

* Against bounded-depth Frege, this is a lookup table in several layers of masking (`Lifting.lean`). A layer hides each value
  among decoys, at a pointer that is held in shares (`Masking.lean`). The terms that miss a share see a random restriction,
  which makes their disjunction simple (`Switching.lean`).
* Against proofs with polynomials, it is a system of linear equations with one decoy for each gate (`Algebraic.lean`).

It remains to choose the largest such circuit that fits into `s` gates.

Each theorem is nearly matched by an upper bound. Proofs with polynomials can try every circuit (`UpperBound.lean`). For
bounded-depth Frege, the upper bound holds for some `f`, unless unrestricted Frege needs proofs of superpolynomial size
(`Barrier.lean`).
-/
namespace CircuitBounds
open ProofSystems Filter

/-- The choice of `h`: about the `m`th root of `s`, divided by `2C`. -/
theorem exists_fitting_parameter {C m n s : ℕ} (hC : 0 < C) (hm : 0 < m) (hn : 0 < n) (large : (2 * C * n : ℝ) ^ m ≤ s) :
    ∃ h : ℕ, n ≤ h ∧ (C * h) ^ m ≤ s ∧ (s : ℝ) ^ (1 / m : ℝ) / (2 * C) ≤ h := by
  have power : ((s : ℝ) ^ (1 / m : ℝ)) ^ m = s := by rw [one_div, Real.rpow_inv_natCast_pow s.cast_nonneg hm.ne']
  have nonneg : 0 ≤ (s : ℝ) ^ (1 / m : ℝ) := by positivity
  generalize (s : ℝ) ^ (1 / m : ℝ) = root at *
  have lower : n ≤ root / (2 * C) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact le_of_pow_le_pow_left₀ hm.ne' nonneg (power ▸ large)
  have upper : C * ⌈root / (2 * C)⌉₊ ≤ root := calc
    _ ≤ C * (2 * (root / (2 * C))) := by
      gcongr
      exact Nat.ceil_le_two_mul (by linarith [(Nat.one_le_cast (α := ℝ)).2 hn])
    _ = root := by field_simp
  refine ⟨⌈root / (2 * C)⌉₊, by exact_mod_cast lower.trans (Nat.le_ceil _), ?_, Nat.le_ceil _⟩
  exact_mod_cast (pow_le_pow_left₀ (by positivity) upper m).trans_eq power

/-- Theorem 1.1 for every encoding. -/
theorem frege_lower_bound_of_encoding (F : Frege.System) :
    ∃ C : ℝ, 0 < C ∧ ∀ d n s : ℕ, 0 < d → 0 < n → (C * n) ^ (25 * d) ≤ s → s ≤ 2 ^ n →
      ∀ (f : Input n → Bool) {V : Type} [DecidableEq V] {Φ : CNF V}, IsEncoding Φ s f →
        NeedsFregeSize F d Φ (2 ^ ((s : ℝ) ^ (1 / (25 * d) : ℝ) / C)) := by
  obtain ⟨C, hC, hardCircuit⟩ := hard_circuit_for_frege F
  refine ⟨2 * C, by positivity, fun d n s hd hn large small f V _ Φ encoding lines refutation depth => ?_⟩
  obtain ⟨h, le, fits, bound⟩ := exists_fitting_parameter hC (by omega) hn large
  obtain ⟨U, size, hard⟩ := hardCircuit hd (by omega) le (fits.trans (small.trans (Nat.pow_le_pow_right (by omega) le)))
  refine le_trans ?_ (hard f (encoding U (size.trans fits)) lines refutation depth)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using bound)

/-- **Theorem 1.1.** -/
theorem frege_lower_bound : FregeLowerBound := fun F =>
  let ⟨C, pos, hard⟩ := frege_lower_bound_of_encoding F
  ⟨C, pos, fun d n s hd hn large small f => hard d n s hd hn large small f (circuitFormula_isEncoding s f)⟩

theorem split_frege_lower_bound : SplitFregeLowerBound := fun F =>
  let ⟨C, pos, hard⟩ := frege_lower_bound_of_encoding F
  ⟨C, pos, fun d n s hd hn large small f => hard d n s hd hn large small f (splitFormula_isEncoding s f)⟩

theorem eventually_pow_le_two_pow (c : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ c ≤ 2 ^ n := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two).eventually (gt_mem_nhds one_pos)] with n ratio
  exact_mod_cast ((div_lt_one (by positivity)).1 ratio).le

/-- To exceed `(2 ^ n) ^ k`, take `h = (k + 1) n`. The circuit then has size O(n^(25d)). -/
theorem no_short_frege_proofs : NoShortFregeProofs := by
  intro F d k c hd shallow
  obtain ⟨C, -, hardCircuit⟩ := hard_circuit_for_frege F
  let A := (C * (k + 1)) ^ (25 * d)
  filter_upwards [eventually_gt_atTop A, (tendsto_rpow_atTop (sub_pos.2 shallow)).comp tendsto_natCast_atTop_atTop
    |>.eventually_ge_atTop A, eventually_pow_le_two_pow (25 * d + 1)] with n large slack small s hs f lines refutation depth
  have hn : 0 < n := by omega
  have le : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left n k.succ_pos
  have expand : (C * ((k + 1) * n)) ^ (25 * d) = A * n ^ (25 * d) := by rw [← mul_assoc, mul_pow]
  have fits : (A * n ^ (25 * d) : ℝ) ≤ s := calc
    _ ≤ (n : ℝ) ^ (c - 25 * d) * n ^ (25 * d) := mul_le_mul_of_nonneg_right slack (by positivity)
    _ = (n : ℝ) ^ c := by rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; simp
    _ ≤ s := hs
  obtain ⟨U, size, hard⟩ := hardCircuit hd (by omega) le <| calc
    _ ≤ n ^ (25 * d + 1) := by rw [expand, pow_succ']; exact Nat.mul_le_mul_right _ large.le
    _ ≤ _ := small.trans (Nat.pow_le_pow_right (by omega) le)
  have reduces := circuitFormula_isEncoding s f U (size.trans (by rw [expand]; exact_mod_cast fits))
  refine le_trans ?_ (hard f reduces lines refutation depth)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by linarith)

theorem no_short_proofs_of_superpolynomial_bounds : NoShortProofsOfSuperpolynomialBounds := by
  intro F d k s superpolynomial
  filter_upwards [no_short_frege_proofs F (d + 1) k (25 * (d + 1) + 1 : ℕ) d.succ_pos (by simp),
    superpolynomial (25 * (d + 1) + 1)] with n hard large f lines refutation depth
  exact hard (s n) (by rw [Real.rpow_natCast]; exact_mod_cast large) f lines refutation
    fun A mem => Nat.le_succ_of_le (depth A mem)

/-- Apply `shallow_refutations` with `d = 2c + 4`, which gives a constant depth `D`, and with `t = n / (D + 1)`. For large `n`
there are fewer than `t ^ d` nodes, and the size `2 ^ (D t)` is less than `2 ^ n`. -/
theorem removing_the_limit : RemovingTheLimit := by
  rintro G basis complete zero ⟨c, hard⟩ F bounded
  obtain ⟨C, refutes⟩ := shallow_refutations bounded complete zero
  generalize hD : C * (2 * (c + 2)) = D
  obtain ⟨n, hard, large, inputs⟩ := ((hard D).and ((eventually_ge_atTop ((2 * D + 4) * (D + 1))).and
    (eventually_pow_le_two_pow ((c + 2) * 3)))).exists
  have four : 4 ≤ n := by nlinarith
  have pos : 0 < n ^ c := by positivity
  have nodes : n + n ^ c + 2 ≤ n ^ (c + 2) := calc
    _ ≤ n ^ c * n * 4 := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ four
  have root : n ≤ (n / (D + 1)) ^ 2 := by
    have lower := (Nat.le_div_iff_mul_le D.succ_pos).2 large
    have upper := Nat.lt_mul_div_succ n D.succ_pos
    generalize n / (D + 1) = t at lower upper ⊢
    nlinarith only [upper, Nat.mul_le_mul_right t lower, lower]
  obtain ⟨f, lines, refutation, depth, size⟩ := refutes (t := n / (D + 1)) (d := 2 * (c + 2)) pos
    (by rw [pow_mul]; exact nodes.trans (Nat.pow_le_pow_left root _))
    ((Nat.pow_le_pow_left nodes 3).trans (by rwa [← pow_mul]))
  rw [hD] at depth size
  have long : 2 ^ n ≤ Frege.proofSize lines := by exact_mod_cast hard f lines refutation depth
  have := (Nat.pow_le_pow_iff_right one_lt_two).1 (long.trans size)
  linarith [Nat.mul_div_le n (D + 1), (Nat.le_div_iff_mul_le D.succ_pos).2 large]

/-- Apply `shallow_refutations` with `s = u ^ e` and `t = 2u`, where `u` is a power of `n`. For large `e` the exponent at
the depth of the refutation is at least `2 / e`, so the lower bound is `2 ^ (u² / C)` and the size is `2 ^ O(u)`. -/
theorem improving_the_exponent : ImprovingTheExponent := by
  rintro G basis complete zero ⟨ε, r, C, fast, hC, hard⟩ F bounded
  obtain ⟨K, refutes⟩ := shallow_refutations bounded complete zero
  have along : Tendsto (fun e : ℕ => (K + 1) * e) atTop atTop :=
    tendsto_atTop_mono (fun e => Nat.le_mul_of_pos_left e K.succ_pos) tendsto_id
  obtain ⟨e, steep, he⟩ := (((fast.comp along).eventually_ge_atTop (2 * (K + 1))).and (eventually_gt_atTop 0)).exists
  have exponent : 2 ≤ e * ε ((K + 1) * e) := by
    simp only [Function.comp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at steep
    exact le_of_mul_le_mul_left (a := (K + 1 : ℝ)) (by linarith) (by positivity)
  generalize ha : 2 * r ((K + 1) * e) + 2 = a
  obtain ⟨n, inputs, two, constant, large⟩ := ((eventually_pow_le_two_pow ((a + 1) * e * 3)).and ((eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop C).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop (C * (K * e * 2)))))).exists
  have square : n ^ 2 ≤ n ^ a := Nat.pow_le_pow_right (by omega) (by omega)
  have root : n ^ a ≤ (n ^ a) ^ e := Nat.le_self_pow he.ne' _
  have nodes : n + (n ^ a) ^ e + 2 ≤ (2 * n ^ a) ^ e := by
    rw [mul_pow]
    nlinarith [Nat.mul_le_mul_right ((n ^ a) ^ e) (Nat.le_self_pow he.ne' 2)]
  have few : (n + (n ^ a) ^ e + 2) ^ 3 ≤ 2 ^ n := calc
    _ ≤ ((n ^ (a + 1)) ^ e) ^ 3 := by
      rw [pow_succ' n a]
      exact Nat.pow_le_pow_left (nodes.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ two) e)) 3
    _ ≤ _ := by rwa [← pow_mul, ← pow_mul, ← mul_assoc]
  have range : (C * n) ^ r ((K + 1) * e) ≤ ((n ^ a) ^ e : ℕ) := calc
    _ ≤ ((n : ℝ) * n) ^ r ((K + 1) * e) := by gcongr
    _ = (n ^ (2 * r ((K + 1) * e)) : ℕ) := by push_cast; rw [pow_mul _ 2, sq]
    _ ≤ _ := by exact_mod_cast (Nat.pow_le_pow_right (by omega) (by omega)).trans root
  have lower : n ≤ n ^ a := Nat.le_self_pow (by omega) n
  generalize n ^ a = u at *
  obtain ⟨f, lines, refutation, depth, size⟩ := refutes (by omega) nodes few
  have long := hard ((K + 1) * e) n (u ^ e) (by positivity) (by omega) range
    ((Nat.le_self_pow three_ne_zero _).trans ((Nat.pow_le_pow_left (by omega) 3).trans few)) f lines refutation
    fun A line => ⟨(depth A line).1, (depth A line).2.trans (Nat.mul_le_mul_right e K.le_succ)⟩
  have short : (Frege.proofSize lines : ℝ) ≤ 2 ^ ((K * e * (2 * u) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast size
  have compare := (Real.rpow_le_rpow_left_iff one_lt_two).1 (long.trans short)
  have one : (1 : ℝ) ≤ u := by exact_mod_cast (by omega : 1 ≤ u)
  have power : (u : ℝ) ^ (2 : ℝ) ≤ ((u ^ e : ℕ) : ℝ) ^ ε ((K + 1) * e) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le one exponent
  have big : C * (K * e * 2) < u := large.trans_le (by exact_mod_cast lower)
  rw [div_le_iff₀ hC] at compare
  rw [Real.rpow_two] at power
  push_cast at compare power
  nlinarith

/-- **Theorem 1.2.** -/
theorem algebraic_lower_bound : AlgebraicLowerBound :=
  let ⟨C, pos, hard⟩ := algebraic_lower_bound_of_encoding
  ⟨C, pos, fun n s hn large f => hard n s hn large f (circuitFormula_isEncoding s f)⟩

theorem split_algebraic_lower_bound : SplitAlgebraicLowerBound :=
  let ⟨C, pos, hard⟩ := algebraic_lower_bound_of_encoding
  ⟨C, pos, fun n s hn large f => hard n s hn large f (splitFormula_isEncoding s f)⟩

theorem no_short_algebraic_proofs : NoShortAlgebraicProofs := fun k =>
  (no_short_algebraic_proofs_of_encoding k).mono fun _ hard s large f => hard s large f (circuitFormula_isEncoding s f)

end CircuitBounds
