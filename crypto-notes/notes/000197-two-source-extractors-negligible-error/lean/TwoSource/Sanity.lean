import TwoSource.Main
import TwoSource.OutputLength
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear

/-!
# The definitions mean what they should

`IsExtractor` implies the elementary condition of Chor and Goldreich, which only counts strings. The inner product
satisfies it above half the length. A function that ignores one of its sources does not, and at min-entropy below
`log n` no function does. The inner product is not non-malleable; see also `output_must_shrink`. The ranges of the
theorems are not empty, and Theorem 1.1 holds for a machine that works on plain strings.
-/

noncomputable section

namespace TwoSource

open Complexity Filter

variable {n n' m k k' τ : ℕ} {ε : ℝ}

/-- On every large rectangle `A × B`, an extractor hits each set of outputs about as often as it should, even if the set
is chosen after `y`. -/
theorem IsExtractor.rectangles {Ext : BitString n → BitString n' → BitString m} (h : IsExtractor Ext k k' ε)
    {A : Finset (BitString n)} {B : Finset (BitString n')} (hA : 2 ^ k ≤ A.card) (hB : 2 ^ k' ≤ B.card)
    (T : BitString n' → Finset (BitString m)) :
    |(∑ y ∈ B, (((A.filter fun x => Ext x y ∈ T y).card : ℝ) / A.card - (T y).card / 2 ^ m)) / B.card| ≤ ε := by
  have neA : A.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (by positivity) hA)
  have neB : B.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (by positivity) hB)
  have := (h _ _ (hasMinEntropy_unifOn neA hA) (hasMinEntropy_unifOn neB hB)).abs_test_le fun y z => z ∈ T y
  rw [Law.ex_prod', ex_unifOn] at this
  simpa only [Law.ex_testFunction, Law.ex_const, pr_unifOn, pr_unif_mem, card_bitString, Nat.cast_pow, Nat.cast_ofNat]
    using this

/-- A bit has error `1 / 2` if, on some large rectangle, it depends on `y` alone. -/
theorem IsExtractor.half_le {Ext : BitString n → BitString n' → BitString 1} (h : IsExtractor Ext k k' ε)
    {A : Finset (BitString n)} {B : Finset (BitString n')} (hA : 2 ^ k ≤ A.card) (hB : 2 ^ k' ≤ B.card)
    (g : BitString n' → BitString 1) (same : ∀ x ∈ A, ∀ y ∈ B, Ext x y = g y) : 1 / 2 ≤ ε := by
  have neA : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (lt_of_lt_of_le (by positivity) hA).ne'
  have neB : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (lt_of_lt_of_le (by positivity) hB).ne'
  have bias := h.rectangles hA hB fun y => {g y}
  rw [Finset.sum_congr rfl fun y hy => by
    rw [Finset.filter_true_of_mem fun x hx => Finset.mem_singleton.2 (same x hx y hy), div_self neA,
      Finset.card_singleton], Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ neB] at bias
  exact le_trans (by norm_num) ((le_abs_self _).trans bias)

/-- One source is not enough: a function of the first source alone has error `1 / 2`, even if that source lacks only one
bit of min-entropy. -/
theorem one_source_fails (f : BitString (n + 1) → BitString 1)
    (h : IsExtractor (fun x (_ : BitString n') => f x) n n' ε) : 1 / 2 ≤ ε := by
  obtain ⟨z, -, large⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (f := f) (n := 2 ^ n) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by simp [pow_succ'])
  exact h.half_le large (B := Finset.univ) (by simp) (fun _ => z) fun x hx _ _ => (Finset.mem_filter.1 hx).2

/-- Some lower bound on the min-entropy is needed: if `k' ≤ log (n - k)`, every function has error `1 / 2`. -/
theorem low_entropy_fails (Ext : BitString n → BitString n' → BitString 1) (hk' : k' ≤ n') (low : k + 2 ^ k' ≤ n)
    (h : IsExtractor Ext k k' ε) : 1 / 2 ≤ ε := by
  classical
  obtain ⟨B, -, card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (BitString n'))) (n := 2 ^ k')
    (by rw [Finset.card_univ, card_bitString]; exact Nat.pow_le_pow_right two_pos hk')
  -- Many strings `x` give the same bits on all of `B`.
  obtain ⟨g, -, large⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (f := fun x (y : B) => Ext x y) (n := 2 ^ k) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by
      rw [Finset.card_univ, Finset.card_univ, Fintype.card_fun, card_bitString, card_bitString, Fintype.card_coe, card,
        pow_one, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega))
  refine h.half_le large card.ge (fun y => if hy : y ∈ B then g ⟨y, hy⟩ else 0) fun x hx y hy => ?_
  rw [dite_eq_left hy, ← (Finset.mem_filter.1 hx).2]

/-- A non-malleable extractor is in particular an extractor. -/
theorem IsNonMalleable.isExtractor {Ext : BitString n → BitString n → BitString m} {k : ℝ} (pos : 0 < n)
    (h : IsNonMalleable Ext τ k ε) : IsExtractor Ext k k ε := fun X Y hX hY =>
  (h X Y hX hY (fun _ x => x + 1) (fun _ y => y)
    fun _ => .inl fun x e => by simpa using congrFun e ⟨0, pos⟩).comp Prod.fst

/-- An output that can be computed from what is given is as far from uniform as it can be. -/
theorem le_of_determined {Ω ζ : Type} {μ : Law Ω} {A : Ω → BitString m} {Z : Ω → ζ} (g : ζ → BitString m)
    (determined : ∀ ω, A ω = g (Z ω)) (h : μ.UniformGiven A Z ε) : 1 - 2⁻¹ ^ m ≤ ε := by
  have test := Law.uniformGiven_iff.1 h fun z a => a = g z
  rw [Law.ex_testFunction, μ.pr_eq_one determined] at test
  simpa only [pr_unif_eq, card_bitString, Law.ex_const, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow] using test

theorem hasMinEntropy_unif (hk : k ≤ n) : (unif (BitString n)).HasMinEntropy k := by
  rw [unif_eq_unifOn]
  exact hasMinEntropy_unifOn _ (by rw [Finset.card_univ, card_bitString]; exact Nat.pow_le_pow_right two_pos hk)

/-- A function of the second source alone fails even on uniform sources, because that source is given. -/
theorem second_source_fails (g : BitString n' → BitString m)
    (h : IsExtractor (fun (_ : BitString n) y => g y) n n' ε) : 1 - 2⁻¹ ^ m ≤ ε :=
  le_of_determined g (fun _ => rfl) (h _ _ (hasMinEntropy_unif le_rfl) (hasMinEntropy_unif le_rfl))

/-! ## The inner product -/

/-- The inner product modulo 2. -/
def innerProduct (x y : BitString n) : BitString 1 := fun _ => x ⬝ᵥ y

/-- The first row of Table 1: the inner product is an extractor as soon as `k + k'` exceeds `n`. -/
theorem isExtractor_innerProduct (k k' : ℝ) : IsExtractor (innerProduct (n := n)) k k' (√(2 ^ (n - k - k'))) := by
  classical
  intro X Y hX hY
  let d (y : BitString n) : ℝ := statDist (X.map (innerProduct · y)) (unif _)
  have each (y) : X.UniformGiven (innerProduct · y) (fun _ => ()) (d y) := Law.uniformGiven_iff.2 fun T => by
    rw [Law.ex_testFunction, Law.ex_const]
    exact (le_abs_self _).trans (close_statDist (X.map (innerProduct · y)) (unif _) (T ()))
  refine ((Law.uniformGiven_prod d each).comp Prod.fst).mono (Real.le_sqrt_of_sq_le ?_)
  -- For a uniform second argument, two different strings have the same inner product half of the time.
  have collide : ((unif (BitString n)).ex fun y => (X.map (innerProduct · y)).collision) ≤ X.collision + 1 / 2 :=
    calc _ = X.ex fun x' => X.ex fun x => (unif (BitString n)).pr fun y => innerProduct x y = innerProduct x' y := by
          simp only [Law.collision, Law.ex_map, Law.mass_map, Law.pr]
          exact (Law.ex_comm _ X _).trans (X.ex_congr fun _ => Law.ex_comm _ X _)
      _ ≤ X.ex fun x' => X.ex fun x => (if x = x' then 1 else 0) + 1 / 2 := by
          refine X.ex_mono fun x' => X.ex_mono fun x => ?_
          split_ifs with e
          · exact (Law.pr_le_one _ _).trans (by norm_num)
          · have half := isUniversalHash_dotProduct (F := ZMod 2) x x' e
            rw [pr_law, Nat.card_zmod, Nat.cast_ofNat] at half
            refine le_trans (Law.pr_mono _ fun y same => ?_) (half.trans_eq (zero_add _).symm)
            exact (dotProduct_comm _ _).trans ((congrFun same 0).trans (dotProduct_comm _ _))
      _ = _ := by simp only [Law.ex_add, Law.ex_const, ← Law.pr_eq]; rfl
  have squares : ∑ y, d y ^ 2 ≤ 2 ^ n * X.collision := by
    have single (y) : 4 * d y ^ 2 ≤ 2 * (X.map (innerProduct · y)).collision - 1 := by
      have := statDist_unif_sq_le_collision (X.map (innerProduct · y))
      rw [card_bitString] at this
      push_cast at this
      linarith
    have mean := (unif (BitString n)).ex_mono single
    rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const_mul, Law.ex_const] at mean
    rw [sum_eq_card_mul_ex_unif, card_bitString]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [X.collision_nonneg]) (by positivity)
  calc Y.ex d ^ 2 ≤ Y.collision * ∑ y, d y ^ 2 := by
        rw [Law.ex_eq_sum_mass, Law.collision_eq_sum]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 2 ^ (-k') * (2 ^ n * 2 ^ (-k)) :=
        mul_le_mul hY.collision_le (squares.trans (mul_le_mul_of_nonneg_left hX.collision_le (by positivity)))
          (by positivity) (by positivity)
    _ = 2 ^ (n - k - k') := by
        rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring

/-- The inner product is malleable: a shift of the first source changes the output by a known amount. -/
theorem innerProduct_malleable (pos : 0 < n) (hk : k ≤ n) (h : IsNonMalleable (innerProduct (n := n)) (τ + 1) k ε) :
    1 / 2 ≤ ε := by
  have test := h _ _ (hasMinEntropy_unif hk) (hasMinEntropy_unif hk) (fun _ x => x + 1) (fun _ y => y)
    fun _ => .inl fun x e => by simpa using congrFun e ⟨0, pos⟩
  refine le_trans (by norm_num) (le_of_determined (fun z => z.2 0 - innerProduct 1 z.1) (fun w => ?_) test)
  funext i
  simp [innerProduct, add_dotProduct]

/-! ## The ranges are not empty -/

/-- Theorem 1.1 at min-entropy `n ^ δ`. One function and one `c` serve every `δ`. -/
theorem extractor_at_every_power :
    ∃ (c : ℝ) (Ext : ∀ n k : ℕ, BitString n → BitString n → BitString (9 * k / 10)), 0 < c ∧
      PolyTime (fun (⟨n, k, x, y⟩ : Σ n, ℕ × BitString n × BitString n) => List.ofFn (Ext n k x y)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n : ℝ) ^ δ ≤ k → k ≤ n →
        IsExtractor (Ext n k) k k (2 ^ (-(k : ℝ) ^ c)) := by
  obtain ⟨C, c, n₀, Ext, hC, hc, fast, works⟩ := extractor
  refine ⟨c, Ext, hc, fast, fun δ hδ => ?_⟩
  filter_upwards [threshold_le_rpow hC hδ, eventually_ge_atTop n₀] with n below hn k above hk
  exact works n k hn (below.trans above) hk

/-- Theorem 1.2 at min-entropy `n ^ δ`. -/
theorem non_malleable_at_every_power :
    ∃ (c : ℝ) (Ext : ∀ n k τ : ℕ, BitString n → BitString n → BitString (k / (τ + 3))), 0 < c ∧
      PolyTime (fun (⟨n, k, τ, x, y⟩ : Σ n, ℕ × ℕ × BitString n × BitString n) => List.ofFn (Ext n k τ x y)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k τ : ℕ, (n : ℝ) ^ δ ≤ k → k ≤ n → τ ≤ (k : ℝ) ^ c →
        IsNonMalleable (Ext n k τ) τ k (2 ^ (-(k : ℝ) ^ c)) := by
  obtain ⟨C, c, n₀, Ext, hC, hc, fast, works⟩ := non_malleable_extractor
  refine ⟨c, Ext, hc, fast, fun δ hδ => ?_⟩
  filter_upwards [threshold_le_rpow hC hδ, eventually_ge_atTop n₀] with n below hn k τ above hk hτ
  exact works n k τ hn (below.trans above) hk hτ

/-- In Theorems 7.6 and 12.2, whatever `c` is, some `s` meets the lower bounds while `(s ^ c) ^ 2 ≤ n`. Then the
`2 ^ s ^ c` excluded strings are a tiny part of the `2 ^ n`. -/
theorem exists_size (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ s : ℕ, 2 ≤ s ∧ Real.logb 2 n ≤ s ∧ threshold 1 n ≤ s ∧ (s ^ c) ^ 2 ≤ n := by
  have pos : (0 : ℝ) < 1 * ((2 * (c * 2) + 1 : ℕ) : ℝ) := by positivity
  filter_upwards [threshold_le_rpow pos one_pos, eventually_le_logb 2, eventually_ge_atTop 2] with n below long two
  have log := logb_le_threshold le_rfl two
  rw [← threshold_rpow, Real.rpow_natCast, Real.rpow_one] at below
  generalize threshold 1 n = t at *
  have le := Nat.le_ceil t
  have lt := Nat.ceil_lt_add_one (show 0 ≤ t by linarith)
  refine ⟨⌈t⌉₊, by exact_mod_cast long.trans (log.trans le), log.trans le, le, ?_⟩
  rw [← pow_mul, ← Nat.cast_le (α := ℝ), Nat.cast_pow]
  calc (⌈t⌉₊ : ℝ) ^ (c * 2) ≤ (t ^ 2) ^ (c * 2) := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ ≤ t ^ (2 * (c * 2) + 1) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ n := below

/-! ## Theorem 1.1 in elementary terms -/

/-- The bits of a string, as a machine reads and writes them. -/
def bits (x : BitString n) : List Bool := List.ofFn fun i => decide (x i = 1)

/-- The `n` bits of `w` from position `a` on. -/
def readBits (w : List Bool) (a n : ℕ) : BitString n := fun i => if w.getD (a + i) false then 1 else 0

theorem readBits_bits (u v : List Bool) (x : BitString n) {a : ℕ} (ha : a = u.length) :
    readBits (u ++ (bits x ++ v)) a n = x := by
  funext i
  have two : ∀ b : ZMod 2, (if b = 1 then 1 else 0) = b := by decide
  rw [readBits, ha, List.getD_append_right _ _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by simp [bits])]
  simp [bits, two]

@[ptime] theorem ptime_readBits {α : Type} {e : α → Tree} {w : α → List Bool} {a n : α → ℕ} (hw : PTime e w)
    (ha : PTime e a) (hn : PTime e n) : PTime e fun z => readBits (w z) (a z) (n z) :=
  .lam (.fin hn) (by unfold readBits; ptime)

/-- Theorem 1.1 without the shared library's probability and codes. One machine reads `1ᵏ 0 x y` and writes the output
within `n ^ d` steps, and the output is balanced on every rectangle with sides of `2 ^ k` strings or more. -/
theorem extractor_in_elementary_terms :
    ∃ (C c : ℝ) (n₀ d : ℕ) (M : TuringMachine), 0 < C ∧ 0 < c ∧ ∀ n k : ℕ, n₀ ≤ n → threshold C n ≤ k → k ≤ n →
      ∃ Ext : BitString n → BitString n → BitString (9 * k / 10),
        (∀ x y, M.Outputs (List.replicate k true ++ false :: (bits x ++ bits y)) (bits (Ext x y)) (n ^ d)) ∧
        ∀ A B : Finset (BitString n), 2 ^ k ≤ A.card → 2 ^ k ≤ B.card →
          ∀ T : BitString n → Finset (BitString (9 * k / 10)),
            |(∑ y ∈ B, (((A.filter fun x => Ext x y ∈ T y).card : ℝ) / A.card - (T y).card / 2 ^ (9 * k / 10))) /
              B.card| ≤ 2 ^ (-(k : ℝ) ^ c) := by
  obtain ⟨C, c, n₀, Ext, hC, hc, fast, works⟩ := extractor
  let parse (w : List Bool) : Σ n, ℕ × BitString n × BitString n :=
    ⟨(w.length - w.idxOf false) / 2, w.idxOf false, readBits w (w.idxOf false + 1) _,
      readBits w (w.idxOf false + 1 + (w.length - w.idxOf false) / 2) _⟩
  have parses : PTime enc parse := by
    dsimp only [parse]
    ptime
  obtain ⟨M, d, hM⟩ := PTime.exists_machine (x := fun w => w)
    ((fast.ptime.pull parse parses).map (f := fun _ b => decide (b = 1)) (by ptime))
  refine ⟨C, c, max n₀ 4, 2 * d, M, hC, hc, fun n k hn above hk =>
    ⟨Ext n k, fun x y => ?_, fun A B hA hB => (works n k (by omega) above hk).rectangles hA hB⟩⟩
  have parsed : parse (List.replicate k true ++ false :: (bits x ++ bits y)) = ⟨n, k, x, y⟩ := by
    have index : (List.replicate k true ++ false :: (bits x ++ bits y)).idxOf false = k := by
      simp [List.idxOf_append]
    have length : ((List.replicate k true ++ false :: (bits x ++ bits y)).length - k) / 2 = n := by
      simp [bits]
      omega
    have first := readBits_bits (List.replicate k true ++ [false]) (bits y) x (a := k + 1) (by simp)
    have second := readBits_bits (List.replicate k true ++ false :: bits x) [] y (a := k + 1 + n)
      (by simp [bits]; omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at first second
    generalize List.replicate k true ++ false :: (bits x ++ bits y) = w at *
    subst index length
    exact congrArg (Sigma.mk _) (Prod.ext rfl (Prod.ext first second))
  have run := hM (List.replicate k true ++ false :: (bits x ++ bits y))
  rw [parsed, List.map_ofFn] at run
  refine run.mono ((Nat.pow_le_pow_left ?_ d).trans_eq (pow_mul n 2 d).symm)
  have : 4 ≤ n := by omega
  simp [bits]
  nlinarith

end TwoSource
