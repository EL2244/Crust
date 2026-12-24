import FourierGrowth.Generators.Multilinear
/-!
# The polarizing random walk

The walk of Chattopadhyay, Hatami, Hosseini and Lovett starts at the centre of the solid cube. In each step a fresh
pseudorandom string tells every coordinate whether to move up or down, by the fraction `p` of its distance from the
boundary. At the end we round to the nearest corner. Three things have to be shown:

1. a function of small Fourier growth hardly notices a step (`abs_ex_step_sub_le`);
2. the walk approaches the boundary exponentially fast (`walk_polarizes`);
3. near a corner, rounding changes little (`abs_nearestCorner_sub_le`).

They are put together in `walk_fools`.
-/
noncomputable section
namespace FourierGrowth.Generators
open Finset

variable {ι : Type} {p : ℝ} {k : ℕ} {X : Law (ι → Bool)}

/-- One step of one coordinate. -/
def step (p t : ℝ) (down : Bool) : ℝ := t + p * (1 - |t|) * bitSign down

/-- The point that is reached from `y` when the steps are guided by the strings `guide 0`, `guide 1`, ... -/
def walk {T : ℕ} (p : ℝ) (y : ι → ℝ) (guide : Fin T → ι → Bool) (i : ι) : ℝ :=
  (List.ofFn fun t => guide t i).foldl (step p) (y i)

/-- The signs of the coordinates, as bits. -/
def nearestCorner (y : ι → ℝ) (i : ι) : Bool := y i < 0

/-- What is asked of the string that guides a step: each bit is uniform, and each parity of at most `k` bits has bias at
most 2^(-k). -/
structure FoolsShortParities (k : ℕ) (X : Law (ι → Bool)) : Prop where
  uniform_bit : ∀ i (φ : Bool → ℝ), (X.ex fun x => φ (x i)) = (φ false + φ true) / 2
  bias_le : ∀ S : Finset ι, S.Nonempty → S.card ≤ k → |X.ex (Cube.chi S)| ≤ 1 / 2 ^ k

/-- The walk stays in the cube. -/
theorem abs_step_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ} (ht : |t| ≤ 1) (down : Bool) : |step p t down| ≤ 1 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_bitSign, mul_one, abs_of_nonneg (mul_nonneg hp (sub_nonneg.2 ht))]
  linarith [mul_le_of_le_one_left (sub_nonneg.2 ht) hp1]

@[simp] theorem walk_zero (y : ι → ℝ) (guide : Fin 0 → ι → Bool) : walk p y guide = y := by
  ext; simp [walk]

/-- A walk is its first step followed by a shorter walk. -/
theorem ex_walk_succ (T : ℕ) (y : ι → ℝ) (G : (ι → ℝ) → ℝ) :
    ((X.iid (Fin (T + 1))).ex fun guide => G (walk p y guide)) =
      X.ex fun x => (X.iid (Fin T)).ex fun guide => G (walk p (fun i => step p (y i) (x i)) guide) := by
  rw [Law.iid, Law.pi_finCons]
  refine Law.ex_congr X fun x => Law.ex_congr (X.iid (Fin T)) fun guide => congrArg G (funext fun i => ?_)
  simp [walk, List.ofFn_succ]

/-! ## The walk approaches the boundary -/

/-- The square root of the distance from the boundary is strictly concave, so a step shrinks it on average. -/
theorem step_polarizes (hp : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    (√(1 - |step p t false|) + √(1 - |step p t true|)) / 2 ≤ (1 - p ^ 2 / 8) * √(1 - |t|) := by
  have sq_le : p ^ 2 ≤ 1 := pow_le_one₀ hp hp1
  have concave : √(1 + p) + √(1 - p) ≤ 2 * (1 - p ^ 2 / 8) := by
    have product : √(1 + p) * √(1 - p) ≤ 1 - p ^ 2 / 2 := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg (p ^ 2)]⟩
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    linarith [sq_nonneg (p ^ 2)]
  have outward (down : Bool) :
      √(1 - |step p t down|) ≤ √(1 - p * (bitSign down * bitSign (decide (t < 0)))) * √(1 - |t|) := by
    rw [← Real.sqrt_mul' _ (sub_nonneg.2 ht)]
    refine Real.sqrt_le_sqrt ?_
    have up := le_abs_self (step p t down)
    have low := neg_le_abs (step p t down)
    have eq : step p t down = t + p * (1 - |t|) * bitSign down := rfl
    by_cases h : t < 0
    · rw [decide_eq_true h, bitSign_true]; linarith [abs_of_neg h]
    · rw [decide_eq_false h, bitSign_false]; linarith [abs_of_nonneg (not_lt.1 h)]
  have sum := add_le_add (outward false) (outward true)
  have := mul_le_mul_of_nonneg_right concave (Real.sqrt_nonneg (1 - |t|))
  generalize decide (t < 0) = negative at sum
  cases negative <;>
    simp only [bitSign_true, bitSign_false, mul_one, mul_neg, neg_neg, sub_neg_eq_add] at sum <;> linarith

/-- **The walk polarizes**: each coordinate approaches ±1 exponentially fast. -/
theorem walk_polarizes (hX : FoolsShortParities k X) (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ι) (T : ℕ) {y : ι → ℝ}
    (hy : |y i| ≤ 1) :
    ((X.iid (Fin T)).ex fun guide => 1 - |walk p y guide i|) ≤ (1 - p ^ 2 / 8) ^ T * √(1 - |y i|) := by
  induction T generalizing y with
  | zero =>
    simp only [walk_zero, Law.ex_const, pow_zero, one_mul]
    exact Real.le_sqrt_of_sq_le (by linarith [mul_nonneg (abs_nonneg (y i)) (sub_nonneg.2 hy)])
  | succ T ih =>
    have rate : 0 ≤ (1 - p ^ 2 / 8) ^ T := pow_nonneg (by linarith [pow_le_one₀ (n := 2) hp hp1]) T
    rw [ex_walk_succ T y fun z => 1 - |z i|]
    calc _ ≤ X.ex fun x => (1 - p ^ 2 / 8) ^ T * √(1 - |step p (y i) (x i)|) :=
          Law.ex_mono _ fun x => ih (abs_step_le hp hp1 hy _)
      _ ≤ _ := by
          rw [Law.ex_const_mul, hX.uniform_bit i fun down => √(1 - |step p (y i) down|), pow_succ _ T, mul_assoc]
          exact mul_le_mul_of_nonneg_left (step_polarizes hp hp1 hy) rate

variable [Fintype ι] {f : (ι → Bool) → Bool} {b : ℝ} {y : ι → ℝ}

/-! ## Rounding -/

/-- **Rounding** changes the value by at most the total distance from the boundary. Indeed, the value is the mean at a
random corner, which is likely to be the nearest one. -/
theorem abs_nearestCorner_sub_le (f : (ι → Bool) → Bool) (hy : ∀ i, |y i| ≤ 1) :
    |plusMinus f (nearestCorner y) - multilinear (plusMinus f) y| ≤ ∑ i, (1 - |y i|) := by
  let differs (i : ι) (c : Bool) : ℝ := if c = nearestCorner y i then 0 else 2
  have nonneg (i c) : 0 ≤ differs i c := by simp only [differs]; split_ifs <;> norm_num
  have pointwise (x) : |plusMinus f (nearestCorner y) - plusMinus f x| ≤ ∑ i, differs i (x i) := by
    by_cases h : x = nearestCorner y
    · rw [← h, sub_self, abs_zero]
      exact sum_nonneg fun i _ => nonneg _ _
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      refine (abs_sub _ _).trans (le_trans ?_ (single_le_sum (fun i _ => nonneg i (x i)) (mem_univ i)))
      simp only [plusMinus, abs_bitSign, differs, ite_eq_right hi]
      norm_num
  have mean (i) : (biasedBit (y i)).ex (differs i) = 1 - |y i| := by
    rw [ex_biasedBit (hy i)]
    by_cases h : y i < 0
    · simp [differs, nearestCorner, h, abs_of_neg h]
    · simp [differs, nearestCorner, h, abs_of_nonneg (not_lt.1 h)]
  have := (randomCorner y).abs_ex_sub_le pointwise
  rwa [Law.ex_const, ex_randomCorner _ hy, randomCorner, Law.ex_pi_sum _ _ differs,
    sum_congr rfl fun i _ => mean i] at this

/-! ## A step is hardly noticed -/

/-- Every restriction of `f` has L_{1,j} ≤ b^j at every level `j`. -/
def HasGrowth (f : (ι → Bool) → Bool) (b : ℝ) : Prop :=
  ∀ fixed j, Cube.levelL1 (plusMinus (restrict f fixed)) j ≤ b ^ j

theorem HasGrowth.mono {b' : ℝ} (h : HasGrowth f b) (hb : 0 ≤ b) (le : b ≤ b') : HasGrowth f b' :=
  fun fixed j => (h fixed j).trans (pow_le_pow_left₀ hb le j)

omit [Fintype ι] in
/-- One bound for all parities, which is trivial for the long ones. -/
theorem FoolsShortParities.abs_ex_chi_sub_le [DecidableEq ι] (hX : FoolsShortParities k X) (S : Finset ι) :
    |X.ex (Cube.chi S) - if S = ∅ then 1 else 0| ≤ 2 ^ S.card / 2 ^ k := by
  split_ifs with empty
  · simp [empty, funext (Cube.chi_empty (ι := ι) (B := Bool))]
  rw [sub_zero]
  rcases le_total S.card k with short | long
  · exact (hX.bias_le S (nonempty_iff_ne_empty.2 empty) short).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ one_le_two) (by positivity))
  · exact (X.abs_ex_le_const fun x => (Cube.abs_chi S x).le).trans
      ((one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two long))

/-- **One step hardly changes the mean.** In Taylor's formula, level `j` contributes at most (pb)^j times the bias of
the parities of `j` bits. -/
theorem abs_ex_step_sub_le (hX : FoolsShortParities k X) (growth : HasGrowth f b) (hp : 0 ≤ p) (hpb : p * b = 1 / 4)
    (hy : ∀ i, |y i| ≤ 1) :
    |(X.ex fun x => multilinear (plusMinus f) fun i => step p (y i) (x i)) - multilinear (plusMinus f) y| ≤
      2 / 2 ^ k := by
  classical
  let c (S : Finset ι) := taylorCoeff (plusMinus f) y S * ∏ i ∈ S, (1 - |y i|)
  let term (S : Finset ι) := c S * (p ^ S.card * (X.ex (Cube.chi S) - if S = ∅ then 1 else 0))
  have taylor : (X.ex fun x => multilinear (plusMinus f) fun i => step p (y i) (x i)) - multilinear (plusMinus f) y =
      ∑ S, term S := by
    simp only [term, mul_sub _ (X.ex _), mul_sub (c _), sum_sub_distrib]
    congr 1
    · simp only [step, multilinear_add, Law.ex_sum]
      refine sum_congr rfl fun S _ => ?_
      simp only [← Law.ex_const_mul]
      exact Law.ex_congr _ fun x => by simp only [c, Cube.chi, prod_mul_distrib, prod_const]; ring
    · simp [c, taylorCoeff, multilinear]
  have level (j : ℕ) : ∑ S ∈ univ.powersetCard j, |term S| ≤ (1 / 2) ^ j / 2 ^ k :=
    calc _ ≤ ∑ S ∈ univ.powersetCard j,
          (|taylorCoeff (plusMinus f) y S| * ∏ i ∈ S, (1 - |y i|)) * (p ^ j * (2 ^ j / 2 ^ k)) := by
          refine sum_le_sum fun S hS => ?_
          have inside : 0 ≤ ∏ i ∈ S, (1 - |y i|) := prod_nonneg fun i _ => sub_nonneg.2 (hy i)
          simp only [term, c, abs_mul, abs_pow, abs_of_nonneg hp, abs_of_nonneg inside, ← (mem_powersetCard.1 hS).2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hX.abs_ex_chi_sub_le S) (pow_nonneg hp _))
            (mul_nonneg (abs_nonneg _) inside)
      _ ≤ b ^ j * (p ^ j * (2 ^ j / 2 ^ k)) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_abs_taylorCoeff_le (growth · j) hy) (by positivity)
      _ = (p * b * 2) ^ j / 2 ^ k := by rw [mul_pow, mul_pow]; ring
      _ = _ := by rw [hpb]; norm_num
  calc _ ≤ ∑ S, |term S| := taylor ▸ abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (Fintype.card ι + 1), (1 / 2 : ℝ) ^ j / 2 ^ k := by
        rw [← Cube.sum_levels]; exact sum_le_sum fun j _ => level j
    _ ≤ _ := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (sum_geometric_two_le _) (by positivity)

/-- The errors of the steps add up. -/
theorem abs_ex_walk_sub_le (hX : FoolsShortParities k X) (growth : HasGrowth f b) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hpb : p * b = 1 / 4) (T : ℕ) (hy : ∀ i, |y i| ≤ 1) :
    |((X.iid (Fin T)).ex fun guide => multilinear (plusMinus f) (walk p y guide)) - multilinear (plusMinus f) y| ≤
      T * (2 / 2 ^ k) := by
  induction T generalizing y with
  | zero => simp
  | succ T ih =>
    rw [ex_walk_succ, Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le _ _ _).trans <| add_le_add
      (X.abs_ex_sub_le_const fun x => ih fun i => abs_step_le hp hp1 (hy i) (x i))
      (abs_ex_step_sub_le hX growth hp hpb hy)

/-! ## Conclusion -/

/-- **The corner at which the walk ends fools `f`**, if the steps have the size p = 1/(4b). -/
theorem walk_fools (hX : FoolsShortParities k X) (growth : HasGrowth f b) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hpb : p * b = 1 / 4) (T : ℕ) :
    Fools ((X.iid (Fin T)).map fun guide => nearestCorner (walk p 0 guide)) f
      (T / 2 ^ k + Fintype.card ι * (1 - p ^ 2 / 8) ^ T / 2) := by
  have centre (i : ι) : |(0 : ι → ℝ) i| ≤ 1 := by simp
  have inside (guide : Fin T → ι → Bool) (i : ι) : |walk p 0 guide i| ≤ 1 :=
    List.foldlRecOn (motive := (|·| ≤ 1)) _ _ (centre i) fun _ ht down _ => abs_step_le hp hp1 ht down
  have walking := abs_ex_walk_sub_le hX growth hp hp1 hpb T centre
  have rounding := (X.iid (Fin T)).abs_ex_sub_le fun guide => abs_nearestCorner_sub_le f (inside guide)
  have polarized : ((X.iid (Fin T)).ex fun guide => ∑ i, (1 - |walk p 0 guide i|)) ≤
      Fintype.card ι * (1 - p ^ 2 / 8) ^ T := by
    rw [Law.ex_sum]
    exact (sum_le_sum fun i _ => walk_polarizes hX hp hp1 i T (centre i)).trans (by simp)
  have halve (μ : Law (ι → Bool)) : μ.ex (zeroOne f) = (1 - μ.ex (plusMinus f)) / 2 := by
    rw [← μ.ex_const 1, ← Law.ex_sub, ← Law.ex_div_const]
    exact μ.ex_congr fun x => by cases h : f x <;> norm_num [zeroOne, plusMinus, h]
  rw [multilinear_zero, abs_le] at walking
  rw [abs_le] at rounding
  have : (T : ℝ) * (2 / 2 ^ k) = 2 * (T / 2 ^ k) := by ring
  rw [Fools, halve, halve, Law.ex_map, abs_le]
  constructor <;> linarith [walking.1, walking.2, rounding.1, rounding.2]

end FourierGrowth.Generators
