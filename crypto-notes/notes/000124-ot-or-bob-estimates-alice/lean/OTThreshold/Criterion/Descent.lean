import OTThreshold.Criterion.Loops

/-! # Improving an estimate until no test finds its error (Steps 2 and 3 of Theorem 11.1)

Whenever a test `T` is correlated with the error `Y - s` of an estimate `s`, a small multiple of `T` is added to `s`. The
mean-square error drops, and it cannot drop often. So after a random number of updates, no test finds much of the error. One
of the tests is `s` itself, and then Pythagoras says that `E[s²]` is about what `s` gains as an estimate of `Y`.

The paper measures each test's correlation with the error by sampling, and then updates. Here every update rests on a single
sample, as in stochastic gradient descent, so that the whole analysis is in expectation. Tests and estimates are randomized,
which saves fixing their coins. -/

noncomputable section
namespace OTThreshold.Criterion
open Complexity

variable {V D : Type}

/-- The imaginary source: keep the view, and draw the bit afresh from `σ`. -/
def relabel (ν : Law (V × F2)) (σ : V → Law F2) : Law (V × F2) := ν.bind fun p => (σ p.1).map fun y => (p.1, y)

/-- The paper's `R(s, T)`, where `s` is the mean of `σ`. -/
def residual (ν : Law (V × F2)) (σ T : V → Law F2) : ℝ :=
  ν.ex fun p => (bitSign p.2 - (σ p.1).ex bitSign) * (T p.1).ex bitSign

/-- In the imaginary source, even an unlimited party knows only `s`. -/
theorem adv₂_relabel (ν : Law (V × F2)) (σ : V → Law F2) : adv₂ (relabel ν σ) = ν.ex fun p => (σ p.1).ex bitSign ^ 2 := by
  have mean : IsCondMean (relabel ν σ) fun v => (σ v).ex bitSign := fun f => by simp [relabel, Law.ex_mul_const]
  rw [mean.adv₂_eq]
  simp [relabel]

/-! ## Estimates on a grid -/

/-- The points of `[-1, 1]` at intervals of `2 / 2 ^ k`, counted from the top. -/
abbrev Point (k : ℕ) := Fin (2 ^ k + 1)

def value (k : ℕ) (i : Point k) : ℝ := 1 - 2 * (i.val / 2 ^ k)

/-- A random sign with mean `value k i`. -/
def sign (k : ℕ) (i : Point k) : Law F2 := bernoulliBit (i.val / 2 ^ k)

theorem ex_sign (k : ℕ) (i : Point k) : (sign k i).ex bitSign = value k i := by
  rw [sign, ex_bernoulliBit (by positivity) ((div_le_one (by positivity)).2 (mod_cast Nat.le_of_lt_succ i.2)), value,
    bitSign_zero, bitSign_one]
  ring

theorem abs_value_le (k : ℕ) (i : Point k) : |value k i| ≤ 1 :=
  ex_sign k i ▸ Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le

/-- One step toward the sign of `b`, without leaving `[-1, 1]`. -/
def nudge (k : ℕ) (b : F2) (i : Point k) : Point k :=
  ⟨if b = 0 then i.val - 1 else min (i.val + 1) (2 ^ k), by have := i.2; split_ifs <;> omega⟩

/-- The step is taken, unless the estimate is at that end already. -/
theorem value_nudge (k : ℕ) (b : F2) (i : Point k) : value k (nudge k b i) = value k i + 2 / 2 ^ k * bitSign b ∨
    value k (nudge k b i) = bitSign b ∧ value k i = bitSign b := by
  rcases F2.eq_zero_or_one b with rfl | rfl
  · rcases h : i.val with _ | j
    · exact .inr (by simp [value, nudge, h])
    · exact .inl (by simp [value, nudge, h]; ring)
  · rcases (Nat.le_of_lt_succ i.2).eq_or_lt with h | h
    · exact .inr (by norm_num [value, nudge, h])
    · exact .inl (by simp [value, nudge, min_eq_left (Nat.succ_le_of_lt h)]; ring)

/-- Clipping does not increase the error. -/
theorem sq_sub_nudge_le (k : ℕ) (y b : F2) (i : Point k) : (bitSign y - value k (nudge k b i)) ^ 2 ≤
    (bitSign y - value k i) ^ 2 - 2 * (2 / 2 ^ k) * ((bitSign y - value k i) * bitSign b) + (2 / 2 ^ k) ^ 2 := by
  have pos : (0 : ℝ) < 2 / 2 ^ k := by positivity
  rcases value_nudge k b i with moved | ⟨after, before⟩
  · exact le_of_eq (by rw [moved]; linear_combination (2 / 2 ^ k) ^ 2 * bitSign_sq b)
  · have outward : (bitSign y - bitSign b) * bitSign b ≤ 0 := by
      linarith [sq_nonneg (bitSign y - bitSign b), bitSign_sq y, bitSign_sq b]
    rw [after, before]
    linarith [mul_nonpos_of_nonneg_of_nonpos pos.le outward, pow_pos pos 2]

/-! ## The algorithm -/

/-- Real samples, and tests whose descriptions are drawn in view of the current imitation of the bit. -/
structure Problem (V D : Type) where
  real : Law (V × F2)
  draw : (V → Law F2) → Law D
  test : D → V → Law F2

/-- An update is a test and a direction. The first bit says whether the test is a given one or the estimate itself. -/
abbrev Update (D : Type) := (F2 × D) × F2

namespace Problem
variable (P : Problem V D) (k : ℕ) (h : List (Update D))

/-- How well a random test tells the imitation `σ` from the real bit. -/
def misfit (σ : V → Law F2) : ℝ := (P.draw σ).ex fun d => |residual P.real σ (P.test d)|

/-- The answer of the test `d` on the view `v`, where the estimate so far is `i`. -/
def answer (d : F2 × D) (v : V) (i : Point k) : Law F2 := if d.1 = 0 then sign k i else P.test d.2 v

/-- An estimate is given by the list `h` of its updates, and is evaluated by applying them in order. -/
def estimate (v : V) : Law (Point k) :=
  chain (fun u i => (P.answer k u.1 v i).map fun b => nudge k (u.2 + b) i) ⟨0, Nat.succ_pos _⟩ h

/-- A bit whose sign has the estimate as its mean. -/
def imitation (v : V) : Law F2 := (P.estimate k h v).bind (sign k)

def tests : Law (F2 × D) := (unif F2).prod (P.draw (P.imitation k h))

/-- Guess the bit of a fresh sample. After a wrong guess take the direction that helps there, and otherwise a random one. -/
def direction (d : F2 × D) : Law F2 :=
  P.real.bind fun p => (P.estimate k h p.1).bind fun i => (P.answer k d p.1 i).bind fun b =>
    (sign k i).bind fun guess => (unif F2).map fun w => (if guess = p.2 then w else p.2) + b

def update : Law (Update D) := (P.tests k h).bind fun d => (P.direction k h d).map fun b => (d, b)

/-- The estimate after a uniform number of updates below `4 ^ k`. -/
def trained : Law (List (Update D)) := (randomIndex (2 * k)).bind (grow (P.update k))

/-! ## The analysis -/

/-- The mean-square error. -/
def loss : ℝ := P.real.ex fun p => (P.estimate k h p.1).ex fun i => (bitSign p.2 - value k i) ^ 2

/-- The mean-square advantage of the trained estimate, which is the paper's `G`. -/
def gain : ℝ := 1 - (P.trained k).ex (P.loss k)

/-- The correlation of a test with the error. -/
def slope (d : F2 × D) : ℝ :=
  P.real.ex fun p => (P.estimate k h p.1).ex fun i => (bitSign p.2 - value k i) * (P.answer k d p.1 i).ex bitSign

theorem loss_nonneg : 0 ≤ P.loss k h := Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _

theorem loss_le : P.loss k h ≤ 4 := Law.ex_le_const _ fun p => Law.ex_le_const _ fun i => by
  linarith [sq_nonneg (bitSign p.2 + value k i), bitSign_sq p.2, (sq_le_one_iff_abs_le_one _).2 (abs_value_le k i)]

/-- On average, the direction is the right one. -/
theorem ex_direction (d : F2 × D) : (P.direction k h d).ex bitSign = P.slope k h d / 2 := by
  have miss (y guess b : F2) : ((unif F2).ex fun w => bitSign ((if guess = y then w else y) + b)) =
      (bitSign y - bitSign guess) * bitSign b / 2 := by
    rcases F2.eq_zero_or_one y with rfl | rfl <;> rcases F2.eq_zero_or_one guess with rfl | rfl <;>
      simp [ex_unif_F2, bitSign_add] <;> ring
  simp only [direction, slope, Law.ex_bind, Law.ex_map, miss, Law.ex_div_const, Law.ex_mul_const, Law.ex_const_mul,
    Law.ex_sub, Law.ex_const, ex_sign]

theorem loss_concat_le (u : Update D) :
    P.loss k (h ++ [u]) ≤ P.loss k h - 2 * (2 / 2 ^ k) * (bitSign u.2 * P.slope k h u.1) + (2 / 2 ^ k) ^ 2 := by
  have last (v : V) : P.estimate k (h ++ [u]) v = (P.estimate k h v).bind _ := chain_concat ..
  have each := P.real.ex_mono fun p => (P.estimate k h p.1).ex_mono fun i => (P.answer k u.1 p.1 i).ex_mono fun b =>
    sq_sub_nudge_le k p.2 (u.2 + b) i
  simpa only [loss, slope, last, bitSign_add, mul_left_comm (_ - _) (bitSign u.2), Law.ex_bind, Law.ex_map, Law.ex_add,
    Law.ex_sub, Law.ex_const, Law.ex_const_mul] using each

/-- An update lowers the loss by the mean square of the slopes, times the step, less the square of the step. -/
theorem ex_loss_update_le : ((P.update k h).ex fun u => P.loss k (h ++ [u])) ≤
    P.loss k h - 2 / 2 ^ k * ((P.tests k h).ex fun d => P.slope k h d ^ 2) + (2 / 2 ^ k) ^ 2 := by
  have drift : ((P.update k h).ex fun u => bitSign u.2 * P.slope k h u.1) =
      (P.tests k h).ex fun d => P.slope k h d ^ 2 / 2 := by
    simp only [update, Law.ex_bind, Law.ex_map, Law.ex_mul_const, ex_direction]
    exact Law.ex_congr _ fun d => by ring
  refine (Law.ex_mono _ (P.loss_concat_le k h)).trans_eq ?_
  simp only [Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, drift, Law.ex_div_const]
  ring

/-- The loss can fall by `4` in all, so at a random time the slopes are small. -/
theorem ex_slope_sq_le : ((P.trained k).ex fun h => (P.tests k h).ex fun d => P.slope k h d ^ 2) ≤ 4 / 2 ^ k := by
  let L (n : ℕ) := (grow (P.update k) n).ex (P.loss k)
  have first : L 0 ≤ 4 := P.loss_le k []
  have last : 0 ≤ L (2 ^ (2 * k)) := Law.ex_nonneg _ _ (P.loss_nonneg k)
  have slow : -(2 / 2 ^ k) ^ 2 ≤
      ((P.trained k).ex fun h => (P.update k h).ex fun u => P.loss k (h ++ [u])) - (P.trained k).ex (P.loss k) :=
    calc -(2 / 2 ^ k : ℝ) ^ 2 = (0 - 4) / 2 ^ (2 * k) := by ring
      _ ≤ (L (2 ^ (2 * k)) - L 0) / 2 ^ (2 * k) := by gcongr
      _ = _ := by
        rw [← ex_randomIndex_step]
        simp only [L, trained, grow, Law.ex_sub, Law.ex_bind, Law.ex_map]
  have drop := (P.trained k).ex_mono (P.ex_loss_update_le k)
  simp only [Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul] at drop
  exact le_of_mul_le_mul_left (by linear_combination slow + drop) (by positivity : (0 : ℝ) < 2 / 2 ^ k)

/-- Pythagoras: `E[s²] = G(s) - 2 R(s, s)`. -/
theorem adv₂_imitation_le (d : D) : adv₂ (relabel P.real (P.imitation k h)) ≤ 1 - P.loss k h - 2 * P.slope k h (0, d) :=
  calc _ = P.real.ex fun p => (P.estimate k h p.1).ex (value k) ^ 2 := by simp [adv₂_relabel, imitation, ex_sign]
    _ ≤ P.real.ex fun p => (P.estimate k h p.1).ex fun i =>
        1 - (bitSign p.2 - value k i) ^ 2 - 2 * ((bitSign p.2 - value k i) * value k i) :=
      Law.ex_mono _ fun p => (Law.ex_sq_le _ _).trans_eq (Law.ex_congr _ fun i => by linear_combination bitSign_sq p.2)
    _ = _ := by simp only [loss, slope, answer, ite_true, ex_sign, Law.ex_sub, Law.ex_const, Law.ex_const_mul]

theorem residual_imitation (d : D) : residual P.real (P.imitation k h) (P.test d) = P.slope k h (1, d) := by
  simp [residual, imitation, slope, answer, ex_sign, Law.ex_mul_const, Law.ex_sub]

/-- **Some imitation passes the tests, and gives away no more than the trained estimate knows.** -/
theorem exists_imitation {q : ℝ} (hq : 2 ≤ q) (fine : 16 * q ^ 4 ≤ 2 ^ k) :
    ∃ σ : V → Law F2, adv₂ (relabel P.real σ) + q * P.misfit σ ≤ P.gain k + 1 / q := by
  have pos : 0 < q := by linarith
  let steepness (h : List (Update D)) := (P.tests k h).ex fun d => |P.slope k h d|
  have flat : (P.trained k).ex steepness ≤ 1 / (2 * q ^ 2) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
    calc _ ≤ (P.trained k).ex fun h => (P.tests k h).ex fun d => |P.slope k h d| ^ 2 :=
          (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun h => Law.ex_sq_le _ _)
      _ ≤ 4 / 2 ^ k := by simpa only [sq_abs] using P.ex_slope_sq_le k
      _ ≤ 4 / (16 * q ^ 4) := by gcongr
      _ = _ := by ring
  obtain ⟨h, typical⟩ := (P.trained k).exists_le_ex fun h => 1 - P.loss k h + 2 * q * steepness h
  refine ⟨P.imitation k h, le_trans ?_ (typical.trans ?_)⟩
  · have each (d : D) : adv₂ (relabel P.real (P.imitation k h)) ≤ 1 - P.loss k h + q * |P.slope k h (0, d)| := by
      linarith [P.adv₂_imitation_le k h d, neg_abs_le (P.slope k h (0, d)),
        mul_le_mul_of_nonneg_right hq (abs_nonneg (P.slope k h (0, d)))]
    have mean := (P.draw (P.imitation k h)).const_le_ex each
    simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul] at mean
    simp only [misfit, steepness, tests, Law.ex_prod, ex_unif_F2, residual_imitation]
    linarith
  · simp only [gain, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, add_le_add_iff_left]
    exact (mul_le_mul_of_nonneg_left flat (by positivity)).trans_eq (by field_simp)

end Problem
end OTThreshold.Criterion
