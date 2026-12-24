import Shared.Probability.Fourier.Bias
import Shared.Complexity.Math.F2

/-!
# From a rare success on average to a rare success for almost every error

Add noise of the same rate to an error `b`, and erase a constant fraction of the positions. Then no set of errors can avoid an
event about the result: both happen together with a probability that is at least a fixed power of the product of their
probabilities. The power does not depend on the error rate. An inequality of this shape passes from one position to many, so it
replaces the coupling and Freedman's inequality in the paper's Lemma 20.6.
-/

noncomputable section
namespace OneHardCode.WorstCase
open Complexity

variable {Ω A B : Type} {q : ℕ} {α σ : ℝ}

/-- The reverse hypercontractive inequality for the random variables `a` and `b`. -/
def CannotAvoid (q : ℕ) (κ : Law Ω) (a : Ω → A) (b : Ω → B) : Prop :=
  ∀ (f : A → ℝ) (g : B → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    ((κ.ex fun ω => f (a ω)) * κ.ex fun ω => g (b ω)) ^ q ≤ κ.ex fun ω => (f (a ω) * g (b ω)) ^ q

/-- It passes to independent copies, with the same power. -/
theorem CannotAvoid.iid {κ : Law Ω} {a : Ω → A} {b : Ω → B} (h : CannotAvoid q κ a b) (n : ℕ) :
    CannotAvoid q (κ.iid (Fin n)) (a ∘ ·) (b ∘ ·) := by
  induction n with
  | zero => intro f g _ _; simp only [Law.iid, Law.pi_of_isEmpty _ (Fin.elim0 : Fin 0 → Ω), Law.ex_pure, le_rfl]
  | succ n ih =>
    intro f g hf hg
    rw [Law.iid, Law.pi_finCons]
    simp only [Law.ex_bind, Law.ex_map, Fin.comp_cons]
    exact (h (fun x => (κ.iid (Fin n)).ex fun ω => f (Fin.cons x (a ∘ ω)))
      (fun y => (κ.iid (Fin n)).ex fun ω => g (Fin.cons y (b ∘ ω)))
      (fun _ => Law.ex_nonneg _ _ fun _ => hf _) fun _ => Law.ex_nonneg _ _ fun _ => hg _).trans
      (κ.ex_mono fun ω => ih (fun x => f (Fin.cons (a ω) x)) (fun y => g (Fin.cons (b ω) y)) (fun _ => hf _) fun _ => hg _)

/-! ## One position -/

/-- A high power lies above its tangent at 1 by at least a multiple of this. The gain is much larger on the right. -/
def gain (L z : ℝ) : ℝ := z ^ 2 + (4 * L * max z 0) ^ 2

theorem gain_nonneg (L z : ℝ) : 0 ≤ gain L z := by unfold gain; positivity

theorem exists_power (L : ℝ) : ∃ q > 0, ∀ z : ℝ, 0 ≤ 1 + z → 1 + (q : ℕ) * (z + gain L z / 2) ≤ (1 + z) ^ q := by
  obtain ⟨k, hk⟩ := exists_nat_ge (32 * L ^ 2)
  refine ⟨k + 2, by omega, fun z hz => ?_⟩
  have cube : max z 0 ^ 2 ≤ z ^ 2 * (1 + z) ∧ 0 ≤ max z 0 ^ 2 * z := by
    rcases le_total z 0 with h | h
    · rw [max_eq_right h]; exact ⟨le_of_eq_of_le (by simp) (mul_nonneg (sq_nonneg z) hz), by simp⟩
    · rw [max_eq_left h]; exact ⟨le_mul_of_one_le_right (sq_nonneg z) (by linarith), by positivity⟩
  have binomial (k : ℕ) : 1 + (k + 2) * z + (k + 1) * z ^ 2 + k * (k + 2) / 4 * max z 0 ^ 2 ≤ (1 + z) ^ (k + 2) := by
    induction k with
    | zero => push_cast; linarith
    | succ k ih =>
      rw [pow_succ _ (k + 2)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hz)
      push_cast
      linarith [mul_le_mul_of_nonneg_left cube.1 (by positivity : (0 : ℝ) ≤ k + 1),
        mul_nonneg (by positivity : (0 : ℝ) ≤ k * (k + 2)) cube.2, (by positivity : 0 ≤ (2 * k + 1) * max z 0 ^ 2)]
  refine le_trans ?_ (binomial k)
  rw [gain]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (k + 2) * max z 0 ^ 2), (by positivity : 0 ≤ k * z ^ 2)]

/-- The gains outweigh a negative covariance. The values `f₀`, `f₁` belong to the error, and `g₀`, `g₁`, `e` to the symbols 0, 1
and the erasure. -/
theorem covariance_le_gain {L f₀ f₁ g₀ g₁ e : ℝ} (hL : 2 ≤ L) (α0 : 0 ≤ α) (small : α * (16 * L ^ 2) ≤ 1)
    (h₀ : 0 ≤ f₀ * g₀) (h₁ : 0 ≤ f₁ * g₁) : 2 * α * L * ((f₁ - f₀) * (g₀ - g₁)) ≤
      gain L (f₀ * e - 1) + gain L (f₀ * g₀ - 1) + α * (gain L (f₁ * e - 1) + gain L (f₀ * g₁ - 1)) +
        α ^ 2 * gain L (f₁ * g₀ - 1) := by
  have L0 : 0 ≤ L := by linarith
  have αL : α * L ≤ 1 / 32 := by linarith [mul_le_mul_of_nonneg_left hL (mul_nonneg α0 L0)]
  have α1 : α ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hL α0]
  have square (z) : z ^ 2 ≤ gain L z := le_add_of_nonneg_right (sq_nonneg _)
  have right (z : ℝ) {t : ℝ} (c : ℝ) (h : 0 ≤ c * t) : 8 * L * z * (c * t) ≤ c ^ 2 * gain L z + t ^ 2 := by
    rw [gain]
    linarith [sq_nonneg (c * (4 * L * max z 0) - t), sq_nonneg (c * z),
      mul_le_mul_of_nonneg_right (le_max_left z 0) (mul_nonneg L0 h)]
  have product : (f₁ - f₀) * (g₀ - g₁) * (1 + (f₀ * e - 1)) =
      ((f₁ * e - 1) - (f₀ * e - 1)) * ((f₀ * g₀ - 1) - (f₀ * g₁ - 1)) := by ring
  have sum : (f₁ - f₀) * (g₀ - g₁) ≤ 2 + (f₁ * g₀ - 1) + (f₀ * g₁ - 1) := by linarith
  generalize (f₁ - f₀) * (g₀ - g₁) = c at *
  generalize f₀ * e - 1 = u, f₀ * g₀ - 1 = v, f₁ * e - 1 = x, f₀ * g₁ - 1 = y, f₁ * g₀ - 1 = z at product sum ⊢
  have := gain_nonneg L
  rcases le_total c 0 with c0 | c0
  · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg α0 L0) c0, this u, this v,
      mul_nonneg α0 (add_nonneg (this x) (this y)), mul_nonneg (sq_nonneg α) (this z)]
  rcases le_total u (-1 / 2) with far | near
  · -- The value at an erasure is far below 1, which alone gains a constant.
    linarith [mul_le_mul_of_nonneg_left sum (mul_nonneg α0 L0), right z (t := 1 / 4) α (by positivity),
      right y (t := 1 / 4) α (by positivity), square u, sq_nonneg (u + 1 / 2), this v, mul_nonneg α0 (this x),
      mul_le_mul_of_nonneg_right α1 (mul_nonneg α0 (this y))]
  -- Otherwise the covariance is at most twice a product of differences between the deviations.
  have opposite : -(8 * L * x * y) ≤ gain L x + gain L y := by
    rcases le_total y 0 with hy | hy
    · linarith [right x (t := -y) 1 (by linarith), square y]
    rcases le_total x 0 with hx | hx
    · linarith [right y (t := -x) 1 (by linarith), square x]
    · linarith [this x, this y, (by positivity : 0 ≤ L * x * y)]
  have main : 2 * L * c ≤ gain L x + gain L y + 16 * L ^ 2 * (u ^ 2 + v ^ 2) := by
    linarith [congrArg (L * ·) product, mul_le_mul_of_nonneg_left near (mul_nonneg L0 c0), square x, square y,
      sq_nonneg (x - 4 * L * v), sq_nonneg (y - 4 * L * u), mul_nonneg L0 (sq_nonneg (u + v)),
      mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ L * (u ^ 2 + v ^ 2)), (by positivity : 0 ≤ L * (u ^ 2 + v ^ 2))]
  linarith [mul_le_mul_of_nonneg_left main α0, mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ u ^ 2 + v ^ 2),
    square u, square v, mul_nonneg (sq_nonneg α) (this z)]

/-- One position: the bit of the error, the bit of the added noise, and whether the position is erased. -/
def position (α σ : ℝ) : Law (F2 × F2 × Bool) := (bernoulliBit α).prod ((bernoulliBit α).prod (coin σ))

/-- What is left of it: an erasure, or the sum of the two bits. -/
def symbol (ω : F2 × F2 × Bool) : Bool × F2 := (ω.2.2, if ω.2.2 then 0 else ω.1 + ω.2.1)

/-- For a constant rate of erasures, one power serves for all small error rates. Scale the two means to a product of 1, and
compare the power with its tangent: the gains outweigh the covariance. -/
theorem one_position (σ0 : 0 < σ) (half : σ ≤ 1 / 2) :
    ∃ q > 0, ∃ α₀ > (0 : ℝ), ∀ α, 0 ≤ α → α ≤ α₀ → CannotAvoid q (position α σ) Prod.fst symbol := by
  obtain ⟨L, L0, hL⟩ : ∃ L, 0 < L ∧ L * σ = 4 := ⟨4 / σ, by positivity, by field_simp⟩
  have L8 : 8 ≤ L := by linarith [mul_le_mul_of_nonneg_left half L0.le]
  obtain ⟨q, pos, power⟩ := exists_power L
  refine ⟨q, pos, min (1 / 2) (1 / (16 * L ^ 2)), by positivity, fun α α0 small f g hf hg => ?_⟩
  obtain ⟨α1, small⟩ := le_min_iff.1 small
  have mean (φ : F2 → Bool × F2 → ℝ) : ((position α σ).ex fun ω => φ ω.1 (symbol ω)) =
      σ * ((1 - α) * φ 0 (true, 0) + α * φ 1 (true, 0)) +
        (1 - σ) * ((1 - α) ^ 2 * φ 0 (false, 0) + α * (1 - α) * (φ 0 (false, 1) + φ 1 (false, 1)) +
          α ^ 2 * φ 1 (false, 0)) := by
    simp only [position, symbol, Law.ex_prod, ex_bernoulliBit α0 (by linarith : α ≤ 1), ex_coin σ0.le (by linarith : σ ≤ 1),
      ite_true, Bool.false_eq_true, ite_false, F2.module_add_self, add_zero, zero_add]
    ring
  -- Scale the product of the means to 1.
  suffices normalized : ∀ (f : F2 → ℝ) (g : Bool × F2 → ℝ), (∀ x y, 0 ≤ f x * g y) →
      (((position α σ).ex fun ω => f ω.1) * (position α σ).ex fun ω => g (symbol ω)) = 1 →
        1 ≤ (position α σ).ex fun ω => (f ω.1 * g (symbol ω)) ^ q by
    rcases (mul_nonneg ((position α σ).ex_nonneg _ fun ω => hf ω.1)
      ((position α σ).ex_nonneg _ fun ω => hg (symbol ω))).eq_or_lt with zero | c0
    · rw [← zero, zero_pow pos.ne']
      exact Law.ex_nonneg _ _ fun _ => pow_nonneg (mul_nonneg (hf _) (hg _)) q
    have := normalized (f · / _) g (fun _ _ => mul_nonneg (div_nonneg (hf _) c0.le) (hg _))
      (by rw [Law.ex_div_const, div_mul_eq_mul_div, div_self c0.ne'])
    simpa only [div_mul_eq_mul_div, div_pow, Law.ex_div_const, one_le_div (pow_pos c0 q)] using this
  intro f g nonneg one
  -- Replace the power by its tangent plus the gain.
  refine le_trans ?_ (Law.ex_mono _ fun ω =>
    (power (f ω.1 * g (symbol ω) - 1) (by simpa using nonneg _ _)).trans_eq (by rw [add_sub_cancel]))
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_add, Law.ex_div_const]
  refine le_add_of_nonneg_right (mul_nonneg q.cast_nonneg ?_)
  -- The tangent contributes the covariance, which the gains outweigh.
  have covariance : ((position α σ).ex fun ω => f ω.1 * g (symbol ω) - 1) =
      -((1 - α) * (1 - σ) * (1 - 2 * α) * (α * ((f 1 - f 0) * (g (false, 0) - g (false, 1))))) := by
    rw [mean fun x _ => f x, mean fun _ y => g y] at one
    rw [mean fun x y => f x * g y - 1]
    linear_combination one
  have gains : 2 * (α * ((f 1 - f 0) * (g (false, 0) - g (false, 1)))) ≤
      (position α σ).ex fun ω => gain L (f ω.1 * g (symbol ω) - 1) := by
    have weight {w : ℝ} (h : 1 ≤ w) {c : ℝ} (c0 : 0 ≤ c) (x y) :=
      le_mul_of_one_le_left (mul_nonneg c0 (gain_nonneg L (f x * g y - 1))) h
    have kept {w v : ℝ} (v0 : 0 ≤ v) (h : v ≤ w) : v / 2 ≤ w * (1 - α) := by
      linarith [mul_le_mul_of_nonneg_left α1 (v0.trans h)]
    have a : 4 ≤ L * (1 - σ) := by linarith
    have b := kept (by norm_num) a
    refine le_of_mul_le_mul_left ?_ L0
    rw [mean fun x y => gain L (f x * g y - 1)]
    linarith [covariance_le_gain (e := g (true, 0)) (by linarith) α0 ((le_div_iff₀ (by positivity)).1 small)
        (nonneg 0 (false, 0)) (nonneg 1 (false, 1)),
      weight (le_trans (by norm_num) (kept (by norm_num) hL.ge)) zero_le_one 0 (true, 0),
      weight (le_trans (by norm_num) hL.ge) α0 1 (true, 0),
      weight (le_trans (by norm_num) (kept (by norm_num) b)) zero_le_one 0 (false, 0),
      weight (le_trans (by norm_num) b) α0 0 (false, 1),
      weight (le_trans (by norm_num) b) α0 1 (false, 1),
      weight (le_trans (by norm_num) a) (sq_nonneg α) 1 (false, 0),
      mul_nonneg α0 (gain_nonneg L (f 1 * g (false, 1) - 1))]
  have r0 : 0 ≤ (1 - α) * (1 - σ) * (1 - 2 * α) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have r1 : (1 - α) * (1 - σ) * (1 - 2 * α) ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ (by linarith) (by linarith) (by linarith)) (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left gains r0,
    mul_le_of_le_one_left ((position α σ).ex_nonneg _ fun ω => gain_nonneg L (f ω.1 * g (symbol ω) - 1)) r1]

/-! ## All positions

An experiment succeeds with probability `u A v` on the string `v`, if the positions `A` are erased. -/

variable {n : ℕ} {u : (Fin n → Bool) → (Fin n → F2) → ℝ}

/-- Its probability of success on the error `b`, with noise of rate `α` added and erasures at rate `σ`. -/
def chance (α σ : ℝ) (u : (Fin n → Bool) → (Fin n → F2) → ℝ) (b : Fin n → F2) : ℝ :=
  (bernoulliBits (Fin n) α).ex fun o => ((coin σ).iid (Fin n)).ex fun A => u A (b + o)

theorem ex_chance (α0 : 0 ≤ α) (α1 : α ≤ 1) : (bernoulliBits (Fin n) α).ex (chance α σ u) =
    ((coin σ).iid (Fin n)).ex fun A => (bernoulliBits (Fin n) (2 * α * (1 - α))).ex fun v => u A v := by
  rw [Law.ex_comm ((coin σ).iid (Fin n)), show 2 * α * (1 - α) = α * (1 - α) + (1 - α) * α by ring, bernoulli_add α0 α1 α0 α1]
  exact Law.ex_comm (bernoulliBits (Fin n) α) (bernoulliBits (Fin n) α) fun b o => ((coin σ).iid (Fin n)).ex fun A => u A (b + o)

theorem CannotAvoid.strings (avoid : CannotAvoid q (position α σ) Prod.fst symbol) {f : (Fin n → F2) → ℝ} (f0 : ∀ b, 0 ≤ f b)
    (u0 : ∀ A v, 0 ≤ u A v) (blind : ∀ A v, (u A fun i => if A i then 0 else v i) = u A v) :
    ((bernoulliBits (Fin n) α).ex f * (bernoulliBits (Fin n) α).ex (chance α σ u)) ^ q ≤
      (bernoulliBits (Fin n) α).ex fun b => chance α σ (fun A v => (f b * u A v) ^ q) b := by
  have joint (φ : (Fin n → F2) → (Fin n → Bool × F2) → ℝ) :
      (((position α σ).iid (Fin n)).ex fun ω => φ (Prod.fst ∘ ω) (symbol ∘ ω)) =
        (bernoulliBits (Fin n) α).ex fun b => chance α σ (fun A v => φ b fun i => (A i, if A i then 0 else v i)) b := by
    simp only [position, Law.iid, Law.pi_prod, Law.ex_map, Law.ex_prod]
    rfl
  let g (s : Fin n → Bool × F2) := u (fun i => (s i).1) fun i => (s i).2
  have key := avoid.iid n f g f0 fun _ => u0 _ _
  beta_reduce at key
  rw [joint fun b _ => f b, joint fun _ s => g s, joint fun b s => (f b * g s) ^ q] at key
  have constant (b) : chance α σ (fun _ _ => f b) b = f b := by simp only [chance, Law.ex_const]
  have same (A : Fin n → Bool) (v : Fin n → F2) : (g fun i => (A i, if A i then 0 else v i)) = u A v := blind A v
  simpa only [constant, same] using key

/-- **Lemma 20.6.** An experiment that ignores the erased bits, and succeeds with probability `x` on average over the error,
succeeds with probability `(x y) ^ q` for all but a fraction `y` of the errors. -/
theorem almost_every_error (avoid : CannotAvoid q (position α σ) Prod.fst symbol) (pos : 0 < q) (u0 : ∀ A v, 0 ≤ u A v)
    (u1 : ∀ A v, u A v ≤ 1) (blind : ∀ A v, (u A fun i => if A i then 0 else v i) = u A v) {x y : ℝ} (x0 : 0 < x) (y0 : 0 ≤ y)
    (average : x ≤ (bernoulliBits (Fin n) α).ex (chance α σ u)) :
    ((bernoulliBits (Fin n) α).pr fun b => chance α σ u b < (x * y) ^ q) ≤ y := by
  have key := avoid.strings (f := fun b => if chance α σ u b < (x * y) ^ q then 1 else 0)
    (fun _ => by split_ifs <;> norm_num) u0 blind
  rw [← Law.pr_eq] at key
  have nonneg := (bernoulliBits (Fin n) α).pr_nonneg fun b => chance α σ u b < (x * y) ^ q
  refine le_of_mul_le_mul_right (le_of_pow_le_pow_left₀ pos.ne' (by positivity) ?_) x0
  refine (pow_le_pow_left₀ (mul_nonneg nonneg x0.le) (mul_le_mul_of_nonneg_left average nonneg) q).trans
    (key.trans (Law.ex_le_const _ fun b => ?_))
  rw [mul_comm y]
  split_ifs with unlikely
  · refine le_trans (Law.ex_mono _ fun o => Law.ex_mono _ fun A => ?_) unlikely.le
    simpa only [one_mul] using pow_le_of_le_one (u0 A (b + o)) (u1 A (b + o)) pos.ne'
  · simp only [chance, zero_mul, zero_pow pos.ne', Law.ex_const]
    positivity

end OneHardCode.WorstCase
