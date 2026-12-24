import Foundations.Bits.Strings
import Foundations.Prob.Part
import Foundations.Extra

/-! # The walk settles (Lemma 8.1(a))

The chance of heads is a multiple of 1/(2D). It moves up or down by a step that is between 1/(2M) and 1/M of its distance
from the nearer end. The square root of this distance is concave, so its mean shrinks by a factor 1 - 1/(32 M²) in every
step. Unlike the paper's walk, this one stops when the distance is at most M/(2D). -/
noncomputable section
namespace NearLinearGoldreich
open Function Pke

/-- The distance of P from the nearer of 0 and 2D. -/
def distance (D P : ℕ) : ℕ := min P (2 * D - P)

/-- A walk on finitely many states. In the state x the coin shows 1 with probability `chance x / (2 D)`. -/
structure Chain (M D : ℕ) : Type 1 where
  State : Type
  [fintype : Fintype State]
  start : State
  next : State → F2 → State
  (chance step : State → ℕ)
  fair : chance start = D
  up : ∀ x, chance (next x 0) = chance x + step x
  down : ∀ x, chance (next x 1) + step x = chance x
  small : ∀ x, M * step x ≤ chance x ∧ chance x + M * step x ≤ 2 * D
  large : ∀ x, distance D (chance x) ≤ 2 * (M * step x) ∨ step x = 0 ∧ distance D (chance x) ≤ M

attribute [instance] Chain.fintype

/-- Losing a fraction 1/n, q n times, leaves at most 2^-q. -/
theorem one_sub_inv_pow_le {n : ℕ} (hn : 0 < n) (q : ℕ) : (1 - 1 / (n : ℝ)) ^ (n * q) ≤ 1 / 2 ^ q := by
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  rw [pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ one n.cast_nonneg)) _)
    ((Real.one_sub_div_pow_le_exp_neg one).trans Real.exp_neg_one_lt_half.le) q

/-- The square root is strictly concave. -/
theorem sqrt_add_sqrt_le {μ s κ : ℝ} (hs : 0 ≤ s) (le : s ≤ μ) (hκ : κ ≤ 1) (large : 8 * κ * μ ^ 2 ≤ s ^ 2) :
    √(μ + s) + √(μ - s) ≤ 2 * (1 - κ) * √μ := by
  have ha := Real.sq_sqrt (show 0 ≤ μ + s by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ μ - s by linarith)
  have hμ := hs.trans le
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt hμ]
  generalize √(μ + s) = a at *
  generalize √(μ - s) = b at *
  have sum : (a + b) ^ 2 + (a - b) ^ 2 = 4 * μ := by linarith
  have prod : (a + b) ^ 2 * (a - b) ^ 2 = 4 * s ^ 2 := by
    rw [← mul_pow, show (a + b) * (a - b) = 2 * s by linarith]
    ring
  have hw := sq_nonneg (a - b)
  generalize (a + b) ^ 2 = u at *
  generalize (a - b) ^ 2 = w at *
  have gain : 8 * κ * μ ≤ w := by
    rcases hμ.eq_or_lt with rfl | pos
    · linarith
    · obtain rfl : u = 4 * μ - w := by linarith
      exact le_of_mul_le_mul_right (by linarith [sq_nonneg w]) pos
  linarith [mul_nonneg (sq_nonneg κ) hμ]

namespace Chain
variable {M D h : ℕ} (C : Chain M D)

/-- The state after the first t of the bits w. -/
def run (w : V h) : ℕ → C.State
  | 0 => C.start
  | t + 1 => C.next (run w t) (if ht : t < h then w ⟨t, ht⟩ else 0)

theorem run_succ (w : V h) (t : Fin h) : C.run w (t.1 + 1) = C.next (C.run w t) (w t) := by
  rw [run, dite_eq_left t.2]

theorem run_congr {w w' : V h} : ∀ {t : ℕ}, (∀ u : Fin h, u.1 < t → w u = w' u) → C.run w t = C.run w' t
  | 0, _ => rfl
  | t + 1, same => by
    rw [run, run, run_congr fun u hu => same u (by omega)]
    split
    · rw [same _ t.lt_succ_self]
    · rfl

/-- The square root of the distance from the nearer end. -/
def potential (x : C.State) : ℝ := √(distance D (C.chance x) : ℕ)

theorem potential_next (hM : 0 < M) (x : C.State) : (C.potential (C.next x 0) + C.potential (C.next x 1)) / 2 - √M ≤
    (1 - 1 / ((32 * M ^ 2 : ℕ) : ℝ)) * (C.potential x - √M) := by
  have one : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have inv : 32 * (M : ℝ) ^ 2 * (1 / ((32 * M ^ 2 : ℕ) : ℝ)) = 1 := by
    push_cast
    exact mul_one_div_cancel (by positivity)
  have pos : 0 < 1 / ((32 * M ^ 2 : ℕ) : ℝ) := by positivity
  generalize 1 / ((32 * M ^ 2 : ℕ) : ℝ) = κ at *
  have up := C.up x
  have down := C.down x
  have small := C.small x
  have le := Nat.le_mul_of_pos_left (C.step x) hM
  rcases C.large x with moves | ⟨stops, near⟩
  · obtain ⟨μ, hμ⟩ : ∃ μ, μ = distance D (C.chance x) := ⟨_, rfl⟩
    have away {y} (e : distance D (C.chance y) ≤ μ + C.step x) : C.potential y ≤ √(μ + C.step x) :=
      Real.sqrt_le_sqrt (by exact_mod_cast e)
    have toward {y} (e : distance D (C.chance y) + C.step x ≤ μ) : C.potential y ≤ √(μ - C.step x) :=
      Real.sqrt_le_sqrt (le_sub_iff_add_le.2 (by exact_mod_cast e))
    have both : C.potential (C.next x 0) + C.potential (C.next x 1) ≤ √(μ + C.step x) + √(μ - C.step x) := by
      unfold distance at away toward hμ
      rcases le_total (C.chance x) D with low | high
      · exact add_le_add (away (by omega)) (toward (by omega))
      · exact (add_le_add (toward (by omega)) (away (by omega))).trans_eq (add_comm _ _)
    have square : (μ : ℝ) ^ 2 ≤ (2 * (M * C.step x)) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hμ ▸ moves) 2
    have concave := sqrt_add_sqrt_le (μ := μ) (s := C.step x) (κ := κ) (by positivity)
      (by unfold distance at hμ; exact_mod_cast (by omega : C.step x ≤ μ))
      (by nlinarith [one_le_pow₀ (n := 2) one])
      (by linarith [mul_le_mul_of_nonneg_left square pos.le, congrArg (· * (C.step x : ℝ) ^ 2) inv])
    rw [show C.potential x = √μ by rw [hμ]; rfl]
    linarith [mul_nonneg pos.le (Real.sqrt_nonneg M)]
  · have stays (c : F2) (e : C.chance (C.next x c) = C.chance x) : C.potential (C.next x c) = C.potential x := by
      rw [potential, e, potential]
    have near : C.potential x ≤ √M := Real.sqrt_le_sqrt (by exact_mod_cast near)
    rw [stays 0 (by omega), stays 1 (by omega)]
    linarith [mul_le_mul_of_nonneg_left near pos.le]

theorem ex_potential (hM : 0 < M) : ∀ t ≤ h, ((unif (V h)).ex fun w => C.potential (C.run w t) - √M) ≤
    (1 - 1 / ((32 * M ^ 2 : ℕ) : ℝ)) ^ t * √D
  | 0, _ => Law.ex_le_const _ fun w => by
    rw [run, potential, C.fair, show distance D D = D by unfold distance; omega, pow_zero]
    linarith [Real.sqrt_nonneg M]
  | t + 1, ht => by
    have shrink : 0 ≤ 1 - 1 / ((32 * M ^ 2 : ℕ) : ℝ) :=
      sub_nonneg.2 ((div_le_one (by positivity)).2 (by exact_mod_cast (by positivity : 0 < 32 * M ^ 2)))
    have last (w : V h) (c : F2) : C.run (update w ⟨t, ht⟩ c) (t + 1) = C.next (C.run w t) c := by
      rw [C.run_succ _ ⟨t, ht⟩, update_self, C.run_congr (w' := w) fun u hu => update_of_ne (fun e => hu.ne (congrArg Fin.val e)) _ _]
    rw [pow_succ' _ t, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ex_potential hM t (by omega)) shrink)
    rw [← Law.ex_const_mul]
    refine (congrArg (·.ex fun w => C.potential (C.run w (t + 1)) - √M)
      (unif_bind_update (K := fun _ : Fin h => F2) ⟨t, ht⟩ Law.pure)).trans_le ?_
    simp only [Law.ex_bind, Law.ex_pure]
    refine Law.ex_mono _ fun w => ?_
    rw [ex_unif_F2, last, last]
    linarith [C.potential_next hM (C.run w t)]

/-- After 32 q M² steps the mean distance from the nearer end is a fraction 2^-q of the whole interval. -/
theorem ex_distance {q : ℕ} (hM : 0 < M) (hD : D = M * (2 ^ q) ^ 2) (hh : h = 32 * M ^ 2 * q) :
    ((unif (V h)).ex fun w => (distance D (C.chance (C.run w h)) : ℝ)) ≤ 2 * D * (1 / 2 ^ q) := by
  have root := Real.sqrt_nonneg D
  have square := Real.mul_self_sqrt (Nat.cast_nonneg D)
  have stop : √M ≤ 1 / 2 ^ q * √D := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg D), hD]
    push_cast
    rw [mul_left_comm, ← mul_pow, one_div_mul_cancel (by positivity), one_pow, mul_one]
  have decay := mul_le_mul_of_nonneg_right (one_sub_inv_pow_le (n := 32 * M ^ 2) (by positivity) q) root
  rw [← hh] at decay
  have mean := C.ex_potential hM h le_rfl
  rw [Law.ex_sub, Law.ex_const] at mean
  calc _ ≤ (unif (V h)).ex fun w => √D * C.potential (C.run w h) := Law.ex_mono _ fun w =>
        (Real.mul_self_sqrt (Nat.cast_nonneg _)).ge.trans (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (Nat.cast_le.2 (by unfold distance; omega))) (Real.sqrt_nonneg _))
    _ ≤ √D * (2 * (1 / 2 ^ q * √D)) := by
        rw [Law.ex_const_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) root
    _ = 2 * (√D * √D) * (1 / 2 ^ q) := by ring
    _ = _ := by rw [square]

end Chain
end NearLinearGoldreich
