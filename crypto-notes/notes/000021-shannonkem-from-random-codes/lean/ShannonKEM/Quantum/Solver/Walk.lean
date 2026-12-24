import Shared.Probability.Basic
/-!
# A random walk that gives up early

The solver tests a guess by a walk that goes up when a run accepts and down when it rejects. It gives
up as soon as the walk is below a fixed level, which lies a random fraction of one step above the
start. A walk with positive drift then survives with probability proportional to the drift, and a
walk with drift `-s` and variance `v` lasts about `v / 2 s` steps.

Both facts come from a duality: the mean duration of the walk is the mean length of a queue that
takes the same steps. The second fact is then Kingman's bound for queues.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset

/-- The sizes of the two steps. -/
structure Walk where
  up : ℕ
  down : ℕ
  up_pos : 0 < up

namespace Walk
variable (w : Walk) (p : ℝ)

def unit : ℝ := w.up + w.down

/-- The rate of acceptance at which the walk has no drift. -/
def balance : ℝ := w.down / w.unit

/-- The probability that the walk from `x` is not below the level `up` in its next `n` steps. -/
def survives : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, x => p * survives n (x + w.up) +
      (1 - p) * if w.up + w.down ≤ x then survives n (x - w.down) else 0

/-- The probability of surviving `n` steps from a random start, times `1 - balance`. -/
def alive (n : ℕ) : ℝ := (∑ x ∈ range w.up, w.survives p n x) / w.unit

/-- The mean number of steps, up to `n`, with the same factor. -/
def duration (n : ℕ) : ℝ := ∑ i ∈ range n, w.alive p i

/-- The queue after `n` steps from `z`. It stays at zero in place of giving up. -/
def queue : ℕ → ℕ → Law ℕ
  | 0, z => .pure z
  | n + 1, z => (coin p).bind fun o => queue n (if o then z + w.up else z - w.down)

/-- The moments of a queue that starts empty. -/
def moment (k n : ℕ) : ℝ := (w.queue p n 0).ex fun z => (z / w.unit) ^ k

theorem unit_pos : 0 < w.unit :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.2 w.up_pos) (Nat.cast_nonneg _)

theorem up_div : w.up / w.unit = 1 - w.balance := by
  rw [eq_sub_iff_add_eq, balance, ← add_div]
  exact div_self w.unit_pos.ne'

theorem balance_nonneg : 0 ≤ w.balance := div_nonneg (Nat.cast_nonneg _) w.unit_pos.le

theorem balance_le_one : w.balance ≤ 1 := by
  linarith [w.up_div, div_nonneg (Nat.cast_nonneg w.up) w.unit_pos.le]

theorem alive_zero : w.alive p 0 = 1 - w.balance := by simp [alive, survives, up_div]

variable {p} (h0 : 0 ≤ p) (h1 : p ≤ 1)
include h0 h1

theorem survives_nonneg (n x : ℕ) : 0 ≤ w.survives p n x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    exact add_nonneg (mul_nonneg h0 (ih _))
      (mul_nonneg (sub_nonneg.2 h1) (by split_ifs; exacts [ih _, le_rfl]))

theorem survives_succ_le (n x : ℕ) : w.survives p (n + 1) x ≤ w.survives p n x := by
  induction n generalizing x with
  | zero => simp only [survives]; split_ifs <;> linarith
  | succ n ih =>
    refine add_le_add (mul_le_mul_of_nonneg_left (ih _) h0)
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h1))
    split_ifs
    exacts [ih _, le_rfl]

theorem alive_nonneg (n : ℕ) : 0 ≤ w.alive p n :=
  div_nonneg (sum_nonneg fun x _ => w.survives_nonneg h0 h1 n x) w.unit_pos.le

theorem alive_succ_le (n : ℕ) : w.alive p (n + 1) ≤ w.alive p n :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => w.survives_succ_le h0 h1 n x) w.unit_pos.le

/-! ## The queue -/

theorem queue_first (f : ℕ → ℝ) (n z : ℕ) : (w.queue p (n + 1) z).ex f =
    p * (w.queue p n (z + w.up)).ex f + (1 - p) * (w.queue p n (z - w.down)).ex f := by
  rw [queue, Law.ex_bind, ex_coin h0 h1]
  rfl

theorem queue_last (f : ℕ → ℝ) (n z : ℕ) : (w.queue p (n + 1) z).ex f =
    (w.queue p n z).ex fun z => p * f (z + w.up) + (1 - p) * f (z - w.down) := by
  induction n generalizing z with
  | zero => exact w.queue_first h0 h1 f 0 z
  | succ n ih => rw [w.queue_first h0 h1 f, ih, ih, w.queue_first h0 h1]

theorem queue_mono {f : ℕ → ℝ} (hf : Monotone f) (n : ℕ) {z z' : ℕ} (h : z ≤ z') :
    (w.queue p n z).ex f ≤ (w.queue p n z').ex f := by
  induction n generalizing z z' with
  | zero => exact hf h
  | succ n ih =>
    rw [w.queue_first h0 h1, w.queue_first h0 h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) h0)
      (mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.2 h1))

theorem moment_mono (k : ℕ) : Monotone (w.moment p k) := monotone_nat_of_le_succ fun n => by
  have hf : Monotone fun z : ℕ => (z / w.unit) ^ k := fun a b h =>
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) w.unit_pos.le)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 h) w.unit_pos.le) k
  rw [moment, moment, w.queue_first h0 h1]
  linarith [mul_le_mul_of_nonneg_left (w.queue_mono h0 h1 hf n (Nat.zero_le (0 + w.up))) h0,
    mul_le_mul_of_nonneg_left (w.queue_mono h0 h1 hf n (Nat.zero_le (0 - w.down)))
      (sub_nonneg.2 h1)]

/-- **Duality**: the walk's mean duration is the queue's mean length. -/
theorem moment_one (n : ℕ) : w.moment p 1 n = ∑ i ∈ range n, w.alive p (i + 1) := by
  have shift (g : ℕ → ℝ) (m : ℕ) :
      ∑ x ∈ range m, (if w.up + w.down ≤ x then g (x - w.down) else 0) =
        ∑ i ∈ range (m - w.up - w.down), g (w.up + i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      split_ifs with h
      · rw [show m + 1 - w.up - w.down = m - w.up - w.down + 1 by omega, sum_range_succ,
          show w.up + (m - w.up - w.down) = m - w.down by omega]
      · rw [add_zero, show m + 1 - w.up - w.down = m - w.up - w.down by omega]
  have dual (z : ℕ) : (w.queue p n z).ex (fun z => (z : ℝ)) =
      ∑ i ∈ range z, w.survives p n (w.up + i) +
        ∑ i ∈ range n, ∑ x ∈ range w.up, w.survives p (i + 1) x := by
    induction n generalizing z with
    | zero => simp [queue, survives]
    | succ n ih =>
      have step : ∑ x ∈ range (w.up + z), w.survives p (n + 1) x =
          p * ∑ i ∈ range (z + w.up), w.survives p n (w.up + i) +
            (1 - p) * ∑ i ∈ range (z - w.down), w.survives p n (w.up + i) := by
        simp only [survives, sum_add_distrib, ← mul_sum]
        rw [shift, Nat.add_sub_cancel_left]
        simp only [Nat.add_comm w.up]
      rw [sum_range_add] at step
      rw [w.queue_first h0 h1, ih, ih, sum_range_succ _ n]
      linarith
  simp only [moment, pow_one, Law.ex_div_const, dual, alive, ← sum_div, sum_range_zero, zero_add]

theorem duration_le_moment (n : ℕ) : w.duration p n ≤ 1 - w.balance + w.moment p 1 n := by
  have := (sum_range_succ (w.alive p) n).symm.trans (sum_range_succ' _ n)
  rw [duration, w.moment_one h0 h1]
  linarith [w.alive_nonneg h0 h1 n, w.alive_zero p]

/-- One step of the second moment, if the drift is at most `d`. -/
theorem moment_two_succ {d : ℝ} (hd : p ≤ w.balance + d) (hd1 : w.balance + d ≤ 1) (n : ℕ) :
    w.moment p 2 (n + 1) ≤ w.moment p 2 n + 2 * d * w.moment p 1 n +
      (w.balance * (1 - w.balance) + d * (1 - 2 * w.balance)) := by
  simp only [moment]
  rw [w.queue_last h0 h1, ← Law.ex_const_mul, ← Law.ex_add,
    ← (w.queue p n 0).ex_const (w.balance * (1 - w.balance) + d * (1 - 2 * w.balance)), ← Law.ex_add]
  refine Law.ex_mono _ fun z => ?_
  have order : (((z - w.down : ℕ) : ℝ) / w.unit) ^ 2 ≤ (((z + w.up : ℕ) : ℝ) / w.unit) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) w.unit_pos.le)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) w.unit_pos.le) 2
  have low : (((z - w.down : ℕ) : ℝ) / w.unit) ^ 2 ≤ (z / w.unit - w.balance) ^ 2 := by
    rcases le_total w.down z with h | h
    · rw [Nat.cast_sub h, sub_div, balance]
    · simpa [Nat.sub_eq_zero_of_le h] using sq_nonneg (z / w.unit - w.balance)
  rw [Nat.cast_add, add_div, up_div] at order ⊢
  linarith [mul_le_mul_of_nonneg_left order (sub_nonneg.2 hd),
    mul_le_mul_of_nonneg_left low (sub_nonneg.2 hd1)]

/-! ## The bounds -/

/-- A walk survives with probability at least its drift. -/
theorem drift_le_alive : ∀ n, p - w.balance ≤ w.alive p n
  | 0 => by rw [alive_zero]; linarith
  | n + 1 => by
    have : w.moment p 1 n + (p - w.balance) ≤ w.moment p 1 (n + 1) := by
      simp only [moment, pow_one]
      rw [w.queue_last h0 h1, ← (w.queue p n 0).ex_const (p - w.balance), ← Law.ex_add]
      refine Law.ex_mono _ fun z => ?_
      have low : (z : ℝ) / w.unit ≤ ((z - w.down + w.down : ℕ) : ℝ) / w.unit :=
        div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) w.unit_pos.le
      rw [Nat.cast_add, add_div, ← balance] at low
      rw [Nat.cast_add, add_div, up_div]
      linarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 h1)]
    rw [w.moment_one h0 h1, w.moment_one h0 h1, sum_range_succ] at this
    linarith

/-- **Kingman's bound**: a walk with drift at most `-s` gives up soon. -/
theorem duration_le {s : ℝ} (hs : 0 < s) (h : p ≤ w.balance - s) (n : ℕ) :
    2 * s * w.duration p n ≤ w.balance * (1 - w.balance) + s := by
  obtain ⟨fall, hfall⟩ : ∃ fall, fall =
    2 * s * w.moment p 1 n - (w.balance * (1 - w.balance) - s * (1 - 2 * w.balance)) := ⟨_, rfl⟩
  suffices fall ≤ 0 by linarith [mul_le_mul_of_nonneg_left (w.duration_le_moment h0 h1 n) hs.le]
  -- Otherwise the second moment would fall without end.
  have falls (m : ℕ) : w.moment p 2 (n + m) ≤ w.moment p 2 n - m * fall := by
    induction m with
    | zero => simp
    | succ m ih =>
      have step := w.moment_two_succ h0 h1 (d := -s) (by linarith)
        (by linarith [w.balance_le_one]) (n + m)
      rw [← add_assoc, Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (w.moment_mono h0 h1 1 (Nat.le_add_right n m)) hs.le]
  refine not_lt.1 fun pos => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (w.moment p 2 n / fall)
  have : 0 ≤ w.moment p 2 (n + m) := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  linarith [falls m, (div_lt_iff₀ pos).1 hm]

/-- A long walk with drift at most `d` survives with probability not much more than `d`. -/
theorem long_walk {d τ : ℝ} {n : ℕ} (hd0 : 0 ≤ d) (hd : p ≤ w.balance + d)
    (hd1 : w.balance + d ≤ 1) (long : w.balance * (1 - w.balance) ≤ n * τ ^ 2) (one : 1 ≤ n * τ) :
    w.alive p n ≤ 2 * d + τ ∧ w.duration p n ≤ 1 + n * (2 * d + τ) := by
  have second (m : ℕ) (hm : m ≤ n) :
      w.moment p 2 m ≤ m * (2 * d * w.moment p 1 n + n * τ ^ 2 + d * (n * τ)) := by
    induction m with
    | zero => simp [moment, queue]
    | succ m ih =>
      have step := w.moment_two_succ h0 h1 hd hd1 m
      rw [Nat.cast_succ]
      linarith [ih (by omega), mul_le_mul_of_nonneg_left one hd0, mul_nonneg hd0 w.balance_nonneg,
        mul_le_mul_of_nonneg_left (w.moment_mono h0 h1 1 (show m ≤ n by omega)) hd0]
  have jensen : w.moment p 1 n ^ 2 ≤ w.moment p 2 n := by
    simpa only [moment, pow_one] using (w.queue p n 0).ex_sq_le fun z => z / w.unit
  have nd : 0 ≤ n * d := mul_nonneg (Nat.cast_nonneg n) hd0
  have first : w.moment p 1 n ≤ n * (2 * d + τ) := not_lt.1 fun h => by
    linarith [second n le_rfl, mul_nonneg nd (zero_le_one.trans one),
      mul_pos (sub_pos.2 h) (show 0 < w.moment p 1 n + n * τ by linarith)]
  have mean (m : ℕ) : m * w.alive p m ≤ ∑ i ∈ range m, w.alive p (i + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (w.alive_succ_le h0 h1 m) (Nat.cast_nonneg (α := ℝ) m)]
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by norm_num [h] at one)
  exact ⟨le_of_mul_le_mul_left (by linarith [mean n, w.moment_one h0 h1 n]) pos,
    by linarith [w.duration_le_moment h0 h1 n, w.balance_nonneg]⟩

end Walk
end ShannonKEM.KEM.Solver
