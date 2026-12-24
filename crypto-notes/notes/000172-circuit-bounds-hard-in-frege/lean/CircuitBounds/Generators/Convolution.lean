import Mathlib
/-!
# Twisted convolutions

The identities behind the multiplication of Schönhage and Strassen. A sequence is *twisted* if moving it by one period
multiplies it by a constant. Convolving such sequences is multiplying polynomials modulo a binomial, and in that ring
the roots of unity are shifts, which cost nothing.
-/
noncomputable section
namespace CircuitBounds.Generators
open Finset
variable {K : Type} [Field K] {m t q : ℕ} {ζ ζ' : K} {e : ℤ}

/-! ## Sums -/

theorem sum_range_mul (f : ℕ → K) (t m : ℕ) : ∑ i ∈ range (t * m), f i = ∑ j ∈ range t, ∑ i ∈ range m, f (i + j * m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
    simp only [Nat.add_comm]

theorem sum_range_rotate {f : ℕ → K} (h : f m = f 0) : ∑ i ∈ range m, f (i + 1) = ∑ i ∈ range m, f i :=
  add_right_cancel (b := f 0) (by rw [← sum_range_succ', sum_range_succ, h])

/-! ## Sequences -/

def Twisted (m : ℕ) (ζ : K) (b : ℤ → K) : Prop := ∀ u, b (u + m) = ζ * b u

def conv (m : ℕ) (a b : ℤ → K) (u : ℤ) : K := ∑ i ∈ range m, a i * b (u - i)

section
variable {a b : ℤ → K}

theorem Twisted.add_mul (h : Twisted m ζ b) (hζ : ζ ≠ 0) (u r : ℤ) : b (u + r * m) = ζ ^ r * b u := by
  have step (r : ℤ) : b (u + (r + 1) * m) = ζ ^ (r + 1) * b u ↔ b (u + r * m) = ζ ^ r * b u := by
    rw [add_one_mul, ← add_assoc, h, zpow_add_one₀ hζ, mul_comm _ ζ, mul_assoc, mul_right_inj' hζ]
  induction r using Int.induction_on with
  | zero => simp
  | succ r ih => exact (step r).2 ih
  | pred r ih => exact (step _).1 (by rwa [sub_add_cancel])

theorem Twisted.conv (h : Twisted m ζ b) (a : ℤ → K) : Twisted m ζ (conv m a b) := fun u => by
  simp only [Generators.conv, mul_sum, add_sub_right_comm u, h _, mul_left_comm]

/-- A shift can be moved from one factor to the other. -/
theorem conv_shift (ha : Twisted m ζ a) (hb : Twisted m ζ b) (e u : ℤ) :
    conv m (fun i => a (i - e)) b u = conv m a b (u - e) := by
  have step (e u : ℤ) : conv m (fun i => a (i - e)) b (u - 1) = conv m (fun i => a (i - (e + 1))) b u := by
    refine Eq.trans (sum_congr rfl fun i _ => by push_cast; ring_nf) (sum_range_rotate ?_)
    have := hb (u - m)
    rw [sub_add_cancel] at this
    simp only [sub_eq_neg_add (m : ℤ), ha _, Nat.cast_zero, sub_zero, zero_sub, this]
    ring
  induction e using Int.induction_on generalizing u with
  | zero => simp
  | succ e ih => rw [← step, ih]; ring_nf
  | pred e ih => rw [← add_sub_cancel_right u 1, step, sub_add_cancel, ih]; ring_nf

/-- The twisted sequence that begins like `a`. -/
def extend (m : ℕ) (ζ : K) (a : ℤ → K) (u : ℤ) : K := ζ ^ (u / m) * a (u % m)

theorem extend_twisted (pos : 0 < m) (hζ : ζ ≠ 0) (a : ℤ → K) : Twisted m ζ (extend m ζ a) := fun u => by
  have : (u + m) / m = u / m + 1 := by simpa using Int.add_mul_ediv_right u 1 (c := m) (by omega)
  rw [extend, extend, this, Int.add_emod_right, zpow_add_one₀ hζ]
  ring

theorem extend_eq {u : ℤ} (nonneg : 0 ≤ u) (lt : u < m) : extend m ζ a u = a u := by
  rw [extend, Int.ediv_eq_zero_of_lt nonneg lt, Int.emod_eq_of_lt nonneg lt, zpow_zero, one_mul]

theorem conv_extend : conv m (extend m ζ a) b = conv m a b :=
  funext fun _ => sum_congr rfl fun i hi => by rw [extend_eq (by omega) (by simpa using hi)]

/-- Over two periods, any sequence is the sum of a sequence with twist `ζ`, which is this one, and one with twist `ζ'`. -/
def part (m : ℕ) (ζ ζ' : K) (b : ℤ → K) : ℤ → K := extend m ζ fun u => ζ * ((b u - ζ' * b (u - m)) / (ζ - ζ'))

theorem part_add_part (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) (ne : ζ ≠ ζ') {u : ℤ} (lower : -m ≤ u) (upper : u < m) :
    part m ζ ζ' b u + part m ζ' ζ b u = b u := by
  have := sub_ne_zero.2 ne
  have := sub_ne_zero.2 ne.symm
  have back {ζ : K} (hζ : ζ ≠ 0) (a : ℤ → K) (neg : u < 0) : extend m ζ a u = a (u + m) / ζ := by
    rw [eq_div_iff hζ, mul_comm, ← extend_twisted (by omega) hζ a u, extend_eq (by omega) (by omega)]
  obtain neg | nonneg := lt_or_ge u 0
  · rw [part, part, back hζ _ neg, back hζ' _ neg, add_sub_cancel_right]
    field_simp
    ring
  · rw [part, part, extend_eq nonneg upper, extend_eq nonneg upper]
    field_simp
    ring

/-- **Any convolution is the sum of two twisted ones.** -/
theorem conv_eq_parts (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) (ne : ζ ≠ ζ') {u : ℕ} (lt : u < m) :
    conv m a b u = conv m a (part m ζ ζ' b) u + conv m a (part m ζ' ζ b) u := by
  simp only [conv, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun i hi => ?_
  rw [part_add_part hζ hζ' ne (by have := mem_range.1 hi; omega) (by omega)]

end

/-! ## Arrays -/

/-- The rows are twisted, and moving down by `t` rows is the same as moving along by `e`. -/
structure Twisted₂ (m : ℕ) (ζ : K) (t : ℕ) (e : ℤ) (b : ℤ → ℤ → K) : Prop where
  row : ∀ v, Twisted m ζ (b v)
  down : ∀ v u, b (v + t) u = b v (u + e)

def conv₂ (t m : ℕ) (a b : ℤ → ℤ → K) (v u : ℤ) : K := ∑ j ∈ range t, conv m (a j) (b (v - j)) u

/-- **A long convolution is a convolution of arrays.** -/
theorem conv_eq_conv₂ (a b : ℤ → K) (v u : ℤ) :
    conv (t * m) a b (u + v * m) = conv₂ t m (fun v u => a (u + v * m)) (fun v u => b (u + v * m)) v u := by
  rw [conv, sum_range_mul]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by push_cast; ring_nf

/-- Cut a twisted sequence into rows. Their parts of twist `ζ` form a twisted array, since a power of `ζ` is a shift. -/
theorem Twisted.parts {b : ℤ → K} {ξ : K} {r : ℤ} (h : Twisted (t * m) ξ b) (pos : 0 < m) (hζ : ζ ≠ 0) (power : ζ ^ r = ξ)
    (ζ' : K) : Twisted₂ m ζ t (r * m) fun v => part m ζ ζ' fun u => b (u + v * m) where
  row _ := extend_twisted pos hζ _
  down v u := by
    have lower (u : ℤ) : b (u + (v + t) * m) = ξ * b (u + v * m) := by rw [← h]; push_cast; ring_nf
    rw [part, part, (extend_twisted pos hζ _).add_mul hζ, power]
    simp only [extend, lower]
    ring

variable {a b : ℤ → ℤ → K}

theorem Twisted₂.add_mul (h : Twisted₂ m ζ t e b) (v u s : ℤ) : b (v + s * t) u = b v (u + s * e) := by
  induction s using Int.induction_on generalizing u with
  | zero => simp
  | succ s ih => rw [add_one_mul, ← add_assoc, h.down, ih]; ring_nf
  | pred s ih => rw [← sub_add_cancel u e, ← h.down, add_assoc v, sub_one_mul, sub_add_cancel, ih]; ring_nf

theorem Twisted₂.conv₂ (h : Twisted₂ m ζ t e b) (a : ℤ → ℤ → K) : Twisted₂ m ζ t e (conv₂ t m a b) where
  row v u := by simp only [Generators.conv₂, mul_sum, (h.row _).conv _ u]
  down v u := by simp only [Generators.conv₂, conv, add_sub_right_comm v, add_sub_right_comm u, h.down]

/-- One stage of the fast Fourier transform: `q` blocks of `t` rows are shifted against each other and added. -/
def fold (q t : ℕ) (e : ℤ) (a : ℤ → ℤ → K) (v u : ℤ) : K := ∑ s ∈ range q, a (v + s * t) (u - s * e)

theorem fold_row (h : ∀ v, Twisted m ζ (a v)) (v : ℤ) : Twisted m ζ (fold q t e a v) := fun u => by
  simp only [fold, mul_sum, add_sub_right_comm u, h _ _]

/-- Each of the `q` ways to fold an array has a shorter period. -/
theorem Twisted₂.fold (h : Twisted₂ m ζ (q * t) (q * e) b) (hζ : ζ ≠ 0) (root : ζ ^ q = 1) (r : ℕ) :
    Twisted₂ m ζ t (e - r * m) (fold q t (e - r * m) b) where
  row := fold_row h.row
  down v u := by
    refine Eq.trans (sum_congr rfl fun s _ => by push_cast; ring_nf) (sum_range_rotate ?_)
    have around := (h.row v).add_mul hζ (u + (e - r * m)) (q * r : ℕ)
    rw [zpow_natCast, pow_mul, root, one_pow, one_mul] at around
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero]
    rw [← around, ← Nat.cast_mul q t, h.down]
    push_cast
    ring_nf

/-- The folds add up to the array, because the powers of a root of unity add up to 0. -/
theorem sum_fold (h : ∀ v, Twisted m ζ (b v)) (hζ : ζ ≠ 0) (root : IsPrimitiveRoot ζ q) (v u : ℤ) :
    ∑ r ∈ range q, fold q t (e - r * m) b v u = q * b v u := by
  have shift (r s : ℕ) : b (v + s * t) (u - s * (e - r * m)) = (ζ ^ s) ^ r * b (v + s * t) (u - s * e) := by
    rw [← pow_mul, ← zpow_natCast, ← (h _).add_mul hζ]
    push_cast
    ring_nf
  simp only [fold, shift]
  rw [sum_comm, sum_eq_single 0]
  · simp
  · intro s lt pos
    rw [← sum_mul, geom_sum_eq (root.pow_ne_one_of_pos_of_lt pos (mem_range.1 lt)), pow_right_comm, root.pow_eq_one]
    simp
  · simp +contextual

/-- Against an array of shorter period, the other factor can be folded too. -/
theorem conv₂_fold (ha : ∀ v, Twisted m ζ (a v)) (hb : Twisted₂ m ζ t e b) (v u : ℤ) :
    conv₂ t m (fold q t e a) b v u = conv₂ (q * t) m a b v u := by
  rw [conv₂, conv₂, sum_range_mul, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [conv]
  simp only [fold, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => (conv_shift (ha _) (hb.row _) (s * e) u).trans (sum_congr rfl fun i _ => ?_)
  have up := hb.add_mul (v - j) (u - i) (-s)
  push_cast
  rw [show v - (j + s * t) = v - j + -s * t by ring, up]
  ring_nf

/-- **A convolution with `q t` rows is the average of `q` convolutions with `t` rows.** -/
theorem conv₂_eq_sum_folds (ha : ∀ v, Twisted m ζ (a v)) (hb : Twisted₂ m ζ (q * t) (q * e) b) (hζ : ζ ≠ 0)
    (root : IsPrimitiveRoot ζ q) (v u : ℤ) :
    q * conv₂ (q * t) m a b v u = ∑ r ∈ range q, conv₂ t m (fold q t (e - r * m) a) (fold q t (e - r * m) b) v u := by
  simp only [conv₂_fold ha (hb.fold hζ root.pow_eq_one _)]
  simp only [conv₂, conv, mul_sum]
  rw [sum_comm (s := range q)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, sum_fold hb.row hζ root, mul_left_comm]

end CircuitBounds.Generators
