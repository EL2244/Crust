import Mathlib

/-! # Interval arithmetic that the kernel can run

Intervals with dyadic ends, the operations on them, and for each operation the proof that it encloses the true value.
The tactic `numerical` is built on these. Throughout, `p` is the number of bits that are kept; it affects how tight a
result is, and never whether it is right. -/

namespace Shared.Numerical

open Real

variable {α : Type} {x y z : ℝ}

/-- The interval from `lo * 2 ^ e` to `hi * 2 ^ e`. -/
structure Interval where
  lo : ℤ
  hi : ℤ
  e : ℤ

/-- `k n`, written so that the kernel evaluates `n` first. -/
def strictNat (n : ℕ) (k : ℕ → α) : α := match n with
  | 0 => k 0
  | .succ m => k (.succ m)

/-- `k z`, written so that the kernel evaluates `z` first. -/
def strictInt (z : ℤ) (k : ℤ → α) : α := match z with
  | .ofNat n => strictNat n fun n => k (.ofNat n)
  | .negSucc n => strictNat n fun n => k (.negSucc n)

@[simp] theorem strictNat_eq (n : ℕ) (k : ℕ → α) : strictNat n k = k n := by cases n <;> rfl

@[simp] theorem strictInt_eq (z : ℤ) (k : ℤ → α) : strictInt z k = k z := by
  cases z <;> simp only [strictInt, strictNat_eq]

/-- The binary length of `n < 2 ^ 2 ^ k`, by binary search. -/
def bitsBelow : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => match Nat.shiftRight n (Nat.pow 2 k) with
    | 0 => bitsBelow k n
    | .succ m => Nat.add (Nat.pow 2 k) (bitsBelow k (.succ m))

/-- The binary length. No proof depends on its value. -/
def bits (n : ℕ) : ℕ := strictNat n fun n => cond (Nat.beq (Nat.shiftRight n 512) 0) (bitsBelow 9 n) (bitsBelow 30 n)

/-- `⌊m * 2 ^ d⌋`. -/
def shift (m : ℤ) : ℤ → ℤ
  | .ofNat d => Int.mul m (.ofNat (Nat.pow 2 d))
  | .negSucc d => Int.shiftRight m d.succ

theorem two_zpow_pos (e : ℤ) : (0 : ℝ) < 2 ^ e := zpow_pos two_pos e

theorem shift_le (m e f : ℤ) : (shift m (e - f) : ℝ) * 2 ^ f ≤ m * 2 ^ e := by
  have h (d : ℤ) : (shift m d : ℝ) ≤ m * 2 ^ d := by
    cases d with
    | ofNat d => show ((m * (2 ^ d : ℕ) : ℤ) : ℝ) ≤ m * 2 ^ (d : ℤ); simp
    | negSucc d =>
      show ((m >>> (d + 1) : ℤ) : ℝ) ≤ _
      rw [Int.shiftRight_eq_div_pow, zpow_negSucc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast Int.ediv_mul_le m (b := ((2 ^ (d + 1) : ℕ) : ℤ)) (by positivity)
  refine (mul_le_mul_of_nonneg_right (h _) (two_zpow_pos f).le).trans_eq ?_
  rw [mul_assoc, ← zpow_add₀ two_ne_zero, sub_add_cancel]

namespace Interval

variable {a b : Interval}

/-- `x` lies in the interval. -/
def Has (a : Interval) (x : ℝ) : Prop := (a.lo : ℝ) * 2 ^ a.e ≤ x ∧ x ≤ (a.hi : ℝ) * 2 ^ a.e

theorem has_iff : a.Has x ↔ ∃ t : ℝ, a.lo ≤ t ∧ t ≤ a.hi ∧ x = t * 2 ^ a.e := by
  have h := two_zpow_pos a.e
  refine ⟨fun H => ⟨x / 2 ^ a.e, (le_div_iff₀ h).2 H.1, (div_le_iff₀ h).2 H.2, (div_mul_cancel₀ _ h.ne').symm⟩, ?_⟩
  rintro ⟨t, h1, h2, rfl⟩
  exact ⟨mul_le_mul_of_nonneg_right h1 h.le, mul_le_mul_of_nonneg_right h2 h.le⟩

/-- The interval from the lower end of `a` to the upper end of `b`, rounded outwards to multiples of `2 ^ e`. -/
def span (a b : Interval) (e : ℤ) : Interval := ⟨shift a.lo (a.e - e), -shift (-b.hi) (b.e - e), e⟩

theorem has_span (e : ℤ) (h1 : (a.lo : ℝ) * 2 ^ a.e ≤ x) (h2 : x ≤ (b.hi : ℝ) * 2 ^ b.e) : (span a b e).Has x := by
  refine ⟨(shift_le _ _ _).trans h1, ?_⟩
  have := shift_le (-b.hi) b.e e
  simp only [span, Int.cast_neg] at this ⊢
  linarith

/-- A number with the binary length of the larger end. -/
def magnitude (a : Interval) : ℕ := Nat.lor a.lo.natAbs a.hi.natAbs

/-- The place of the leading bit. -/
def top (a : Interval) : ℤ := a.e + .ofNat (bits a.magnitude)

/-- An exponent at which the larger of two intervals has `p` bits. -/
def commonExponent (p : ℕ) (a b : Interval) : ℤ :=
  cond (Nat.beq a.magnitude 0) b.top (cond (Nat.beq b.magnitude 0) a.top
    (strictInt a.top fun s => strictInt b.top fun t => max s t)) - .ofNat p

end Interval

open Numerical.Interval

/-- An interval, or `none` if nothing is known. -/
abbrev Enclosure := Option Interval

/-- What the enclosure says about `x` is true. -/
structure Encloses (A : Enclosure) (x : ℝ) : Prop where
  has : ∀ a, A = some a → a.Has x

theorem encloses_none : Encloses none x := ⟨nofun⟩

theorem encloses_some_iff {a : Interval} : Encloses (some a) x ↔ a.Has x :=
  ⟨fun h => h.has a rfl, fun h => ⟨fun _ e => Option.some.inj e ▸ h⟩⟩

variable {A B : Enclosure} (p : ℕ)

/-- Evaluates an enclosure and goes on with its interval. -/
def eval (A : Enclosure) (k : Interval → Enclosure) : Enclosure := match A with
  | none => none
  | some ⟨lo, hi, e⟩ => strictInt lo fun lo => strictInt hi fun hi => strictInt e fun e => k ⟨lo, hi, e⟩

theorem Encloses.eval {k : Interval → Enclosure} (h : Encloses A x) (H : ∀ a, a.Has x → Encloses (k a) y) :
    Encloses (eval A k) y := by
  rcases A with _ | ⟨lo, hi, e⟩
  · exact encloses_none
  · simp only [Numerical.eval, strictInt_eq]; exact H _ (h.has _ rfl)

theorem encloses_some {a : Interval} (h : a.Has x) : Encloses (some a) x := encloses_some_iff.2 h

theorem encloses_guard {c : Prop} [Decidable c] (h : c → Encloses A x) : Encloses (if c then A else none) x := by
  split
  · exact h ‹_›
  · exact encloses_none

theorem encloses_ite (c : Prop) (_ : Decidable c) (hA : Encloses A x) (hB : Encloses B y) :
    Encloses (if c then A else B) (if c then x else y) := by
  split <;> assumption

/-! ## Field operations -/

def ofInt (n : ℤ) : Enclosure := strictInt n fun n => some ⟨n, n, 0⟩

theorem encloses_int (n : ℤ) : Encloses (ofInt n) n := by simp [ofInt, encloses_some_iff, Has]

theorem encloses_nat (n : ℕ) : Encloses (ofInt (.ofNat n)) n := by simpa using encloses_int n

theorem encloses_zero : Encloses (ofInt 0) 0 := by simpa using encloses_int 0

theorem encloses_one : Encloses (ofInt 1) 1 := by simpa using encloses_int 1

def neg (A : Enclosure) : Enclosure := eval A fun a => some ⟨-a.hi, -a.lo, a.e⟩

theorem encloses_neg (h : Encloses A x) : Encloses (neg A) (-x) := h.eval fun a h => by
  simp only [encloses_some_iff, Has, Int.cast_neg, neg_mul, neg_le_neg_iff]; exact h.symm

/-- Applies a monotone operation to the lower ends and to the upper ends. -/
def endwise (f : ℤ → ℤ → ℤ) (A B : Enclosure) : Enclosure :=
  eval A fun a => eval B fun b => strictInt (commonExponent p a b) fun e =>
    some ⟨f (span a a e).lo (span b b e).lo, f (span a a e).hi (span b b e).hi, e⟩

def add (A B : Enclosure) : Enclosure := endwise p (· + ·) A B

theorem encloses_add (hA : Encloses A x) (hB : Encloses B y) : Encloses (add p A B) (x + y) := by
  unfold add endwise
  refine hA.eval fun a ha => hB.eval fun b hb => ?_
  have h1 := has_span (commonExponent p a b) ha.1 ha.2
  have h2 := has_span (commonExponent p a b) hb.1 hb.2
  simp only [strictInt_eq, encloses_some_iff, Has, Int.cast_add, add_mul]
  exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

theorem encloses_max (hA : Encloses A x) (hB : Encloses B y) : Encloses (endwise p max A B) (max x y) :=
  hA.eval fun a ha => hB.eval fun b hb => by
    have h1 := has_span (commonExponent p a b) ha.1 ha.2
    have h2 := has_span (commonExponent p a b) hb.1 hb.2
    simp only [strictInt_eq, encloses_some_iff, Has, Int.cast_max, max_mul_of_nonneg _ _ (two_zpow_pos _).le]
    exact ⟨max_le_max h1.1 h2.1, max_le_max h1.2 h2.2⟩

/-- Everything from the lower end of `A` to the upper end of `B`. -/
def between (A B : Enclosure) : Enclosure :=
  eval A fun a => eval B fun b => strictInt (commonExponent p a b) fun e => some (span a b e)

theorem encloses_between (hA : Encloses A x) (hB : Encloses B y) (h1 : x ≤ z) (h2 : z ≤ y) :
    Encloses (between p A B) z :=
  hA.eval fun a ha => hB.eval fun b hb => by
    rw [strictInt_eq]; exact encloses_some (has_span _ (ha.1.trans h1) (h2.trans hb.2))

def trim (A : Enclosure) : Enclosure := eval A fun a => strictNat (Nat.shiftRight a.magnitude p) fun m =>
  cond (Nat.beq m 0) (some a) (strictInt (a.e + .ofNat (bits m)) fun e => some (span a a e))

theorem encloses_trim (h : Encloses A x) : Encloses (trim p A) x := h.eval fun a ha => by
  rw [strictNat_eq, strictInt_eq]
  cases Nat.beq (Nat.shiftRight a.magnitude p) 0
  · rw [Bool.cond_false]; exact encloses_some (has_span _ ha.1 ha.2)
  · exact encloses_some ha

def mul (A B : Enclosure) : Enclosure := trim p <| eval A fun a => eval B fun b =>
  if 0 ≤ a.lo ∧ 0 ≤ b.lo then some ⟨a.lo * b.lo, a.hi * b.hi, a.e + b.e⟩
  else some ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
    max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)), a.e + b.e⟩

private theorem mul_between (c : ℝ) (h1 : x ≤ z) (h2 : z ≤ y) :
    min (c * x) (c * y) ≤ c * z ∧ c * z ≤ max (c * x) (c * y) := by
  rcases le_total 0 c with h | h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h1 h), le_max_of_le_right (mul_le_mul_of_nonneg_left h2 h)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h2 h), le_max_of_le_left (mul_le_mul_of_nonpos_left h1 h)⟩

theorem encloses_mul (hA : Encloses A x) (hB : Encloses B y) : Encloses (mul p A B) (x * y) :=
  encloses_trim p <| hA.eval fun a ha => hB.eval fun b hb => by
    obtain ⟨s, s1, s2, rfl⟩ := has_iff.1 ha
    obtain ⟨t, t1, t2, rfl⟩ := has_iff.1 hb
    have e : s * 2 ^ a.e * (t * 2 ^ b.e) = s * t * 2 ^ (a.e + b.e) := by rw [zpow_add₀ two_ne_zero, mul_mul_mul_comm]
    split_ifs with h
    · have a0 : (0 : ℝ) ≤ a.lo := by exact_mod_cast h.1
      have b0 : (0 : ℝ) ≤ b.lo := by exact_mod_cast h.2
      refine encloses_some (has_iff.2 ⟨s * t, ?_, ?_, e⟩) <;> simp only [Int.cast_mul]
      · exact mul_le_mul s1 t1 b0 (a0.trans s1)
      · exact mul_le_mul s2 t2 (b0.trans t1) (a0.trans (s1.trans s2))
    · have hs := mul_between t s1 s2
      simp only [mul_comm t] at hs
      refine encloses_some (has_iff.2 ⟨s * t, ?_, ?_, e⟩) <;> simp only [Int.cast_mul, Int.cast_min, Int.cast_max]
      · exact (min_le_min (mul_between _ t1 t2).1 (mul_between _ t1 t2).1).trans hs.1
      · exact hs.2.trans (max_le_max (mul_between _ t1 t2).2 (mul_between _ t1 t2).2)

def invOfPos (A : Enclosure) : Enclosure := eval A fun a => strictNat (p + bits a.magnitude) fun k =>
  if 0 < a.lo then some ⟨.ofNat (2 ^ k) / a.hi, -(-.ofNat (2 ^ k) / a.lo), -a.e - .ofNat k⟩ else none

theorem encloses_invOfPos (h : Encloses A x) : Encloses (invOfPos p A) x⁻¹ := h.eval fun a ha => by
  obtain ⟨t, t1, t2, rfl⟩ := has_iff.1 ha
  rw [strictNat_eq]
  generalize p + bits a.magnitude = k
  refine encloses_guard fun h0 => ?_
  have h0 : (0 : ℝ) < a.lo := by exact_mod_cast h0
  have ht := h0.trans_le t1
  have hd (m n : ℤ) (hn : (0 : ℝ) < n) : ((m / n : ℤ) : ℝ) ≤ m / n :=
    (le_div_iff₀ hn).2 (by exact_mod_cast Int.ediv_mul_le m (b := n) (by exact_mod_cast hn.ne'))
  have hk : ((Int.ofNat (2 ^ k) : ℤ) : ℝ) = 2 ^ k := by simp
  refine encloses_some (has_iff.2 ⟨2 ^ k / t, (hd _ _ (ht.trans_le t2)).trans ?_, ?_, ?_⟩)
  · rw [hk]; exact div_le_div_of_nonneg_left (by positivity) ht t2
  · have := hd (-.ofNat (2 ^ k)) _ h0
    rw [Int.cast_neg, hk, neg_div] at this
    simp only [Int.cast_neg]
    linarith [div_le_div_of_nonneg_left (a := (2 : ℝ) ^ k) (by positivity) h0 t1]
  · show _ = _ * (2 : ℝ) ^ (-a.e - (k : ℤ))
    have := two_zpow_pos a.e
    rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast]
    field_simp

def inv (A : Enclosure) : Enclosure := eval A fun a =>
  if 0 < a.lo then invOfPos p (some a) else neg (invOfPos p (neg (some a)))

theorem encloses_inv (h : Encloses A x) : Encloses (inv p A) x⁻¹ := h.eval fun a ha => by
  split
  · exact encloses_invOfPos p (encloses_some ha)
  · simpa only [inv_neg, neg_neg] using encloses_neg (encloses_invOfPos p (encloses_neg (encloses_some ha)))

def absolute (A : Enclosure) : Enclosure := eval A fun a =>
  if 0 ≤ a.lo then some a else some ⟨max 0 (-a.hi), max (-a.lo) a.hi, a.e⟩

theorem Interval.Has.nonneg {a : Interval} (h : a.Has x) (h0 : 0 ≤ a.lo) : 0 ≤ x :=
  (mul_nonneg (by exact_mod_cast h0) (two_zpow_pos _).le).trans h.1

theorem Interval.Has.pos {a : Interval} (h : a.Has x) (h0 : 0 < a.lo) : 0 < x :=
  (mul_pos (by exact_mod_cast h0) (two_zpow_pos _)).trans_le h.1

theorem encloses_abs (h : Encloses A x) : Encloses (absolute A) |x| := h.eval fun a ha => by
  split_ifs with h0
  · rwa [abs_of_nonneg (ha.nonneg h0), encloses_some_iff]
  · obtain ⟨t, t1, t2, rfl⟩ := has_iff.1 ha
    refine encloses_some (has_iff.2 ⟨|t|, ?_, ?_, by rw [abs_mul, abs_of_pos (two_zpow_pos _)]⟩) <;>
      simp only [Int.cast_max, Int.cast_neg, Int.cast_zero]
    · exact max_le (abs_nonneg t) (by linarith [neg_abs_le t])
    · exact abs_le.2 ⟨by linarith [le_max_left (-a.lo : ℝ) a.hi], le_max_of_le_right t2⟩

/-- Square and multiply, for an exponent of at most the given number of bits. -/
def powBits (A : Enclosure) : ℕ → ℕ → Enclosure
  | 0, n => if n = 0 then ofInt 1 else none
  | k + 1, n => strictNat n fun n => if n = 1 then A else eval (absolute (powBits A k (n / 2))) fun b =>
    if n % 2 = 0 then mul p (some b) (some b) else mul p (mul p (some b) (some b)) A

theorem encloses_powBits (h : Encloses A x) (k n : ℕ) : Encloses (powBits p A k n) (x ^ n) := by
  induction k generalizing n with
  | zero => exact encloses_guard fun hn => by rw [hn, pow_zero]; exact encloses_one
  | succ k ih =>
    rw [powBits, strictNat_eq]
    by_cases h1 : n = 1
    · rwa [ite_eq_left h1, h1, pow_one]
    rw [ite_eq_right h1]
    refine (encloses_abs (ih (n / 2))).eval fun b hb => ?_
    have h2 := encloses_mul p (encloses_some hb) (encloses_some hb)
    rw [abs_mul_abs_self, ← pow_add] at h2
    split
    · rwa [show n / 2 + n / 2 = n by omega] at h2
    · have := encloses_mul p h2 h
      rwa [← pow_succ, show n / 2 + n / 2 + 1 = n by omega] at this

def pow (A : Enclosure) (n : ℕ) : Enclosure :=
  eval A fun a => strictNat (bits n) fun k => strictNat (p + k) fun q => powBits q (some a) k n

theorem encloses_pow (h : Encloses A x) (n : ℕ) : Encloses (pow p A n) (x ^ n) := h.eval fun a ha => by
  simp only [strictNat_eq]; exact encloses_powBits _ (encloses_some ha) _ _

/-! ## Square roots: Newton's method proposes, and squaring checks -/

def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => strictNat (Nat.div (Nat.add r (Nat.div n r)) 2) (newton n k)

def roughSqrt (n : ℕ) : ℕ := newton n 11 (Nat.pow 2 (bits n / 2))

def squareRoot (A : Enclosure) : Enclosure := eval A fun a => strictInt (a.top / 2 - .ofNat p) fun e =>
  strictNat (span a a (2 * e)).lo.toNat fun m => strictNat (span a a (2 * e)).hi.toNat fun n =>
  strictNat (strictNat (roughSqrt m) fun r => if r * r ≤ m then r else r - 1) fun l =>
  strictNat (strictNat (roughSqrt n) fun r => if n ≤ r * r then r else r + 1) fun h =>
    if l * l ≤ m ∧ n ≤ h * h then some ⟨l, h, e⟩ else none

theorem encloses_sqrt (h : Encloses A x) : Encloses (squareRoot p A) √x := h.eval fun a ha => by
  have key (m n e : ℤ) (l h : ℕ) (H : Has ⟨m, n, 2 * e⟩ x) (hl : l * l ≤ m.toNat) (hh : n.toNat ≤ h * h) :
      Has ⟨l, h, e⟩ √x := by
    have he := two_zpow_pos e
    have hsq (l : ℕ) : (((l : ℤ) : ℝ) * 2 ^ e) ^ 2 = (((l * l : ℕ) : ℤ) : ℝ) * 2 ^ (2 * e) := by
      rw [two_mul, zpow_add₀ two_ne_zero]; push_cast; ring
    constructor
    · rcases l.eq_zero_or_pos with rfl | l0
      · simp
      have := Nat.mul_pos l0 l0
      exact le_sqrt_of_sq_le ((hsq l).le.trans
        ((mul_le_mul_of_nonneg_right (Int.cast_le.2 (by simp only; omega)) (two_zpow_pos _).le).trans H.1))
    · exact sqrt_le_iff.2 ⟨mul_nonneg (by simp) he.le, H.2.trans
        ((mul_le_mul_of_nonneg_right (Int.cast_le.2 (by simp only; omega)) (two_zpow_pos _).le).trans (hsq h).ge)⟩
  rw [strictInt_eq, strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq]
  exact encloses_guard fun hc => encloses_some (key _ _ _ _ _ (has_span _ ha.1 ha.2) hc.1 hc.2)

/-! ## The exponential and the logarithm, by repeated squaring

`exp x` is close to `(1 + x / 2 ^ k) ^ 2 ^ k`, and `2 ^ k * logb 2 x` is close to the binary length of `x ^ 2 ^ k`. -/

/-- Squares `m * 2 ^ e` repeatedly, keeping about `q` bits, and rounding down (`u = 0`) or up (`u = 1`). -/
def squarings (u q : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, m, e => (m, e)
  | k + 1, m, e => strictNat (Nat.add q (Nat.shiftRight (Nat.mul m m) (Nat.add q q).succ)) fun s =>
    strictNat (Nat.add (Nat.shiftRight (Nat.mul m m) s) u) fun m => strictNat (Nat.add (Nat.add e e) s) fun e =>
      squarings u q k m e

theorem squarings_succ (u q k m e : ℕ) :
    ∃ s, squarings u q (k + 1) m e = squarings u q k (m * m / 2 ^ s + u) (e + e + s) :=
  ⟨_, by simp only [squarings, strictNat_eq, ← Nat.shiftRight_eq_div_pow]; rfl⟩

theorem squarings_le (q k m e : ℕ) : (squarings 0 q k m e).1 * 2 ^ (squarings 0 q k m e).2 ≤ (m * 2 ^ e) ^ 2 ^ k := by
  induction k generalizing m e with
  | zero => simp [squarings]
  | succ k ih =>
    obtain ⟨s, hs⟩ := squarings_succ 0 q k m e
    rw [hs, pow_succ' 2 k, pow_mul]
    refine (ih _ _).trans (Nat.pow_le_pow_left ?_ _)
    have := Nat.mul_le_mul_right (2 ^ e * 2 ^ e) (Nat.div_mul_le_self (m * m) (2 ^ s))
    generalize m * m / 2 ^ s = r at *
    exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))

theorem le_squarings (q k m e : ℕ) : (m * 2 ^ e) ^ 2 ^ k ≤ (squarings 1 q k m e).1 * 2 ^ (squarings 1 q k m e).2 := by
  induction k generalizing m e with
  | zero => simp [squarings]
  | succ k ih =>
    obtain ⟨s, hs⟩ := squarings_succ 1 q k m e
    rw [hs, pow_succ' 2 k, pow_mul]
    refine (Nat.pow_le_pow_left ?_ _).trans (ih _ _)
    have := Nat.mul_le_mul_right (2 ^ e * 2 ^ e) (Nat.lt_mul_div_succ (m * m) (Nat.two_pow_pos s)).le
    generalize m * m / 2 ^ s = r at *
    exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))

/-- A number just below (`u = 0`) or above (`u = 1`) the power `(m * 2 ^ e) ^ 2 ^ k`. -/
def powerBound (u k m : ℕ) (e : ℤ) : Enclosure :=
  strictNat (m * 2 ^ (k + 8)) fun m => strictNat (bits m - 1) fun q => match squarings u q k m 0 with
    | (r, f) => some ⟨r, r, (f : ℤ) + (e - (k + 8 : ℕ)) * (2 ^ k : ℕ)⟩

theorem powerBound_spec (k m : ℕ) (e : ℤ) :
    (∃ y, Encloses (powerBound 0 k m e) y ∧ y ≤ ((m : ℝ) * 2 ^ e) ^ 2 ^ k) ∧
      ∃ y, Encloses (powerBound 1 k m e) y ∧ ((m : ℝ) * 2 ^ e) ^ 2 ^ k ≤ y := by
  have h1 (u : ℕ) : ∃ q, Encloses (powerBound u k m e)
      (((squarings u q k (m * 2 ^ (k + 8)) 0).1 * 2 ^ (squarings u q k (m * 2 ^ (k + 8)) 0).2 : ℕ) *
        2 ^ ((e - (k + 8 : ℕ)) * (2 ^ k : ℕ))) := by
    refine ⟨bits (m * 2 ^ (k + 8)) - 1, ?_⟩
    simp only [powerBound, strictNat_eq, encloses_some_iff, Has]
    rw [zpow_add₀ two_ne_zero, zpow_natCast, Nat.cast_mul, Int.cast_natCast, Nat.cast_pow 2 (Prod.snd _), Nat.cast_ofNat,
      mul_assoc]
    exact ⟨le_rfl, le_rfl⟩
  have h2 : ((m : ℝ) * 2 ^ e) ^ 2 ^ k =
      ((m * 2 ^ (k + 8) * 2 ^ 0) ^ 2 ^ k : ℕ) * 2 ^ ((e - (k + 8 : ℕ)) * (2 ^ k : ℕ)) := by
    rw [zpow_mul, zpow_natCast, Nat.cast_pow, ← mul_pow, zpow_sub₀ two_ne_zero, zpow_natCast]
    congr 1
    push_cast
    field_simp
  obtain ⟨q0, hq0⟩ := h1 0
  obtain ⟨q1, hq1⟩ := h1 1
  rw [h2]
  exact ⟨⟨_, hq0, mul_le_mul_of_nonneg_right (Nat.cast_le.2 (squarings_le _ _ _ _)) (two_zpow_pos _).le⟩,
    _, hq1, mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_squarings _ _ _ _)) (two_zpow_pos _).le⟩

theorem Interval.Has.powerBounds {a : Interval} (h : a.Has x) (h0 : 0 ≤ a.lo) (k : ℕ) : ∃ y z,
    Encloses (powerBound 0 k a.lo.toNat a.e) y ∧ Encloses (powerBound 1 k a.hi.toNat a.e) z ∧
      y ≤ x ^ 2 ^ k ∧ x ^ 2 ^ k ≤ z := by
  obtain ⟨y, hy, h1⟩ := (powerBound_spec k a.lo.toNat a.e).1
  obtain ⟨z, hz, h2⟩ := (powerBound_spec k a.hi.toNat a.e).2
  have he := (two_zpow_pos a.e).le
  refine ⟨y, z, hy, hz, h1.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) he) (le_trans ?_ h.1) _),
    (pow_le_pow_left₀ (h.nonneg h0) (h.2.trans ?_) _).trans h2⟩ <;>
  · refine mul_le_mul_of_nonneg_right ?_ he
    rw [← Int.cast_natCast, Int.cast_le]; omega

def exponential (A : Enclosure) : Enclosure := eval A fun a => strictNat (p + 2 * a.top.toNat) fun k =>
  strictNat (p + k) fun q => eval (some ⟨a.lo, a.hi, a.e - k⟩) fun y =>
  eval (add q (ofInt 1) (some y)) fun l => eval (add q (ofInt 1) (neg (some y))) fun h =>
    if 0 ≤ l.lo ∧ 0 < h.lo then eval (inv q (some h)) fun h =>
      if 0 ≤ h.lo then between p (powerBound 0 k l.lo.toNat l.e) (powerBound 1 k h.hi.toNat h.e) else none
    else none

theorem encloses_exp (h : Encloses A x) : Encloses (exponential p A) (exp x) := h.eval fun a ha => by
  simp only [strictNat_eq]
  generalize p + 2 * a.top.toNat = k
  have hy : Has ⟨a.lo, a.hi, a.e - k⟩ (x / 2 ^ k) := by
    simp only [Has, zpow_sub₀ (two_ne_zero (α := ℝ)), zpow_natCast, ← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right ha.1 (by positivity), div_le_div_of_nonneg_right ha.2 (by positivity)⟩
  have e : exp x = exp (x / 2 ^ k) ^ 2 ^ k := by
    rw [← exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
  rw [e]
  generalize x / 2 ^ k = t at hy
  refine (encloses_some hy).eval fun y hy => (encloses_add _ encloses_one (encloses_some hy)).eval fun l hl =>
    (encloses_add _ encloses_one (encloses_neg (encloses_some hy))).eval fun h hh => encloses_guard fun h0 =>
    (encloses_inv _ (encloses_some hh)).eval fun i hi => encloses_guard fun i0 => ?_
  obtain ⟨u, -, hu, -, h1, -⟩ := hl.powerBounds h0.1 k
  obtain ⟨-, v, -, hv, -, h2⟩ := hi.powerBounds i0 k
  refine encloses_between p hu hv (h1.trans (pow_le_pow_left₀ (hl.nonneg h0.1) (by linarith [add_one_le_exp t]) _))
    ((pow_le_pow_left₀ (exp_pos t).le ?_ _).trans h2)
  rw [← inv_inv (exp t), ← exp_neg]
  exact inv_anti₀ (hh.pos h0.2) (by linarith [add_one_le_exp (-t)])

def logTwo (A : Enclosure) : Enclosure := eval A fun a =>
  if 0 < a.lo then eval (powerBound 0 p a.lo.toNat a.e) fun l => eval (powerBound 1 p a.hi.toNat a.e) fun h =>
    strictNat (bits l.lo.toNat - 1) fun i => strictNat (bits h.hi.toNat) fun j =>
      if (2 ^ i : ℕ) ≤ l.lo ∧ h.hi ≤ (2 ^ j : ℕ) then some ⟨i + l.e, j + h.e, -p⟩ else none
  else none

theorem encloses_logTwo (h : Encloses A x) : Encloses (logTwo p A) (logb 2 x) :=
  h.eval fun a ha => encloses_guard fun h0 => by
    obtain ⟨u, v, hu, hv, h1, h2⟩ := ha.powerBounds h0.le p
    have hx : 0 < x ^ 2 ^ p := pow_pos (ha.pos h0) _
    refine hu.eval fun l hl => hv.eval fun h hh => ?_
    simp only [strictNat_eq]
    refine encloses_guard fun hc => encloses_some (has_iff.2 ⟨logb 2 (x ^ 2 ^ p), ?_, ?_, ?_⟩)
    · rw [le_logb_iff_rpow_le one_lt_two hx, rpow_intCast, zpow_add₀ two_ne_zero, zpow_natCast]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.1) (two_zpow_pos _).le).trans (hl.1.trans h1)
    · rw [logb_le_iff_le_rpow one_lt_two hx, rpow_intCast, zpow_add₀ two_ne_zero, zpow_natCast]
      exact (h2.trans hh.2).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.2) (two_zpow_pos _).le)
    · rw [logb_pow, zpow_neg, zpow_natCast]; push_cast; field_simp

end Shared.Numerical
