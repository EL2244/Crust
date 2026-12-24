import Mathlib
/-! The rows of one three-term sum o = a + a' + m of w bits (a' is b here). -/
open Finset
namespace HashRowRounds
abbrev Bits := ℕ → ZMod 2
/-- f_(t-1), and 0 at t = 0 -/
def sh (f : Bits) (t : ℕ) : ZMod 2 := if t = 0 then 0 else f (t - 1)
/-- the integer with the low w bits f -/
def val (w : ℕ) (f : Bits) : ℕ := ∑ t ∈ range w, (f t).val * 2 ^ t
/-- the row E_n -/
def row (A B C P Q : Bits) (n : ℕ) : ZMod 2 := A n * B n + C n + (B n + 1) * P n * Q n + P (n + 1) * Q (n + 1)

variable (w : ℕ) (a b m o : Bits)
def r (t : ℕ) : ZMod 2 := o t + a t + b t + m t
/-- P with (a, m), Q with (b, m); 0 at t = 0 and from t = w on -/
def fP (t : ℕ) : ZMod 2 := if t < w then sh (fun i => a i + m i) t else 0
def fA (t : ℕ) : ZMod 2 := if t + 1 < w then o t + sh m t else 0
def fB (t : ℕ) : ZMod 2 := if t + 1 < w then r a b m o t else fP w a m t
def fC (t : ℕ) : ZMod 2 := if t + 1 < w then sh m t + m t + r a b m o t + r a b m o (t + 1) else r a b m o 0
def E : Bits := row (fA w m o) (fB w a b m o) (fC w a b m o) (fP w a m) (fP w b m)

/-- y = 2 maj(a, b, m) -/
def y : Bits := sh fun i => (a i + m i) * (b i + m i) + m i
def c (t : ℕ) : ZMod 2 := r a b m o t + y a b m t

lemma E_mid {t : ℕ} (h : t + 1 < w) :
    E w a b m o t = (o t + y a b m t) * r a b m o t + c a b m o t + c a b m o (t + 1) := by
  have h' : t < w := by omega
  simp only [E, row, fA, fB, fC, fP, c, y, sh, if_pos h, if_pos h', Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  split_ifs <;> ring

lemma E_top {t : ℕ} (h : t + 1 = w) : E w a b m o t = c a b m o 0 := by
  have h' : ¬ t + 1 < w := by omega
  have k : ∀ p q : ZMod 2, (p + 1) * p * q = 0 := by decide
  simp only [E, row, fA, fB, fC, if_neg h', k, c, y, sh, if_true]
  simp [fP, h']

lemma rows_iff (hw : 0 < w) : (∀ t < w, E w a b m o t = 0) ↔
    c a b m o 0 = 0 ∧ ∀ t, t + 1 < w → c a b m o (t + 1) = (o t + y a b m t) * r a b m o t + c a b m o t := by
  have k : ∀ u v : ZMod 2, u + v = 0 ↔ v = u := by decide
  constructor
  · intro h
    refine ⟨?_, fun t ht => ?_⟩
    · rw [← E_top w a b m o (t := w - 1) (by omega)]; exact h _ (by omega)
    · have := h t (by omega); rwa [E_mid w a b m o ht, k] at this
  · rintro ⟨h0, h⟩ t ht
    rcases Nat.lt_or_ge (t + 1) w with h1 | h1
    · rw [E_mid w a b m o h1, k]; exact h t h1
    · rw [E_top w a b m o (by omega), h0]

lemma step (a b m o y : ZMod 2) : a.val + b.val + m.val + ((o + a + b + m + y).val + y.val) =
    o.val + 2 * (((o + y) * (o + a + b + m) + (o + a + b + m + y)).val + ((a + m) * (b + m) + m).val) := by
  revert a b m o y; decide

lemma val_succ (n : ℕ) (f : Bits) : val (n + 1) f = val n f + (f n).val * 2 ^ n := sum_range_succ _ _

lemma val_lt (n : ℕ) (f : Bits) : val n f < 2 ^ n := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    have : (f n).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
    rw [val_succ, pow_succ]; nlinarith

lemma val_inj (n : ℕ) (f g : Bits) (h : val n f = val n g) : ∀ t < n, f t = g t := by
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    rw [val_succ, val_succ] at h
    have h1 := val_lt n f
    have h2 := val_lt n g
    have k : ∀ u : ZMod 2, u.val = 0 ∨ u.val = 1 := by decide
    have e : (f n).val = (g n).val ∧ val n f = val n g := by
      rcases k (f n) with u | u <;> rcases k (g n) with v | v <;> rw [u, v] at h <;> omega
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h3 | rfl
    · exact ih e.2 t h3
    · exact ZMod.val_injective 2 e.1

lemma next (n : ℕ) (h : val n a + val n b + val n m = val n o + 2 ^ n * ((c a b m o n).val + (y a b m n).val)) :
    val (n + 1) a + val (n + 1) b + val (n + 1) m = val (n + 1) o + 2 ^ (n + 1) *
      (((o n + y a b m n) * r a b m o n + c a b m o n).val + (y a b m (n + 1)).val) := by
  have s := step (a n) (b n) (m n) (o n) (y a b m n)
  have e : y a b m (n + 1) = (a n + m n) * (b n + m n) + m n := by simp [y, sh]
  simp only [val_succ, c, r, e, pow_succ] at *
  zify at *
  linear_combination h + 2 ^ n * s

lemma sound (hw : 0 < w) (h : ∀ t < w, E w a b m o t = 0) :
    val w o = (val w a + val w b + val w m) % 2 ^ w := by
  obtain ⟨h0, h⟩ := (rows_iff w a b m o hw).mp h
  have inv : ∀ n < w, val n a + val n b + val n m =
      val n o + 2 ^ n * ((c a b m o n).val + (y a b m n).val) := by
    intro n
    induction n with
    | zero => intro _; simp [val, h0, y, sh]
    | succ n ih => intro hn; rw [h n hn]; exact next a b m o n (ih (by omega))
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  rw [next a b m o n (inv n (by omega)), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (val_lt _ _)]

/-- true carries -/
def d : ℕ → ZMod 2
  | 0 => 0
  | t + 1 => (a t + b t + m t + d t) * (y a b m t + d t) + d t

/-- **One sum**: the w rows vanish iff o is the sum mod 2^w. -/
theorem block (hw : 0 < w) :
    (∀ t < w, E w a b m o t = 0) ↔ val w o = (val w a + val w b + val w m) % 2 ^ w := by
  refine ⟨sound w a b m o hw, fun h => ?_⟩
  let o' : Bits := fun t => a t + b t + m t + y a b m t + d a b m t
  have k1 : ∀ a b m y d : ZMod 2, a + b + m + y + d + a + b + m + y = d := by decide
  have k2 : ∀ a b m y d : ZMod 2,
      (a + b + m + d) * (y + d) + d = (a + b + m + y + d + y) * (a + b + m + y + d + a + b + m) + d := by decide
  have hc : ∀ t, c a b m o' t = d a b m t := fun t => k1 _ _ _ _ _
  have h' := (rows_iff w a b m o' hw).mpr ⟨hc 0, fun t _ => by rw [hc, hc]; exact k2 _ _ _ _ _⟩
  have e := val_inj w o o' (h.trans (sound w a b m o' hw h').symm)
  obtain ⟨g0, g⟩ := (rows_iff w a b m o' hw).mp h'
  refine (rows_iff w a b m o hw).mpr ⟨?_, fun t ht => ?_⟩
  · simpa only [c, r, e 0 hw] using g0
  · simpa only [c, r, e t (by omega), e (t + 1) ht] using g t ht
end HashRowRounds
