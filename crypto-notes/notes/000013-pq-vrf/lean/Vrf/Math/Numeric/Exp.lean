import Vrf.Math.Numeric.Fix
/-! # Enclosures of `exp`, `log` and `π` -/
noncomputable section
namespace Vrf.Numeric
open Real Finset
open Nat (add mul div succ ble log2)

/-- Horner's rule for the series of `exp (z/3^w)` on the scale `3^w`, with `u` added at each step. -/
def series (w z u n : ℕ) : ℕ → ℕ := n.rec (fun s => s) fun k ih s =>
  force (add (add (unit w) u) (div (mul s z) (mul (unit w) (succ k)))) ih
def cubes (w u k : ℕ) : ℕ → ℕ := k.rec (fun s => s) fun _ ih s =>
  force (add (div (mul (mul s s) s) (mul (unit w) (unit w))) u) ih
/-- A bound on `3^(p + k + 12) exp (z/3^p)`, from below at `u = 0` and from above at `u = 1`, by dividing by three `k` times. -/
def expAt (p z u : ℕ) {α : Type} (c : ℕ → ℕ → α) : α :=
  force (two (log2 p / 2)) fun r => force ((log2 (div z (unit p)) + 1) * 7 / 11 + 1 + r) fun k => force (p + k + 12) fun w =>
    force (mul z (unit 12)) fun y => force (cubes w u k (series w y u (w / r + 2) (mul (succ u) (unit w)))) fun s => c w s
def expLo (p : ℕ) (x : ℤ) : ℕ := Int.rec (fun z => expAt p z 0 fun w s => div s (unit (w - p)))
  (fun z => cond (ble (2 * p * unit p) z) 0 (expAt p (succ z) 1 fun w s => div (unit (p + w)) s)) x
def expHi (p : ℕ) (x : ℤ) : ℕ := Int.rec (fun z => cond (ble z 0) (unit p) (expAt p z 1 fun w s => succ (div s (unit (w - p)))))
  (fun z => cond (ble (2 * p * unit p) z) 1 (expAt p (succ z) 0 fun w s => succ (div (unit (p + w)) (max s (unit w))))) x

theorem le_div_succ (a : ℕ) {d : ℕ} (h : 0 < d) : (a : ℝ) / d ≤ (a / d : ℕ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast h)]; exact_mod_cast ((Nat.lt_div_mul_add h).le.trans_eq (by ring) : a ≤ (a / d + 1) * d)
theorem series_succ (w z u n s : ℕ) : series w z u (n + 1) s = series w z u n (3 ^ w + u + s * z / (3 ^ w * (n + 1))) := force_eq _ _
theorem cubes_succ (w u k s : ℕ) : cubes w u (k + 1) s = cubes w u k (s * s * s / (3 ^ w * 3 ^ w) + u) := force_eq _ _
theorem series_lo (w z : ℕ) : ∀ (n s : ℕ) (x : ℝ), s ≤ 3 ^ w * x →
    series w z 0 n s ≤ 3 ^ w * (∑ m ∈ range n, (z / 3 ^ w : ℝ) ^ m / m.factorial + x * (z / 3 ^ w) ^ n / n.factorial)
  | 0, _, _, h => by simpa [series] using h
  | n + 1, s, x, h => by
    have := I.P w
    rw [series_succ, add_zero]
    refine (series_lo w z n _ (1 + x * (z / 3 ^ w) / (n + 1)) ?_).trans (le_of_eq ?_)
    · have a := Nat.cast_div_le (α := ℝ) (m := s * z) (n := 3 ^ w * (n + 1))
      have b : ((s * z : ℕ) : ℝ) / (3 ^ w * (n + 1) : ℕ) ≤ 3 ^ w * (x * (z / 3 ^ w) / (n + 1)) := by
        push_cast
        calc _ ≤ 3 ^ w * x * z / (3 ^ w * (n + 1)) := by gcongr
          _ = _ := by field_simp
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith
    · generalize (z / 3 ^ w : ℝ) = y
      rw [sum_range_succ, Nat.factorial_succ]; push_cast; field_simp; ring
theorem series_hi (w z : ℕ) : ∀ (n s : ℕ) (x : ℝ), 3 ^ w * x ≤ s →
    3 ^ w * (∑ m ∈ range n, (z / 3 ^ w : ℝ) ^ m / m.factorial + x * (z / 3 ^ w) ^ n / n.factorial) ≤ series w z 1 n s
  | 0, _, _, h => by simpa [series] using h
  | n + 1, s, x, h => by
    have := I.P w
    rw [series_succ]
    refine (series_hi w z n _ (1 + x * (z / 3 ^ w) / (n + 1)) ?_).trans' (le_of_eq ?_)
    · have a := le_div_succ (s * z) (d := 3 ^ w * (n + 1)) (by positivity)
      have b : 3 ^ w * (x * (z / 3 ^ w) / (n + 1)) ≤ ((s * z : ℕ) : ℝ) / (3 ^ w * (n + 1) : ℕ) := by
        push_cast
        calc _ = 3 ^ w * x * z / (3 ^ w * (n + 1)) := by field_simp
          _ ≤ _ := by gcongr
      rw [mul_add, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; linarith
    · generalize (z / 3 ^ w : ℝ) = y
      rw [sum_range_succ, Nat.factorial_succ]; push_cast; field_simp; ring
theorem cubes_lo (w : ℕ) : ∀ (k s : ℕ) (x : ℝ), s ≤ 3 ^ w * x → cubes w 0 k s ≤ 3 ^ w * x ^ 3 ^ k
  | 0, _, _, h => by simpa [cubes] using h
  | k + 1, s, x, h => by
    rw [pow_succ' 3 k, pow_mul, cubes_succ, add_zero]
    refine cubes_lo w k _ _ (Nat.cast_div_le.trans ?_)
    have c := pow_le_pow_left₀ (Nat.cast_nonneg _) h 3
    push_cast
    rw [div_le_iff₀ (by positivity)]; exact (c.trans_eq (by ring)).trans_eq' (by ring)
theorem cubes_hi (w : ℕ) : ∀ (k s : ℕ) (x : ℝ), 0 ≤ x → 3 ^ w * x ≤ s → 3 ^ w * x ^ 3 ^ k ≤ cubes w 1 k s
  | 0, _, _, _, h => by simpa [cubes] using h
  | k + 1, s, x, hx, h => by
    rw [pow_succ' 3 k, pow_mul, cubes_succ]
    refine cubes_hi w k _ _ (by positivity) ?_
    have c := pow_le_pow_left₀ (by positivity) h 3
    rw [Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (le_div_succ _ (by positivity))
    push_cast
    rw [le_div_iff₀ (by positivity)]; exact (c.trans_eq (by ring)).trans_eq' (by ring)
theorem exp_split (p z k : ℕ) : exp (z / 3 ^ p) = exp ((mul z (unit 12) : ℕ) / 3 ^ (p + k + 12)) ^ 3 ^ k := by
  rw [← exp_nat_mul, Nat.mul_eq, unit_eq]; congr 1; push_cast; field_simp; ring
theorem expAt_lo (p z : ℕ) {α : Type} (c : ℕ → ℕ → α) : ∃ w s : ℕ, expAt p z 0 c = c w s ∧ p ≤ w ∧ s ≤ 3 ^ w * exp (z / 3 ^ p) := by
  refine ⟨_, _, by simp only [expAt, force_eq]; rfl, by omega, ?_⟩
  generalize (log2 (div z (unit p)) + 1) * 7 / 11 + 1 + two (log2 p / 2) = k
  rw [exp_split p z k]
  generalize mul z (unit 12) = y
  refine cubes_lo _ _ _ _ ((series_lo _ _ _ _ 1 (by simp)).trans ?_)
  gcongr
  rw [one_mul, ← sum_range_succ fun m => (y / 3 ^ (p + k + 12) : ℝ) ^ m / m.factorial]
  exact sum_le_exp_of_nonneg (by positivity) _
theorem le_series {w z : ℕ} (h : z ≤ 3 ^ w) (n : ℕ) : 3 ^ w * exp (z / 3 ^ w) ≤ series w z 1 (n + 2) (mul (succ 1) (unit w)) := by
  refine le_trans ?_ (series_hi w z (n + 2) _ 2 (by simp [mul_comm]))
  have y1 : (z / 3 ^ w : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast h
  have y0 : 0 ≤ (z / 3 ^ w : ℝ) := by positivity
  generalize (z / 3 ^ w : ℝ) = y at *
  refine mul_le_mul_of_nonneg_left ((exp_bound' y0 y1 (n := n + 2) (by omega)).trans (add_le_add le_rfl ?_)) (I.P w).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ y ^ (n + 2) * (n + 2).factorial := by positivity
  push_cast; nlinarith [mul_nonneg this (Nat.cast_nonneg (α := ℝ) n)]
theorem two_pow_le (l : ℕ) : 2 ^ l ≤ 3 ^ (l * 7 / 11 + 1) := by
  refine (Nat.pow_le_pow_iff_left (n := 11) (by omega)).1 ?_
  calc (2 ^ l) ^ 11 = (2 ^ 11) ^ l := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (3 ^ 7) ^ l := Nat.pow_le_pow_left (by norm_num) l
    _ ≤ _ := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right three_pos (by omega)
theorem expAt_hi (p z : ℕ) {α : Type} (c : ℕ → ℕ → α) : ∃ w s : ℕ, expAt p z 1 c = c w s ∧ p ≤ w ∧ 3 ^ w * exp (z / 3 ^ p) ≤ s := by
  refine ⟨_, _, by simp only [expAt, force_eq]; rfl, by omega, ?_⟩
  have hk : z ≤ 3 ^ (p + ((log2 (div z (unit p)) + 1) * 7 / 11 + 1 + two (log2 p / 2))) := by
    rw [pow_add]
    refine (Nat.lt_mul_div_succ z (b := 3 ^ p) (by positivity)).le.trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.succ_le_of_lt Nat.lt_log2_self).trans ((two_pow_le _).trans (Nat.pow_le_pow_right three_pos (Nat.le_add_right _ _)))
  generalize (log2 (div z (unit p)) + 1) * 7 / 11 + 1 + two (log2 p / 2) = k at hk
  rw [exp_split p z k]
  have : mul z (unit 12) ≤ 3 ^ (p + k + 12) := by
    rw [Nat.pow_add 3 (p + k) 12]; exact Nat.mul_le_mul_right (3 ^ 12) hk
  generalize mul z (unit 12) = y at this
  exact cubes_hi _ _ _ _ (exp_pos _).le (le_series this _)
theorem negSucc_div (p z : ℕ) : ((Int.negSucc z : ℤ) / 3 ^ p : ℝ) = -((succ z : ℕ) / 3 ^ p) := by
  rw [Int.cast_negSucc, neg_div]
theorem expLo_le (p : ℕ) (x : ℤ) : (expLo p x : ℝ) ≤ exp (x / 3 ^ p) * 3 ^ p := by
  have := I.P p
  cases x with
  | ofNat z =>
    obtain ⟨w, s, e, h, b⟩ := expAt_lo p z fun w s => div s (unit (w - p))
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [expLo, e, Nat.add_sub_cancel_left, Int.ofNat_eq_natCast, Int.cast_natCast]
    refine Nat.cast_div_le.trans ?_
    rw [unit_eq]; push_cast
    rw [div_le_iff₀ (I.P v)]; exact b.trans (le_of_eq (by ring))
  | negSucc z =>
    obtain ⟨w, s, e, h, b⟩ := expAt_hi p (succ z) fun w s => div (unit (p + w)) s
    simp only [expLo, e, Bool.cond_eq_ite, negSucc_div, exp_neg]
    split_ifs
    · rw [Nat.cast_zero]; positivity
    · refine Nat.cast_div_le.trans ?_
      rw [unit_eq]; push_cast at b ⊢
      have := exp_pos ((z + 1) / 3 ^ p)
      calc _ ≤ 3 ^ (p + w) / (3 ^ w * exp ((z + 1) / 3 ^ p)) := by gcongr
        _ = _ := by field_simp; ring
theorem le_expHi (p : ℕ) (x : ℤ) : exp (x / 3 ^ p) * 3 ^ p ≤ (expHi p x : ℝ) := by
  have := I.P p
  cases x with
  | ofNat z =>
    obtain ⟨w, s, e, h, b⟩ := expAt_hi p z fun w s => succ (div s (unit (w - p)))
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [expHi, e, Bool.cond_eq_ite, Nat.ble_eq, Nat.le_zero]
    split_ifs with c
    · simp [c]
    simp only [Nat.add_sub_cancel_left, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_succ]
    refine le_trans ?_ (le_div_succ s (d := 3 ^ v) (by positivity))
    push_cast
    rw [le_div_iff₀ (I.P v)]; exact le_trans (le_of_eq (by ring)) b
  | negSucc z =>
    obtain ⟨w, s, e, h, b⟩ := expAt_lo p (succ z) fun w s => succ (div (unit (p + w)) (max s (unit w)))
    simp only [expHi, e, Bool.cond_eq_ite, negSucc_div, exp_neg]
    split_ifs with c
    · rw [Nat.ble_eq, unit_eq] at c
      have c : 2 * (p : ℝ) * 3 ^ p ≤ z := by exact_mod_cast c
      rw [Nat.cast_one, inv_mul_le_iff₀ (exp_pos _), mul_one]
      calc (3 : ℝ) ^ p ≤ exp 2 ^ p := by gcongr; linarith [add_one_le_exp 2]
        _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp, le_div_iff₀ this]; push_cast; linarith
    · have m0 : 0 < max s (unit w) := lt_max_of_lt_right (by simp)
      have x1 : 1 ≤ exp ((succ z : ℕ) / 3 ^ p) := one_le_exp (by positivity)
      have m : ((max s (unit w) : ℕ) : ℝ) ≤ 3 ^ w * exp ((succ z : ℕ) / 3 ^ p) := by
        rw [Nat.cast_max, unit_eq]; exact max_le b (by push_cast at x1 ⊢; exact le_mul_of_one_le_right (I.P w).le x1)
      refine le_trans ?_ ((le_div_succ (unit (p + w)) m0).trans_eq (Nat.cast_succ _).symm)
      have : (0 : ℝ) < (max s (unit w) : ℕ) := by exact_mod_cast m0
      rw [unit_eq (p + w), Nat.cast_pow, Nat.cast_ofNat]
      calc _ = 3 ^ (p + w) / (3 ^ w * exp ((succ z : ℕ) / 3 ^ p)) := by field_simp; ring
        _ ≤ _ := by gcongr

namespace I
def exp (p : ℕ) (a : I) : I := use a fun l h => of (.ofNat (expLo p l)) (.ofNat (expHi p h))
/-- Newton's steps towards `log (z/3^w)`. -/
def logGuess (w : ℕ) (z : ℤ) (n : ℕ) : ℤ → ℤ := n.rec (fun t => t) fun _ ih t =>
  forceZ (addZ t (subZ (down (mulZ z (.ofNat (expLo w (negZ t)))) w) (.ofNat (unit w)))) ih
/-- An enclosure of `log x` from any guess `t`: `t + 1 - e^t/x ≤ log x ≤ t + x e^(-t) - 1`. -/
def logNear (w : ℕ) (a : I) : I := now a fun a => forceZ (logGuess w a.lo (w.log2 + 2) 0) fun t =>
  hull (sub (add ⟨t, t⟩ (int w 1)) (div w (exp w ⟨t, t⟩) a)) (sub (add ⟨t, t⟩ (mul w a (exp w (neg ⟨t, t⟩)))) (int w 1))
/-- `log x = log (x 2^a/2^b) + (b - a) log 2` at `x = z/3^p`, on the scale `w`, with `l` for `log 2`. -/
def logAt (p w : ℕ) (l : I) (z : ℤ) : I := force (lg (unit p)) fun a => force (lg z.toNat) fun b =>
  add (logNear w (frac w (mulZ z (.ofNat (two a))) (Nat.mul (unit p) (two b)))) (mul w (int w (subZ (.ofNat b) (.ofNat a))) l)
/-- The logarithm of a positive interval. -/
def log (p : ℕ) (a : I) : I := use a fun lo hi => force (p + 20) fun w => now (logNear w (int w 2)) fun l =>
  coarse 20 (hull (logAt p w l lo) (logAt p w l hi))
/-- The series of `arctan (1/m)`, with a bound on the rest. -/
def atanAux (w m n : ℕ) : I := n.rec (int w 0) fun k ih => force k fun k =>
  add ih (frac w (cond (Nat.beq (Nat.mod k 2) 0) 1 (-1)) (Nat.mul (Nat.pow m (2 * k + 1)) (2 * k + 1)))
def atan (w m n : ℕ) : I := add (atanAux w m n) (hull (frac w (-2) (m ^ (2 * n + 1))) (frac w 2 (m ^ (2 * n + 1))))
/-- Machin's formula. -/
def pi (p : ℕ) : I := force (p + 10) fun w =>
  coarse 10 (sub (mul w (int w 16) (atan w 5 (w * 3 / 8 + 1))) (mul w (int w 4) (atan w 239 (w / 9 + 1))))

variable {p : ℕ} {a : I} {x : ℝ}
theorem mem_point (p : ℕ) (t : ℤ) : (⟨t, t⟩ : I).Mem p (t / 3 ^ p) := by simp [Mem]
theorem Mem.lo_le (ha : a.Mem p x) : a.lo / 3 ^ p ≤ x := (div_le_iff₀ (P p)).2 ha.1
theorem Mem.le_hi (ha : a.Mem p x) : x ≤ a.hi / 3 ^ p := (le_div_iff₀ (P p)).2 ha.2
theorem Mem.exp (ha : a.Mem p x) : (exp p a).Mem p (rexp x) := by
  have := P p
  simp only [I.exp, use_eq, of_eq, Mem, Int.ofNat_eq_natCast, Int.cast_natCast]
  exact ⟨(expLo_le _ _).trans (by gcongr; exact ha.lo_le), le_trans (by gcongr; exact ha.le_hi) (le_expHi _ _)⟩
theorem Mem.logNear (ha : a.Mem p x) (h : 0 < a.lo) : (logNear p a).Mem p (Real.log x) := by
  simp only [I.logNear, now_eq, forceZ_eq]
  generalize logGuess _ _ _ _ = t
  have ht := mem_point p t
  have one : (int p 1).Mem p 1 := by simpa using mem_int p 1
  have x0 := ha.pos h
  refine ((ht.add one).sub (ht.exp.div ha h)).hull ((ht.add (ha.mul ht.neg.exp)).sub one) ?_ ?_
  · generalize (t / 3 ^ p : ℝ) = s
    have := log_le_sub_one_of_pos (div_pos (exp_pos s) x0)
    rw [log_div (exp_pos s).ne' x0.ne', log_exp] at this; linarith
  · generalize (t / 3 ^ p : ℝ) = s
    have := log_le_sub_one_of_pos (mul_pos x0 (exp_pos (-s)))
    rw [log_mul x0.ne' (exp_pos _).ne', log_exp] at this; linarith
theorem mem_logAt (p v : ℕ) {l : I} (hl : l.Mem (v + 1) (Real.log 2)) {z : ℤ} (h : 0 < z) :
    (logAt p (v + 1) l z).Mem (v + 1) (Real.log (z / 3 ^ p)) := by
  simp only [logAt, force_eq, lg_eq, two_eq, subZ_eq, unit_eq, mulZ_eq, Nat.mul_eq, Int.ofNat_eq_natCast]
  have hb : 2 ^ z.toNat.log2 ≤ z.toNat := Nat.log2_self_le (by omega)
  have ha : 3 ^ p < 2 ^ ((3 ^ p).log2 + 1) := Nat.lt_log2_self
  generalize z.toNat.log2 = b at hb
  generalize (3 ^ p).log2 = a at ha
  have z0 : (0 : ℝ) < z := by exact_mod_cast h
  have lo : 0 < (frac (v + 1) (z * (2 ^ a : ℕ)) (3 ^ p * 2 ^ b)).lo := by
    simp only [frac, forceZ_eq, of_eq, lift_eq, Int.ofNat_eq_natCast]
    rw [divDown_eq _ (Int.natCast_pos.2 (by positivity))]
    refine Int.lt_of_lt_of_le Int.zero_lt_one ((Int.le_ediv_iff_mul_le (Int.natCast_pos.2 (by positivity))).2 ?_)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    have : 3 ^ p * 2 ^ b ≤ n * 2 ^ a * 3 ^ (v + 1) :=
      calc _ ≤ 2 ^ (a + 1) * n := Nat.mul_le_mul ha.le hb
        _ = n * 2 ^ a * (1 * 2) := by ring
        _ ≤ _ := by rw [pow_succ]; gcongr; exacts [Nat.one_le_pow _ _ three_pos, by omega]
    rw [one_mul]; exact_mod_cast this
  convert ((mem_frac (v + 1) _ (by positivity)).logNear lo).add ((mem_int (v + 1) ((b : ℤ) - a)).mul hl) using 1
  push_cast
  rw [log_div z0.ne' (P p).ne', log_div (by positivity) (by positivity), log_mul z0.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow 2, log_pow 2]; ring
theorem Mem.log (ha : a.Mem p x) (h : 0 < a.lo) : (log p a).Mem p (Real.log x) := by
  simp only [I.log, use_eq, force_eq, now_eq]
  have x0 := ha.pos h
  have l0 : (0 : ℝ) < a.lo := by exact_mod_cast h
  have hl := (mem_int (p + 20) 2).logNear (by simp [int])
  have h' : 0 < a.hi := by have := l0.trans_le (ha.1.trans ha.2); exact_mod_cast this
  exact Mem.coarse (s := 20) ((mem_logAt p (p + 19) (by simpa using hl) h).hull (mem_logAt p (p + 19) (by simpa using hl) h')
    (log_le_log (div_pos l0 (P p)) ha.lo_le) (log_le_log x0 ha.le_hi))
theorem mem_atanAux (w : ℕ) {m : ℕ} (hm : 0 < m) : ∀ n, (atanAux w m n).Mem w
    (∑ k ∈ range n, (-1) ^ k * (m : ℝ)⁻¹ ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
  | 0 => by simpa [atanAux] using mem_int w 0
  | n + 1 => by
    rw [sum_range_succ]
    have := (mem_atanAux w hm n).add (mem_frac w (cond (Nat.beq (Nat.mod n 2) 0) 1 (-1)) (d := m ^ (2 * n + 1) * (2 * n + 1)) (by positivity))
    convert this using 1
    · simp [atanAux]
    · congr 1
      rcases Nat.even_or_odd n with h | h
      · simp [h.neg_one_pow, nmod, Nat.even_iff.1 h]; field_simp
      · simp [h.neg_one_pow, nmod, Nat.odd_iff.1 h, Nat.beq]; field_simp
theorem mem_atan (w : ℕ) {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : (atan w m n).Mem w (arctan (m : ℝ)⁻¹) := by
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have y0 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
  have y1 : (m : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have s := Real.hasSum_arctan (x := (m : ℝ)⁻¹) (by rw [norm_eq_abs, abs_of_pos y0]; linarith)
  have t := (hasSum_nat_add_iff' n).2 s
  have g := (hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left ((m : ℝ)⁻¹ ^ (2 * n + 1))
  have b := t.norm_le_of_bounded g fun k => by
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_eq_abs, abs_of_pos y0, Real.norm_natCast]
    calc _ ≤ (m : ℝ)⁻¹ ^ (2 * (k + n) + 1) := div_le_self (by positivity) (by exact_mod_cast Nat.le_add_left _ _)
      _ = (m : ℝ)⁻¹ ^ (2 * n + 1) * ((m : ℝ)⁻¹ ^ k * (m : ℝ)⁻¹ ^ k) := by ring
      _ ≤ _ := by
        gcongr ?_ * ?_
        exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ y0.le (by linarith))).trans (by gcongr)
  rw [norm_eq_abs, abs_le] at b
  have d : 0 < m ^ (2 * n + 1) := by positivity
  have := (mem_atanAux w (by omega : 0 < m) n).add ((mem_frac w (-2) d).hull (mem_frac w 2 d)
    (b.1.trans' (le_of_eq (by push_cast; rw [inv_pow]; field_simp; norm_num))) (b.2.trans (le_of_eq (by push_cast; rw [inv_pow]; field_simp; norm_num))))
  rwa [add_sub_cancel] at this
theorem mem_pi (p : ℕ) : (pi p).Mem p π := by
  have := ((mem_int (p + 10) 16).mul (mem_atan _ (m := 5) (by omega) ((p + 10) * 3 / 8 + 1))).sub
    ((mem_int (p + 10) 4).mul (mem_atan _ (m := 239) (by omega) ((p + 10) / 9 + 1)))
  simp only [pi, force_eq]
  convert this.coarse using 1
  have := four_mul_arctan_inv_5_sub_arctan_inv_239
  push_cast; linarith
end I
end Vrf.Numeric
