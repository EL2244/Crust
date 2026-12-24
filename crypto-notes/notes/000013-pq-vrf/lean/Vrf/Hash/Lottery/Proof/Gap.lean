import Common.Tools.StatDistBind
import Vrf.Hash.Lottery.Statement.Law
/-! # The gap in fixed point -/
noncomputable section
namespace Vrf.Hash.Lottery.Terms
open Classical Common
variable (T : Terms)
/-- 1 - p. -/
def q : ℝ := 1 - T.cap.real
theorem den_pos : (0 : ℝ) < T.cap.den := by exact_mod_cast T.cap.ok.2.1
theorem p_pos : 0 < T.cap.real := div_pos (by exact_mod_cast T.inside.1) T.den_pos
theorem q_pos : 0 < T.q := sub_pos.2 ((div_lt_one T.den_pos).2 (by exact_mod_cast T.inside.2))
theorem q_lt : T.q < 1 := by have := T.p_pos; unfold q; linarith
theorem epoch_pos : 0 < T.epoch := Nat.pos_of_dvd_of_pos T.cuts.2.1 (by have := T.places; omega)
theorem window_pos : 0 < T.window := by have := T.places; omega

/-- The number a is the real x times 2^256, rounded down with an error below d. -/
def Rounds (a : ℕ) (x : ℝ) (d : ℝ) : Prop := (a : ℝ) ≤ x * 2 ^ 256 ∧ x * 2 ^ 256 < a + d
theorem floor_div (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < (a / b : ℕ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_lt_iff₀ (by exact_mod_cast hb)]
  have := Nat.lt_mul_div_succ a hb
  rw [mul_comm]; exact_mod_cast this
theorem Rounds.mul {a b : ℕ} {x y d d' : ℝ} (h : Rounds a x d) (h' : Rounds b y d') (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hd : 0 ≤ d) : Rounds (a * b / 2 ^ 256) (x * y) (d + d' + 1) := by
  obtain ⟨f1, f2⟩ := floor_div (a * b) (2 ^ 256) (by positivity)
  unfold Rounds at *
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at f1 f2
  generalize ((a * b / 2 ^ 256 : ℕ) : ℝ) = c at *
  have hN : (0 : ℝ) < 2 ^ 256 := by positivity
  generalize (2 : ℝ) ^ 256 = N at *
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  rw [le_div_iff₀ hN] at f1; rw [div_lt_iff₀ hN] at f2
  constructor
  · refine le_of_mul_le_mul_right (f1.trans ?_) hN
    calc (a : ℝ) * b ≤ (x * N) * (y * N) := mul_le_mul h.1 h'.1 b0 (mul_nonneg hx.1 hN.le)
      _ = _ := by ring
  · refine lt_of_mul_lt_mul_right ?_ hN.le
    have e1 : (x * N - a) * (y * N) ≤ d * N := mul_le_mul (by linarith [h.2]) (by nlinarith) (mul_nonneg hy.1 hN.le) hd
    have e2 : a * (y * N - b) ≤ N * d' := mul_le_mul (by nlinarith [h.1]) (by linarith [h'.2]) (by linarith [h'.1]) hN.le
    nlinarith
theorem q_pow (g : ℕ) : 0 ≤ T.q ^ g ∧ T.q ^ g ≤ 1 := ⟨pow_nonneg T.q_pos.le _, pow_le_one₀ T.q_pos.le T.q_lt.le⟩
theorem power_rounds (k : ℕ) : Rounds (T.power k) (T.q ^ 2 ^ k) (2 * 2 ^ k - 1) := by
  induction k with
  | zero =>
    obtain ⟨f1, f2⟩ := floor_div ((T.cap.den - T.cap.num) * 2 ^ 256) T.cap.den T.cap.ok.2.1
    have e : (((T.cap.den - T.cap.num) * 2 ^ 256 : ℕ) : ℝ) / T.cap.den = T.q * 2 ^ 256 := by
      have := T.den_pos
      rw [Nat.cast_mul, Nat.cast_sub T.cap.ok.1, q, Rate.real, Nat.cast_pow, Nat.cast_ofNat]; field_simp
    rw [e] at f1 f2
    exact ⟨by simpa [power] using f1, by norm_num [power] at f2 ⊢; linarith⟩
  | succ k ih =>
    have := ih.mul ih (T.q_pow _) (T.q_pow _) (by have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); linarith)
    rw [power, sq, pow_succ 2 k, pow_mul, sq]
    convert this using 1; ring
/-- The bound of the search after the bits g, with k bits to come. -/
def Bound (k g b : ℕ) : Prop := g ≠ 0 → Rounds b (T.q ^ (g * 2 ^ k)) (2 * (g * 2 ^ k))
theorem trial_rounds {k g b : ℕ} (h : T.Bound (k + 1) g b) :
    Rounds (if g = 0 then T.power k else b * T.power k / 2 ^ 256) (T.q ^ ((2 * g + 1) * 2 ^ k)) (2 * ((2 * g + 1 : ℕ) * 2 ^ k)) := by
  have P := T.power_rounds k
  split_ifs with g0
  · subst g0; simpa using ⟨P.1, by linarith [P.2]⟩
  · have := (h g0).mul P (T.q_pow _) (T.q_pow _) (by positivity)
    rw [← pow_add] at this
    convert this using 2 <;> push_cast <;> ring
theorem bound_even {k g b : ℕ} (h : T.Bound (k + 1) g b) : T.Bound k (2 * g) b := fun g0 => by
  have := h (by omega); convert this using 2 <;> push_cast <;> ring
/-- The gap found is below the true one, -/
theorem search_low (u k g b : ℕ) (h : T.Bound k g b) (hu : g ≠ 0 → u < b) :
    (u : ℝ) < T.q ^ T.search u k g b * 2 ^ 256 ∨ T.search u k g b = 0 := by
  induction k generalizing g b with
  | zero =>
    by_cases g0 : g = 0
    · exact .inr g0
    · exact .inl (lt_of_lt_of_le (Nat.cast_lt.2 (hu g0)) (by simpa [search] using (h g0).1))
  | succ k ih =>
    rw [search]
    split_ifs with g0 c c
    all_goals first
      | exact ih _ _ (fun _ => by simpa [g0] using T.trial_rounds h) fun _ => c
      | exact ih _ _ (T.bound_even h) fun _ => hu (by omega)
/-- and nearly the true one, unless all its bits are set. -/
theorem search_high (u k g b : ℕ) (h : T.Bound k g b) (D : ℝ) (hD : 2 * ((g + 1) * 2 ^ k : ℝ) ≤ D)
    (top : Prop) (hu : T.q ^ ((g + 1) * 2 ^ k) * 2 ^ 256 < u + D ∨ top) :
    T.q ^ (T.search u k g b + 1) * 2 ^ 256 < u + D ∨ (top ∧ T.search u k g b + 1 = (g + 1) * 2 ^ k) := by
  induction k generalizing g b top with
  | zero => simpa [search] using hu
  | succ k ih =>
    have R := T.trial_rounds h
    rw [search]
    generalize (if g = 0 then T.power k else b * T.power k / 2 ^ 256) = t at *
    have e : (2 * g + 1 + 1) * 2 ^ k = (g + 1) * 2 ^ (k + 1) := by ring
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    rw [pow_succ (2 : ℝ)] at hD
    split_ifs with c
    · have := ih (2 * g + 1) t (fun _ => R) (by push_cast; nlinarith) top (e ▸ hu); rwa [e] at this
    · have c' : (t : ℝ) ≤ u := by exact_mod_cast not_lt.1 c
      have := ih (2 * g) b (T.bound_even h) (by push_cast; nlinarith) False
        (.inl (by have := R.2; push_cast at this; nlinarith))
      exact .inl (this.resolve_right And.left)
theorem bits_le : T.epoch < 2 ^ T.bits ∧ 2 ^ T.bits ≤ 2 * T.epoch :=
  ⟨Nat.lt_log2_self, by rw [bits, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.log2_self_le T.epoch_pos.ne')⟩
theorem gap_ge {y : Node} {j : ℕ} (h0 : 0 < j) (h : j ≤ T.gap y) : (val y : ℝ) < T.q ^ j * 2 ^ 256 := by
  rcases T.search_low (val y) T.bits 0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) with l | l
  · exact l.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one T.q_pos.le T.q_lt.le h) (by positivity))
  · unfold gap at h; omega
theorem gap_lt {y : Node} {j : ℕ} (hj : j ≤ T.epoch) (h : T.gap y < j) : T.q ^ j * 2 ^ 256 < val y + 4 * T.epoch := by
  have B := T.bits_le
  rcases T.search_high (val y) T.bits 0 0 (fun h => (h rfl).elim) (4 * T.epoch)
    (by have : ((2 ^ T.bits : ℕ) : ℝ) ≤ (2 * T.epoch : ℕ) := by exact_mod_cast B.2
        push_cast at this ⊢; linarith) True (.inr trivial) with l | l
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one T.q_pos.le T.q_lt.le (Nat.succ_le_of_lt h)) (by positivity)) l
  · unfold gap at h; omega

/-! ## The search in 64 bits -/
theorem power_lt (k : ℕ) : T.power k < 2 ^ 256 := by
  have := (T.power_rounds k).1
  have l : T.q ^ 2 ^ k < 1 := pow_lt_one₀ T.q_pos.le T.q_lt (by positivity)
  have : (T.power k : ℝ) < 2 ^ 256 := by nlinarith [show (0 : ℝ) < 2 ^ 256 by positivity]
  exact_mod_cast this
theorem quick_step {b B P d : ℕ} (hb : b < 2 ^ 64) (hP : P < 2 ^ 256) (l : b * 2 ^ 192 ≤ B) (r : B ≤ (b + d) * 2 ^ 192) :
    let t := b * (P / 2 ^ 192) / 2 ^ 64
    t ≤ b ∧ t * 2 ^ 192 ≤ B * P / 2 ^ 256 ∧ B * P / 2 ^ 256 ≤ (t + (d + 2)) * 2 ^ 192 := by
  intro t
  have t1 : t * 2 ^ 64 ≤ b * (P / 2 ^ 192) := Nat.div_mul_le_self _ _
  have t2 : b * (P / 2 ^ 192) < 2 ^ 64 * (t + 1) := Nat.lt_mul_div_succ _ (by positivity)
  clear_value t
  have p1 := Nat.div_mul_le_self P (2 ^ 192)
  have p2 := Nat.lt_mul_div_succ P (show 0 < 2 ^ 192 by positivity)
  have p3 : P / 2 ^ 192 < 2 ^ 64 := by omega
  generalize P / 2 ^ 192 = p at *
  refine ⟨by nlinarith, (Nat.le_div_iff_mul_le (by positivity)).2 ?_, Nat.div_le_of_le_mul ?_⟩
  · calc t * 2 ^ 192 * 2 ^ 256 = t * 2 ^ 64 * (2 ^ 192 * 2 ^ 192) := by ring
      _ ≤ b * p * (2 ^ 192 * 2 ^ 192) := Nat.mul_le_mul_right _ t1
      _ = b * 2 ^ 192 * (p * 2 ^ 192) := by ring
      _ ≤ B * P := Nat.mul_le_mul l p1
  · calc B * P ≤ (b + d) * 2 ^ 192 * (2 ^ 192 * (p + 1)) := Nat.mul_le_mul r p2.le
      _ = (b * p + b + d * (p + 1)) * (2 ^ 192 * 2 ^ 192) := by ring
      _ ≤ (2 ^ 64 * (t + 1) + 2 ^ 64 + d * 2 ^ 64) * (2 ^ 192 * 2 ^ 192) := by gcongr; exact p3
      _ = _ := by ring
theorem quick_eq (U k g b B' d r) (hU : U < 2 ^ 256) (hb : b < 2 ^ 64) (hd : d + 2 * k ≤ 64)
    (l : b * 2 ^ 192 ≤ if g = 0 then 2 ^ 256 else B') (h : (if g = 0 then 2 ^ 256 else B') ≤ (b + d) * 2 ^ 192)
    (e : T.quick (U / 2 ^ 192) k g b = some r) : T.search U k g B' = r := by
  induction k generalizing g b B' d with
  | zero => simpa [quick, search] using e
  | succ k ih =>
    obtain ⟨s0, s1, s2⟩ := quick_step hb (T.power_lt k) l h
    have et : (if g = 0 then T.power k else B' * T.power k / 2 ^ 256) = (if g = 0 then 2 ^ 256 else B') * T.power k / 2 ^ 256 := by
      split_ifs
      · rw [Nat.mul_div_cancel_left _ (by positivity)]
      · rfl
    rw [quick] at e; rw [search, et]
    generalize b * (T.power k / 2 ^ 192) / 2 ^ 64 = t at *
    generalize (if g = 0 then 2 ^ 256 else B') * T.power k / 2 ^ 256 = t' at *
    split_ifs at e with c c'
    · rw [if_pos (by omega)]
      exact ih _ t t' (d + 2) (by omega) (by omega) (by simpa using s1) (by simpa using s2) e
    · rw [if_neg (by omega)]
      exact ih _ b B' d hb (by omega) (by simpa using l) (by simpa using h) e
theorem val_eq (y : Node) : val y = finFunctionFinEquiv (fun i : Fin 32 => y i.rev) := by
  rw [finFunctionFinEquiv_apply, val]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Fin.val_rev]
theorem val_lt (y : Node) : val y < 2 ^ 256 := by rw [val_eq]; exact (Fin.is_lt _).trans_eq (by norm_num)
theorem bits_small : T.bits ≤ 31 := by
  have := T.bits_le.2; have := T.size.2
  have := (Nat.le_of_dvd T.window_pos T.cuts.2.1).trans (Nat.le_of_dvd T.size.1 T.cuts.1)
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).1 (by omega)
theorem getD_eq {o : Option ℕ} {a : ℕ} (h : ∀ r, o = some r → a = r) : o.getD a = a := by
  cases o with
  | none => rfl
  | some r => exact (h r rfl).symm
theorem gapQuick_eq (y : Node) : T.gapQuick y = T.gap y := getD_eq fun r e =>
  T.quick_eq _ _ 0 _ 0 1 r (val_lt y) (by norm_num) (by have := T.bits_small; omega) (by norm_num) (by norm_num) e
end Vrf.Hash.Lottery.Terms
