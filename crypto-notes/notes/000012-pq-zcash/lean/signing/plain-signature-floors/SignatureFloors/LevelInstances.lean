import SignatureFloors.LevelNonVacuity
import SignatureFloors.PolynomialCost
import RedrawFloors.MainInstance
open scoped Classical
noncomputable section
namespace PlainSigFloors
open Tree

@[instance_reducible] def sigFintype {L : ℕ} {B K Y : Type} [Fintype B] [Fintype K] [Fintype Y] :
    Fintype (Sig L B K Y) := Fintype.ofEquiv _ (sigEquiv ..)

attribute [local instance] sigFintype

lemma lv_fam (M : Type) [Fintype M] [Nonempty M] (n w : ℕ) (hn : 2 ≤ n) (hw : 2 * n ≤ w) :
    ∃ (X Y R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R0) (_ : Fintype R)
      (_ : Fintype PK) (_ : Fintype S) (sc : Scheme X Y M R0 R SK PK S) (Q0 qS : ℕ),
      sc.Bounds Q0 qS (n * (n + 1)) ∧ qS + n * (n + 1) ≤ w ^ 6 ∧ Q0 + 1 ≤ w ^ 6 ∧ 2 ≤ Q0 ∧
      sc.alpha = 1 ∧ (sc.DetQuery ∧ Fintype.card Y ≤ 2 ^ w ^ 6) ∧ ∀ N T : ℕ, N ≤ w ^ n →
        (∀ A : PK → EarlyR X Y M S, (∀ k, (A k).Calls N T) →
          sc.advR sc.verPay A ≤ 4 * (T + (n * (n + 1) : ℕ)) / (w : ℝ) ^ n) ∧
        ∀ A : PK → Early X Y M S, (∀ k, (A k).Calls N T) →
          sc.adv A ≤ 4 * (T + (n * (n + 1) : ℕ)) / (w : ℝ) ^ n := by
  have w4 : 4 ≤ w := by omega
  have hp : 0 < (w ^ 2) ^ n := by positivity
  haveI : Nonempty (Fin ((w ^ 2) ^ n)) := ⟨⟨0, hp⟩⟩
  obtain ⟨rI, hI⟩ := balancedExists (Fin ((w ^ 2) ^ n)) (Fin n → Fin (w ^ 2)) (by simp)
  obtain ⟨a1, a2, a3, a4⟩ := tree_forge_bound n (Fin (w ^ 2)) (Fin n) (Fin ((w ^ 2) ^ n)) M rI rI (w ^ 2) n 1 (n + n)
    (by simp) (by simp) (by convert hI) (by convert hI) le_rfl (by omega)
    (by rw [Nat.cast_one, div_one, Nat.ceil_natCast])
  have b1 : 4 * n ^ 2 ≤ w ^ 2 := by nlinarith
  have b2 : 256 ≤ w ^ 4 := Nat.pow_le_pow_left w4 4
  have b3 := Nat.mul_le_mul_right (w ^ 4) b1
  have b4 := Nat.mul_le_mul_left (n ^ 2) b2
  have b5 := Nat.mul_le_mul_right (n * w ^ 4) hn
  have b6 := Nat.mul_le_mul hn b2
  refine ⟨_, _, _, _, _, _, _, inferInstance, _, _, _, inferInstance, inferInstance, TREE M rI rI, _, _, a1,
    by nlinarith, by nlinarith, by nlinarith, ?_, ⟨a2, ?_⟩, fun N T hN => ?_⟩
  · simp [Scheme.alpha, Scheme.EW, ind_pos (a3 _ _ _)]
  · rw [Fintype.card_fin]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n).trans ?_
    rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith)
  obtain ⟨c1, c2⟩ := a4 N T _ (hN.trans (by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega))) rfl
  have W : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have hw' : (n : ℝ) + n ≤ w := by exact_mod_cast (by omega : n + n ≤ w)
  have key : ((T + n * (n + 1) : ℕ) : ℝ) * (2 / (Fintype.card (Fin ((w ^ 2) ^ n)) : ℝ)
      + (((n + n : ℕ) : ℝ) / (w ^ 2 : ℕ)) ^ n) + 1 / ((w ^ 2 : ℕ) : ℝ) ^ (n + 1)
      ≤ 4 * (T + (n * (n + 1) : ℕ)) / (w : ℝ) ^ n := by
    have d1 : 2 / (Fintype.card (Fin ((w ^ 2) ^ n)) : ℝ) ≤ 2 / (w : ℝ) ^ n := by
      rw [Fintype.card_fin]; push_cast; rw [← pow_mul]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ W (by omega))
    have d2 : (((n + n : ℕ) : ℝ) / (w ^ 2 : ℕ)) ^ n ≤ 1 / (w : ℝ) ^ n := by
      rw [← one_div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have d3 : 1 / ((w ^ 2 : ℕ) : ℝ) ^ (n + 1) ≤ 1 / (w : ℝ) ^ n := by
      push_cast; rw [← pow_mul]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ W (by omega))
    have d4 : (1 : ℝ) ≤ ((T + n * (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
    rw [← Nat.cast_add]
    generalize ((T + n * (n + 1) : ℕ) : ℝ) = z at *
    have d5 := mul_le_mul_of_nonneg_left (add_le_add d1 d2) (show 0 ≤ z by linarith)
    have d6 : 1 / (w : ℝ) ^ n ≤ z / (w : ℝ) ^ n := div_le_div_of_nonneg_right d4 (by positivity)
    have : 4 * z / (w : ℝ) ^ n = z * (2 / (w : ℝ) ^ n + 1 / (w : ℝ) ^ n) + z / (w : ℝ) ^ n := by ring
    linarith
  exact ⟨fun A hA => (c1 A hA).2.trans key, fun A hA => (c2 A hA).trans key⟩

theorem lowerSide : LowerSide := by
  rintro M _ _ n w v q hn hw rfl rfl
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, -, -, sc, Q0, qS, a1, a2, a3, -, a5, -, a7⟩ :=
    lv_fam M n w hn hw
  have W : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have e : ((w ^ 6 : ℕ) : ℝ) ^ ((√((n * (n + 1) : ℕ) : ℝ) - 1) / 6) ≤ (w : ℝ) ^ n := by
    have s : √((n * (n + 1) : ℕ) : ℝ) ≤ n + 1 := by
      rw [Real.sqrt_le_left (by positivity)]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_pow, ← Real.rpow_natCast (w : ℝ) 6, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le W (by push_cast at s ⊢; linarith)
  refine ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, sc, Q0, qS, a1, a2, by omega, a5, fun N T A hN hA => ?_⟩
  refine ((a7 N T (by exact_mod_cast hN.trans e)).2 A hA).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by push_cast; positivity) _) e

/-- n = m + 3, w = 2n, lam = m log2 w -/
lemma lv_num (m w : ℕ) (hw : w = 2 * (m + 3)) :
    1 ≤ Real.logb 2 w ∧ m * Real.logb 2 w ≤ (w : ℝ) ^ 2 ∧
    (∀ j : ℕ, (2 : ℝ) ^ (j * Real.logb 2 w) = (w : ℝ) ^ j) ∧
    (((m + 3) * (m + 3 + 1) : ℕ) : ℝ) ≤ (w : ℝ) ^ 2 ∧
    ∀ T : ℕ, 1 ≤ T → 4 * (T + ((m + 3) * (m + 3 + 1) : ℕ)) / (w : ℝ) ^ (m + 3) ≤ T / (w : ℝ) ^ m := by
  have W : (w : ℝ) = 2 * (m + 3) := by rw [hw]; push_cast; ring
  have m0 : (0 : ℝ) ≤ m := by positivity
  have l1 : 1 ≤ Real.logb 2 w := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; linarith
  have l2 : Real.logb 2 w ≤ w := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self.le
  refine ⟨l1, by nlinarith, fun j => ?_, by push_cast; nlinarith, fun T hT => ?_⟩
  · rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_natCast]
  · have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have wp : (0 : ℝ) < w := by linarith
    rw [pow_add, mul_comm ((w : ℝ) ^ m), ← div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have a : 4 * (1 + ((m : ℝ) + 3) * (m + 3 + 1)) ≤ (w : ℝ) ^ 3 := by
      rw [W]; nlinarith [mul_nonneg m0 m0, mul_nonneg m0 (mul_nonneg m0 m0)]
    have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ T by linarith)
    have c := mul_le_mul_of_nonneg_right hT' (show (0 : ℝ) ≤ ((m : ℝ) + 3) * (m + 3 + 1) by positivity)
    push_cast; nlinarith

theorem instLevel : InstLevel := by
  intro lam0
  obtain ⟨m0, hm0⟩ := exists_nat_ge lam0
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, m0 ≤ m ∧ 20 ≤ m := ⟨m0 + 20, by omega, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * (m + 3) := ⟨_, rfl⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := lv_num m w hw
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, -, -, sc, Q0, qS, a1, a2, a3, -, a5, -, a7⟩ :=
    lv_fam (Fin (w ^ (2 * m) + 1)) (m + 3) w (by omega) hw.ge
  have M1 : (m0 : ℝ) ≤ m := by exact_mod_cast hm1
  have M2 : (20 : ℝ) ≤ m := by exact_mod_cast hm2
  have W : (40 : ℝ) ≤ w := by exact_mod_cast (by omega : 40 ≤ w)
  have lm : (m : ℝ) ≤ m * Real.logb 2 w := by nlinarith
  have hJ : 1 ≤ ⌊Real.logb 2 (min ((w ^ (m + 3) : ℕ) : ℝ) (0.3 * sc.alpha * 2 ^ (m * Real.logb 2 w)
      / (m * Real.logb 2 w * ((m + 3) * (m + 3 + 1) : ℕ))) / (max 1 ⌈Q0 / (w : ℝ) ^ 6⌉₊ : ℕ))⌋₊ := by
    have c1 : ⌈Q0 / (w : ℝ) ^ 6⌉₊ ≤ 1 := by
      rw [Nat.ceil_le, Nat.cast_one, div_le_one (by positivity)]
      exact_mod_cast (by omega : Q0 ≤ w ^ 6)
    have c2 : (2 : ℝ) ≤ min ((w ^ (m + 3) : ℕ) : ℝ) (0.3 * sc.alpha * 2 ^ (m * Real.logb 2 w)
        / (m * Real.logb 2 w * ((m + 3) * (m + 3 + 1) : ℕ))) := by
      refine le_min ?_ ?_
      · push_cast; exact le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
      · rw [a5, l3, le_div_iff₀ (mul_pos (by linarith) (by positivity))]
        have d1 := mul_le_mul l2 l4 (by positivity) (by positivity)
        have d2 : (w : ℝ) ^ 5 ≤ (w : ℝ) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
        have d3 := mul_le_mul_of_nonneg_right W (show (0 : ℝ) ≤ (w : ℝ) ^ 4 by positivity)
        have d4 : (0 : ℝ) ≤ (w : ℝ) ^ 4 := by positivity
        nlinarith
    rw [max_eq_left c1, Nat.cast_one, div_one, Nat.one_le_floor_iff,
      Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact c2
  refine ⟨X, Y, _, R0, R, SK, PK, S, i1, i2, inferInstance, inferInstance, i3, i4, sc, Q0, qS, _,
    w ^ (m + 3), _, (w : ℝ) ^ 6, m * Real.logb 2 w, by linarith, a1, by nlinarith,
    by exact_mod_cast (by omega : qS ≤ w ^ 6), by exact_mod_cast le_trans (Nat.le_add_left _ _) a2,
    by linarith, ?_, fun A T hT hA => ?_, rfl, hJ, mul_pos (mul_pos two_pos (by exact_mod_cast hJ)) ?_⟩
  · have := l3 (2 * m)
    push_cast at this
    rw [← mul_assoc, this, Fintype.card_fin]; push_cast; linarith
  · rw [Real.rpow_neg (by norm_num), l3, ← div_eq_mul_inv]
    exact ((a7 _ T le_rfl).2 A hA).trans (l5 T hT)
  · have p : 0 < 40 * (m * Real.logb 2 w) * (w : ℝ) ^ 6 := mul_pos (by linarith) (by positivity)
    rw [a5, one_pow, div_one, sub_pos, Real.logb_lt_iff_lt_rpow (by norm_num) p, l3]
    calc _ ≤ w * (w : ℝ) ^ 2 * (w : ℝ) ^ 6 := by gcongr
      _ = (w : ℝ) ^ 9 := by ring
      _ < _ := pow_lt_pow_right₀ (by linarith) (by omega)

theorem binomialTight : BinomialTight := by
  intro φ c H n
  by_contra hc
  obtain ⟨v, hv⟩ : ∃ v, v = n * (n + 1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * n + 8 * (64 * c + v) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := exists_nat_ge (c * (w ^ 6 : ℕ) ^ 2 * (w ^ 6).choose (φ v) / (1 / 4 * (1 / 4) ^ 2) : ℝ)
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, -, -, sc, Q0, qS, a1, a2, a3, -, a5, -, a7⟩ :=
    lv_fam (Fin (s + 1)) n w (by omega) (by omega)
  rw [← hv] at a1 a2 a7 hc
  have nv : n ≤ v := by rw [hv]; nlinarith
  have w1 : 1 ≤ w := by omega
  obtain ⟨T, A, h1, h2, h3⟩ := H X Y _ R0 R SK PK S sc v (w ^ 6) (1 / 4) (1 / 4)
    (a1.joint (by omega) a2 le_rfl) (by omega) (le_trans (by omega) (Nat.le_self_pow (by norm_num) w))
    (by omega) a5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Fintype.card_fin]; push_cast at hs ⊢; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have p1 : 1 ≤ w ^ m := Nat.one_le_pow _ _ w1
  have b : T ≤ 64 * c * w ^ m := by
    have e : T ≤ 64 * c * ((w ^ 6) ^ 2 * (w ^ 6).choose (φ v)) := by
      have : (T : ℝ) ≤ 64 * c * ((w ^ 6 : ℕ) ^ 2 * (w ^ 6).choose (φ v)) := h1.trans_eq (by ring)
      exact_mod_cast this
    refine e.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)).trans ?_))
    rw [← pow_add, ← pow_mul]; exact Nat.pow_le_pow_right w1 (by omega)
  have d : 8 * (T + v) ≤ w ^ (m + 1) := by
    have := Nat.mul_le_mul_left (w ^ m) (show 8 * (64 * c + v) ≤ w by omega)
    have := Nat.mul_le_mul_left v p1
    rw [pow_succ]; nlinarith
  have e := h3.trans_le ((a7 T T (by omega)).2 A fun k => (h2 k).2)
  rw [lt_div_iff₀ (by positivity)] at e
  have : (8 : ℝ) * (T + v) ≤ (w : ℝ) ^ (m + 1) := by exact_mod_cast d
  linarith

theorem instBinomial : InstBinomial := by
  intro a c B δ μ
  obtain ⟨n, hn⟩ : ∃ n, n = a + 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n * (n + 1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * n + B * v := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = w ^ 6 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := exists_nat_ge (c * q ^ 2 * q.choose ⌈a * √v⌉₊ / (μ * δ ^ 2) : ℝ)
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, sc, Q0, qS, a1, a2, a3, a4, a5⟩ :=
    lowerSide (Fin (s + 1)) n w v q (by omega) (by omega) hv hq
  have w2 : 2 * n ≤ w := by omega
  have nv : (n : ℝ) ≤ √v := Real.le_sqrt_of_sq_le (by rw [hv]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have an : (a : ℝ) + 2 = n := by rw [hn]; push_cast; ring
  have a0 : (0 : ℝ) ≤ a := by positivity
  have W : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  refine ⟨X, Y, _, R0, R, SK, PK, S, i1, i2, inferInstance, inferInstance, i3, i4, sc, v, q,
    a1.joint a3 a2 le_rfl, by nlinarith, ?_, Nat.ceil_le.2 ?_, a4, ?_, ?_, a5⟩
  · have b1 : 4 * n ^ 2 ≤ w ^ 2 := by nlinarith
    have b2 : w ^ 2 ≤ w ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    nlinarith
  · calc _ ≤ √(v : ℝ) * √v := by gcongr; linarith
      _ = _ := Real.mul_self_sqrt (by positivity)
  · rw [Fintype.card_fin]; push_cast; linarith
  · rw [hq, Nat.cast_pow, ← Real.rpow_natCast (w : ℝ) 6, ← Real.rpow_mul (by linarith)]
    calc _ ≤ (w : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact_mod_cast (by omega : B * v ≤ w)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le W (by push_cast; linarith)

/-- the logarithm in the level bounds, on the tree with q = w^6 -/
lemma lv_log {c e j m w Q0 : ℕ} (hw : 2 ≤ w) (hQ : Q0 + 1 ≤ w ^ 6) (hj : j = 6 * c + 6 + e) (hm : j ≤ m + 3) :
    e * Real.logb 2 w ≤ Real.logb 2 (min ((w ^ (m + 3) : ℕ) : ℝ) ((w : ℝ) ^ j)
      / ((1 + Q0) * ((w ^ 6 : ℕ) : ℝ) ^ c)) := by
  have W : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have q0 : 1 + (Q0 : ℝ) ≤ (w : ℝ) ^ 6 := by exact_mod_cast (by omega : 1 + Q0 ≤ w ^ 6)
  have b : (1 + (Q0 : ℝ)) * ((w ^ 6 : ℕ) : ℝ) ^ c ≤ (w : ℝ) ^ (6 * c + 6) := by
    push_cast; rw [pow_add, pow_mul, mul_comm]; gcongr
  rw [← Real.logb_pow, min_eq_right (by push_cast; exact pow_le_pow_right₀ (by linarith) hm)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [le_div_iff₀ (by push_cast; positivity), hj, pow_add _ _ e, mul_comm]
  gcongr

theorem instLevelCalls : InstLevelCalls := by
  intro c B hc
  obtain ⟨e, he⟩ : ∃ e, e = 36 * c * B := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (6 * c + 6 + e) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * (m + 3) := ⟨_, rfl⟩
  obtain ⟨l1, l2, l3, -, l5⟩ := lv_num m w hw
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, -, -, sc, Q0, qS, a1, a2, a3, a4, a5, -, a7⟩ :=
    lv_fam (Fin (w ^ m + 1)) (m + 3) w (by omega) hw.ge
  have M1 : (m : ℝ) = 2 * (6 * c + 6 + e) := by rw [hm]; push_cast; ring
  have E1 : (e : ℝ) = 36 * c * B := by rw [he]; push_cast; ring
  have e0 : (0 : ℝ) ≤ e := by positivity
  have W : (2 : ℝ) ≤ w := by exact_mod_cast (by omega : 2 ≤ w)
  have C : (0 : ℝ) < c := by exact_mod_cast hc
  have lq : Real.logb 2 ((w ^ 6 : ℕ) : ℝ) = 6 * Real.logb 2 w := by
    rw [Nat.cast_pow, Real.logb_pow]; norm_num
  refine ⟨X, Y, _, R0, R, Unit, SK, PK, S, i1, i2, inferInstance, inferInstance, i3, i4, inferInstance,
    ⟨sc.μ, sc.coin0, sc.coin, Law.unif Unit, sc.Gen, sc.Sign, fun k m s _ => sc.Ver k m s⟩, Q0, _,
    w ^ 6, w ^ (m + 3), m * Real.logb 2 w, fun _ => a1.joint le_rfl a2 le_rfl, by nlinarith, by omega,
    by omega, Nat.one_le_pow _ _ (by omega), ?_, ?_, by rw [lq, M1]; nlinarith, ?_,
    fun A N T hN hT hA => ?_, ?_⟩
  · change _ ≤ (Law.unif Unit).E fun _ => sc.alpha
    rw [Law.E_const, a5]; norm_num
  · push_cast; exact l2.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  · rw [l3, Fintype.card_fin]; push_cast; linarith
  · change ((Law.unif Unit).E fun _ => sc.adv A) ≤ _
    rw [Law.E_const, l3]
    exact (((a7 _ T hN).2 A fun k => (hA k).2).trans (l5 T hT)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
  · have e2 : (m : ℝ) * Real.logb 2 w / 2 = ((6 * c + 6 + e : ℕ) : ℝ) * Real.logb 2 w := by
      rw [M1]; push_cast; ring
    have := lv_log (c := c) (e := e) (m := m) (by omega : 2 ≤ w) a3 rfl (by omega)
    rw [e2, l3, lq]
    generalize Real.logb 2 (min _ _ / _) = x at *
    generalize Real.logb 2 w = L at *
    rw [le_div_iff₀ (by positivity)]
    calc (B : ℝ) * (6 * L) ^ 2 = 1 / c * (1 * L) * (e * L) := by rw [E1]; field_simp; norm_num
      _ ≤ _ := by gcongr; linarith

theorem instLength : InstLength := by
  intro c B hc
  obtain ⟨e, he⟩ : ∃ e, e = 36 * c * (B + c) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 8 * (6 * c + 6 + e) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * (m + 3) := ⟨_, rfl⟩
  obtain ⟨l1, l2, l3, -, l5⟩ := lv_num m w hw
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, -, i6, sc, Q0, qS, a1, a2, a3, a4, a5, ⟨a6, -⟩, a7⟩ :=
    lv_fam (Fin (w ^ m + 1)) (m + 3) w (by omega) hw.ge
  have M1 : (m : ℝ) = 8 * (6 * c + 6 + e) := by rw [hm]; push_cast; ring
  have E1 : (e : ℝ) = 36 * c * (B + c) := by rw [he]; push_cast; ring
  have e0 : (0 : ℝ) ≤ e := by positivity
  have W : (2 : ℝ) ≤ w := by exact_mod_cast (by omega : 2 ≤ w)
  have C : (0 : ℝ) < c := by exact_mod_cast hc
  have lq : Real.logb 2 ((w ^ 6 : ℕ) : ℝ) = 6 * Real.logb 2 w := by
    rw [Nat.cast_pow, Real.logb_pow]; norm_num
  refine ⟨X, Y, _, R0, R, SK, PK, S, i1, i2, inferInstance, inferInstance, i3, i4, sc, Finset.univ, Q0,
    w ^ 6, w ^ (m + 3), Fintype.card S, m * Real.logb 2 w, a1.joint le_rfl a2 (by omega), a6,
    fun _ _ _ _ => Finset.mem_univ _,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _)),
    by omega, Nat.one_le_pow _ _ (by omega), by rw [a5]; norm_num, ?_, by rw [lq, M1]; nlinarith, ?_,
    fun A N T hN hT hA => ?_, ?_⟩
  · push_cast; exact l2.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  · rw [l3, Fintype.card_fin]; push_cast; linarith
  · rw [l3]
    exact (((a7 _ T hN).2 A fun k => (hA k).2).trans (l5 T hT)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
  · have e2 : (m : ℝ) * Real.logb 2 w / 8 = ((6 * c + 6 + e : ℕ) : ℝ) * Real.logb 2 w := by
      rw [M1]; push_cast; ring
    have := lv_log (c := c) (e := e) (m := m) (by omega : 2 ≤ w) a3 rfl (by omega)
    rw [e2, l3, lq]
    generalize Real.logb 2 (min _ _ / _) = x at *
    generalize Real.logb 2 w = L at *
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    calc ((B : ℝ) + c) * (6 * L) ^ 2 = 1 / c * (1 * L) ^ 2 * (e * 1) := by rw [E1]; field_simp; norm_num
      _ ≤ 1 / c * (m * L) ^ 2 * (e * L) := by gcongr; linarith
      _ ≤ _ := by gcongr

theorem instKeySig : InstKeySig := by
  intro lam0
  obtain ⟨m0, hm0⟩ := exists_nat_ge lam0
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, m0 ≤ m ∧ 22 ≤ m := ⟨m0 + 22, by omega, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * (m + 3) := ⟨_, rfl⟩
  obtain ⟨l1, -, l3, -, l5⟩ := lv_num m w hw
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, i5, i6, sc, Q0, qS, a1, a2, a3, a4, a5, ⟨a6, -⟩, a7⟩ :=
    lv_fam (Fin (w ^ m + 1)) (m + 3) w (by omega) hw.ge
  have M1 : (m0 : ℝ) ≤ m := by exact_mod_cast hm1
  have M2 : (22 : ℝ) ≤ m := by exact_mod_cast hm2
  have W : (40 : ℝ) ≤ w := by exact_mod_cast (by omega : 40 ≤ w)
  refine ⟨X, Y, _, R0, R, SK, PK, S, i1, i2, inferInstance, inferInstance, i3, i4, i5, i6, sc, Q0, qS, _,
    Real.logb 2 (Fintype.card PK * Fintype.card S + 1) - 2, m * Real.logb 2 w, by nlinarith, a1, a6, ?_, a4,
    by rw [a5]; norm_num, ?_, fun A T hT hA => ?_, ?_⟩
  · rw [sub_add_cancel, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]; linarith
  · rw [l3, Fintype.card_fin]; push_cast; linarith
  · rw [l3]; exact ((a7 1 T (Nat.one_le_pow _ _ (by omega))).1 A hA).trans (l5 T hT)
  · have b1 : (Q0 : ℝ) + qS + ((m + 3) * (m + 3 + 1) : ℕ) ≤ 2 * (w : ℝ) ^ 6 := by
      exact_mod_cast (by omega : Q0 + qS + (m + 3) * (m + 3 + 1) ≤ 2 * w ^ 6)
    have b2 : Real.logb 2 (10 * ((Q0 : ℝ) + qS + ((m + 3) * (m + 3 + 1) : ℕ)))
        ≤ (7 : ℕ) * Real.logb 2 w := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), l3]
      have d := mul_le_mul_of_nonneg_right W (show (0 : ℝ) ≤ (w : ℝ) ^ 6 by positivity)
      have d4 : (0 : ℝ) ≤ (w : ℝ) ^ 6 := by positivity
      nlinarith
    rw [a5, div_one]
    rw [Nat.cast_ofNat] at b2
    nlinarith

theorem instTotal : InstTotal := by
  intro E s0
  obtain ⟨s, hs⟩ := exists_nat_ge s0
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (2 * E + s + 1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * (m + 3) := ⟨_, rfl⟩
  obtain ⟨-, -, -, -, l5⟩ := lv_num m w hw
  obtain ⟨X, Y, R0, R, SK, PK, S, i1, i2, i3, i4, -, -, sc, Q0, qS, a1, a2, a3, a4, a5, -, a7⟩ :=
    lv_fam (Fin (w ^ m + 1)) (m + 3) w (by omega) hw.ge
  have W : (2 : ℝ) ≤ w := by exact_mod_cast (by omega : 2 ≤ w)
  have mw : (m : ℝ) ≤ w := by exact_mod_cast (by omega : m ≤ w)
  have hj := a1.joint le_rfl a2 le_rfl
  refine ⟨X, Y, _, R0, R, Unit, SK, PK, S, i1, i2, inferInstance, inferInstance, i3, i4, inferInstance,
    ⟨sc.μ, sc.coin0, sc.coin, Law.unif Unit, sc.Gen, sc.Sign, fun k m s _ => sc.Ver k m s⟩, 2 * w ^ 6,
    w ^ (2 * E + s + 1), (w : ℝ) ^ m, fun _ r f ρ => ?_, by omega, ?_, ?_, ?_, ?_, ?_, fun A N T hN hT hA => ?_⟩
  · exact (Finset.card_union_le _ _).trans ((add_le_add (hj.gen r f) (hj.run r f ρ)).trans (by omega))
  · change ((Law.unif Unit).E fun _ => sc.alpha) = 1
    rw [Law.E_const, a5]
  · have : s ≤ w ^ m := Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left (by omega) m))
    exact hs.trans (by exact_mod_cast this)
  · have l0 := Real.log_nonneg (show (1 : ℝ) ≤ w by linarith)
    have l1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < w by linarith)
    rw [Real.log_pow]; push_cast
    calc _ ≤ ((w : ℝ) ^ 2) ^ E := by gcongr; nlinarith
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
  · push_cast; rw [← pow_mul, hm, mul_comm]
  · rw [Fintype.card_fin]; push_cast; linarith
  · change ((Law.unif Unit).E fun _ => sc.adv A) ≤ _
    rw [Law.E_const]
    exact (((a7 _ T (hN.trans (Nat.pow_le_pow_right (by omega) (by omega)))).2 A fun k => (hA k).2).trans
      (l5 T hT)).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

open Real in
theorem polyTree : PolyTree := by
  intro lam0
  obtain ⟨t0, h0⟩ := exists_nat_ge lam0
  obtain ⟨t, t1, t5⟩ : ∃ t : ℕ, t0 ≤ t ∧ 5 ≤ t := ⟨t0 + 5, by omega, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, e = 2 ^ t := ⟨_, rfl⟩
  have e1 : 2 ^ 5 ≤ e := he ▸ Nat.pow_le_pow_right two_pos t5
  have e2 : t ≤ e := he ▸ Nat.lt_two_pow_self.le
  have e4 : 4 ^ t = e ^ 2 := by rw [he, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hq : 10 * e ^ 2 * 4 ^ t ≤ (t * e) ^ 4 := by
    have := Nat.mul_le_mul_right (e ^ 4) (Nat.pow_le_pow_left t5 4)
    rw [e4, mul_pow]; nlinarith
  haveI : Nonempty (Fin (2 ^ (2 * (t * e)))) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨⟨Q0, qS, a⟩, a2, a3, -⟩ :=
    main_instance.1 t e _ 4 (Fin (2 ^ (2 * (t * e)))) t5 (by omega) hq le_rfl (by simp)
  have a3 := (a3 _ le_rfl).2.2
  set sc := wordTree (Fin (2 ^ (2 * (t * e)))) t e
  have T : (5 : ℝ) ≤ t := by exact_mod_cast t5
  have E : (t : ℝ) ≤ e := by exact_mod_cast e2
  have t1' : (t0 : ℝ) ≤ t := by exact_mod_cast t1
  have l5 : (5 : ℝ) ≤ (t * e : ℕ) := by push_cast; nlinarith
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, inferInstance, _, _, inferInstance, sc, Q0, _, _, 2 ^ (t * e), (t * e : ℕ),
    by push_cast; nlinarith, ⟨le_trans (by exact_mod_cast a.gen) a.poly, a.poly, ?_, le_trans ?_ a.msgs⟩,
    a.bounds.joint le_rfl a.run le_rfl, le_trans (Nat.le_add_left _ _) a.run, a.complete,
    fun B T hT hB => ?_, a2, ?_⟩
  · rw [one_mul, rpow_natCast]; push_cast; rfl
  · exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · rw [← sc.adv_early, div_eq_mul_inv, ← rpow_neg (by norm_num)]
    exact a3 _ T hT fun k => ((B k).early_ok _ _ _ (hB k) le_rfl).2
  · have L0 : 0 < logb 2 ((t * e : ℕ) : ℝ) := logb_pos (by norm_num) (by linarith)
    have L2 : logb 2 ((t * e : ℕ) : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by
      rw [logb_le_iff_le_rpow (by norm_num) (by linarith), rpow_natCast]
      have : t * e ≤ 2 ^ (2 * t) := by rw [two_mul, pow_add, ← he]; gcongr
      exact_mod_cast this
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ ((6 * e ^ 2 : ℕ) : ℝ) * ((2 * t : ℕ) : ℝ) ^ 2 := by
          gcongr ?_ * ?_
          · exact_mod_cast (by nlinarith : 2 * e * (2 * e + 1) ≤ 6 * e ^ 2)
          · gcongr
      _ = _ := by push_cast; ring

/-! The instances meet the hypotheses as the theorems state them. -/
example : BinomialFloorJoint → True := fun ⟨a, c, H⟩ =>
  let ⟨X, Y, M, R0, R, SK, PK, S, _, _, _, _, _, _, sc, v, q, a1, a2, a3, a4, a5, a6, _⟩ :=
    instBinomial a c 1 (1 / 4) (1 / 4)
  let ⟨_, _⟩ := H X Y M R0 R SK PK S sc v q _ _ a1 a2 a3 a4 a5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) a6
  trivial
example (B : ℕ) : ForgerCostLevelCalls → ∃ v : ℕ, (B : ℝ) ≤ v := fun ⟨c, c0, H⟩ =>
  let ⟨X, Y, M, R0, R, C, SK, PK, S, _, _, _, _, _, _, _, sc, Q0, v, q, qs, lam,
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := instLevelCalls c B c0
  ⟨v, a11.trans (H X Y M R0 R C SK PK S sc Q0 v q qs lam a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)⟩
example (B : ℕ) : HonestLengthFloor → ∃ l : ℕ, (B : ℝ) ≤ l := fun ⟨c, c0, H⟩ =>
  let ⟨X, Y, M, R0, R, SK, PK, S, _, _, _, _, _, _, sc, S0, Q0, q, qs, l, lam,
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := instLength c B c0
  ⟨l, a12.trans (H X Y M R0 R SK PK S sc S0 Q0 q qs l lam a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)⟩
example : TotalCallFloor → True := fun ⟨E, H⟩ =>
  let ⟨_, s0, _, H⟩ := H 1 one_pos
  let ⟨X, Y, M, R0, R, C, SK, PK, S, _, _, _, _, _, _, _, sc, q, T, sec, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
    instTotal E s0
  have _ := H X Y M R0 R C SK PK S sc q T sec a1 a2 a3.ge a4 a5 a6 a7 a8
  trivial
example (H : PolyQueries) (H' : PolyLength) : True := by
  obtain ⟨_, l0, _, H⟩ := H 4 1 one_pos
  obtain ⟨_, l1, _, H'⟩ := H' 4 1 one_pos
  obtain ⟨X, Y, M, R0, R, SK, PK, S, _, _, _, _, _, _, _, sc, Q0, q, v, qs, lam, a1, a2, a3, a4, a5, a6, a7, -⟩ :=
    polyTree (max l0 l1)
  have := H X Y M R0 R Unit SK PK S
    ⟨sc.μ, sc.coin0, sc.coin, Law.unif Unit, sc.Gen, sc.Sign, fun k m s _ => sc.Ver k m s⟩ Q0 q v qs lam
    ((le_max_left _ _).trans a1) a2 (fun _ => a3)
    (show _ ≤ (Law.unif Unit).E fun _ => sc.alpha by rw [Law.E_const, a5]; norm_num)
    fun B T hT hB => (Law.E_const _ (sc.euf B)).trans_le (a6 B T hT hB)
  have := H' X Y M R0 R SK PK S sc Finset.univ Q0 q qs (Fintype.card S) lam ((le_max_right _ _).trans a1) a2
    (a3.mono _ le_rfl (min_le_right _ _)) (by rw [a5]; norm_num) a6 a7 (fun _ _ _ _ => Finset.mem_univ _)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))
  trivial
end PlainSigFloors
#print axioms PlainSigFloors.lowerSide
#print axioms PlainSigFloors.instLevel
#print axioms PlainSigFloors.instBinomial
#print axioms PlainSigFloors.instLevelCalls
#print axioms PlainSigFloors.instLength
#print axioms PlainSigFloors.instKeySig
#print axioms PlainSigFloors.instTotal
#print axioms PlainSigFloors.polyTree
#print axioms PlainSigFloors.binomialTight
