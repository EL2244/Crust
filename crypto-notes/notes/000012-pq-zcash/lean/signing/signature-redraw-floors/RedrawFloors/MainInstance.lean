import RedrawFloors.MainArithmetic
import RedrawFloors.TreeSchemeSound
/-! Subset trees meet the hypotheses of the main theorem. -/
open Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
open Tree

/-- A signature is the tuple of its fields. -/
def sigEquiv (L : ℕ) (B K Y : Type) : (Y × (Fin L → B) × (Fin L → K → B) × (Fin L → Pos B K → Y) ×
    (Fin L → K → Y)) ≃ Sig L B K Y where
  toFun a := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩
  invFun s := (s.R, s.idx, s.d, s.p, s.x)
  left_inv _ := rfl
  right_inv _ := rfl

lemma word_bits (t e : ℕ) (ht : 5 ≤ t) (he : 10 ≤ e) :
    ∃ _ : Fintype (Sig (2 * e) (Fin (2 ^ t)) (Fin (2 * e)) (Fin (2 * e) → Fin (2 ^ t))),
      Fintype.card (Pos (Fin (2 ^ t)) (Fin (2 * e)) → Fin (2 * e) → Fin (2 ^ t)) *
        Fintype.card (Sig (2 * e) (Fin (2 ^ t)) (Fin (2 * e)) (Fin (2 * e) → Fin (2 ^ t)))
        ≤ 2 ^ (9 * t * 4 ^ t * e ^ 3) := by
  refine ⟨Fintype.ofEquiv _ (sigEquiv ..), ?_⟩
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have b4 : 2 ^ t * (2 * e * 2 ^ t) = 2 * e * 4 ^ t := by
    rw [show 4 = 2 * 2 by norm_num, mul_pow]; ring
  have b5 : 4 ^ 5 ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  rw [b4]
  generalize 4 ^ t = w at *
  simp only [← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have a1 : e ^ 2 * 10 ≤ e ^ 3 := by nlinarith
  have a2 : e * 10 ≤ e ^ 2 := by nlinarith
  have a3 := Nat.mul_le_mul_left w a1
  have a4 := Nat.mul_le_mul_left (e ^ 3) b5
  have : 4 * e ^ 2 * w + (4 * e + 4 * e ^ 2 + 8 * e ^ 3 * w + 8 * e ^ 3) ≤ 9 * w * e ^ 3 := by nlinarith
  have := Nat.mul_le_mul_left t this
  nlinarith

lemma small_sq (m : ℕ) (hm : 10 ≤ m) : 4 * (1 + 2 * m * (2 * m + 1)) ≤ 2 ^ m * 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith

theorem main_instance : TreeInstance := by
  refine ⟨fun t e q c M _ _ ht he h1 h2 hM => ?_, fun t e ht he => ?_, fun e => by nlinarith,
    fun K t ht => ⟨?_, ?_⟩⟩
  · have m0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hI : Balanced (id : (Fin (2 * e) → Fin (2 ^ t)) → _) := fun d => unif_eq d
    obtain ⟨a1, a2, a3, a4⟩ := tree_forge_bound (2 * e) (Fin (2 ^ t)) (Fin (2 * e)) (Fin (2 * e) → Fin (2 ^ t))
      M id id (2 ^ t) (2 * e) e 4 (by simp) (by simp) (by convert hI) (by convert hI)
      (by omega) (by omega) (by
        rw [show ((2 * e + 2 * e : ℕ) : ℝ) / e = (4 : ℕ) by push_cast; field_simp; norm_num, Nat.ceil_natCast])
    have key : ∀ T : ℕ, 1 ≤ T → ((T + 2 * e * (2 * e + 1) : ℕ) : ℝ) *
        (2 / (Fintype.card (Fin (2 * e) → Fin (2 ^ t)) : ℝ) + (((4 : ℕ) : ℝ) / (2 ^ t : ℕ)) ^ (2 * e))
        + 1 / ((2 ^ t : ℕ) : ℝ) ^ (2 * e + 1) ≤ T * (2 : ℝ) ^ (-((t * e : ℕ) : ℝ)) := fun T hT => by
      set u : ℝ := 2 ^ (t * e) with hu
      set z : ℝ := 2 ^ e with hz
      have u0 : 0 < u := by positivity
      have z0 : 0 < z := by positivity
      have uz : ∀ j : ℕ, j ≤ 5 * e → (2 : ℝ) ^ j ≤ u := fun j hj =>
        pow_le_pow_right₀ (by norm_num) (hj.trans (Nat.mul_le_mul_right _ ht))
      have eb : ((2 : ℝ) ^ t) ^ (2 * e) = u * u := by rw [hu, ← pow_mul, ← pow_add]; congr 1; ring
      have e4 : 4 * z ≤ u := by
        rw [hz, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact uz _ (by omega)
      have e8 := mul_le_mul_of_nonneg_left e4 u0.le
      have d1 : 2 / (Fintype.card (Fin (2 * e) → Fin (2 ^ t)) : ℝ) ≤ 1 / 2 * (1 / (u * z)) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; rw [eb]; linarith
      have d2 : (((4 : ℕ) : ℝ) / (2 ^ t : ℕ)) ^ (2 * e) ≤ 1 / (u * z) := by
        push_cast
        rw [div_pow, eb, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ u0.le
        rw [hz, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; exact uz _ (by omega)
      have d3 : 1 / ((2 ^ t : ℕ) : ℝ) ^ (2 * e + 1) ≤ 1 / 2 * (1 / (u * z)) := by
        rw [one_div_mul_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have a : 0 < u * z := by positivity
        have b : u * u ≤ u * u * 2 ^ t := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        push_cast; rw [pow_succ, eb]; linarith
      have d4 : 4 * (1 + ((2 * e * (2 * e + 1) : ℕ) : ℝ)) ≤ z * 2 := by
        rw [hz]; exact_mod_cast small_sq e (by omega)
      have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      rw [rpow_neg (by norm_num), rpow_natCast, ← hu, Nat.cast_add]
      have v0 : (0 : ℝ) ≤ ((2 * e * (2 * e + 1) : ℕ) : ℝ) := by positivity
      generalize ((2 * e * (2 * e + 1) : ℕ) : ℝ) = v at d4 v0 ⊢
      set w := 1 / (u * z) with hw
      have w0 : 0 < w := by positivity
      have f1 := mul_le_mul_of_nonneg_left (add_le_add d1 d2) (show 0 ≤ T + v by linarith)
      have f2 : T * u⁻¹ = T * z * w := by rw [hw]; field_simp
      have f3 : 2 * (T + v) ≤ T * z := by nlinarith only [d4, T1, v0]
      have f4 := mul_le_mul_of_nonneg_right f3 w0.le
      have f5 := mul_le_mul_of_nonneg_right (show 1 ≤ T + v by linarith) w0.le
      linarith
    have b4 : (2 ^ t) ^ 2 = 4 ^ t := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have b5 : 4 ^ 5 ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    have b6 : t ≤ 4 ^ t := (Nat.lt_pow_self (by norm_num)).le
    have b7 := Nat.mul_le_mul_left (e ^ 2) b5
    have b8 := Nat.mul_le_mul_right (e * 4 ^ t) he
    have b9 := Nat.mul_le_mul_left e b6
    refine ⟨⟨_, _, a1, by nlinarith, by rw [b4]; nlinarith, by rw [b4]; nlinarith, ?_, by exact_mod_cast h2,
      ?_, ?_⟩, a2, fun N hN => ?_, word_bits t e ht he⟩
    · exact_mod_cast (by nlinarith : t * e ≤ q)
    · simp [Scheme.alpha, Scheme.EW, ind_pos (a3 _ _ _)]
    · rw [show (2 : ℝ) * (t * e : ℕ) = ((2 * (t * e) : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
      exact_mod_cast hM
    · have b : N ≤ (2 ^ t) ^ (2 * e - e) := by rwa [show 2 * e - e = e by omega, ← pow_mul]
      exact ⟨fun A T hT hA => ((a4 _ T _ b rfl).1 A hA).1.trans (key T hT),
        fun A T hT hA => ((a4 _ T _ b rfl).1 A hA).2.trans (key T hT),
        fun A T hT hA => ((a4 _ T _ b rfl).2 A hA).trans (key T hT)⟩
  · have e1 : (10 : ℝ) ≤ e := by exact_mod_cast he
    have t1 : (5 : ℝ) ≤ t := by exact_mod_cast ht
    have p : (1 : ℝ) ≤ 4 ^ t := one_le_pow₀ (by norm_num)
    have ep := mul_le_mul_of_nonneg_left p (sq_nonneg (e : ℝ))
    have ep' : (0 : ℝ) ≤ e * 4 ^ t := by positivity
    push_cast
    have a0 : 1 ≤ 10 * (e : ℝ) ^ 2 * 4 ^ t / (2 * e * (2 * e + 1)) := by
      rw [one_le_div (by positivity)]; nlinarith
    have a1 : logb 2 (10 * (e : ℝ) ^ 2 * 4 ^ t / (2 * e * (2 * e + 1))) ≤ ((2 * t + 2 : ℕ) : ℝ) := by
      rw [logb_le_iff_le_rpow (by norm_num) (by linarith), rpow_natCast, div_le_iff₀ (by positivity), pow_add,
        pow_mul]
      norm_num; nlinarith
    push_cast at a1
    have a2 := pow_le_pow_left₀ (logb_nonneg (by norm_num) a0) (a1.trans (show 2 * (t : ℝ) + 2 ≤ 2.4 * t by linarith)) 2
    have a3 := mul_le_mul (show 2 * (e : ℝ) * (2 * e + 1) ≤ 5 * e ^ 2 by nlinarith) a2 (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg ((t : ℝ) * e)]
  · obtain ⟨K', -, -, K3⟩ := large (η := 1) (D0 := max K 1) one_pos (le_max_right _ _)
    refine ⟨⌈K'⌉₊ + ⌈K⌉₊ + 4 ^ t, fun e he => ⟨?_, ?_⟩⟩
    · have hm : ⌈K'⌉₊ + ⌈K⌉₊ ≤ t * e := le_trans (Nat.le_of_add_right_le he) (Nat.le_mul_of_pos_left e (by omega))
      generalize t * e = m at *
      have hm' : ((⌈K'⌉₊ + ⌈K⌉₊ : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at hm'
      have c1 := Nat.le_ceil K'
      have c2 := Nat.le_ceil K
      have c3 : (0 : ℝ) ≤ ⌈K'⌉₊ := by positivity
      have c4 : (0 : ℝ) ≤ ⌈K⌉₊ := by positivity
      obtain ⟨Lu, Ld, Ll⟩ := K3 m (by linarith)
      have l2 := log_two_gt_d9
      norm_num at Lu Ld Ll
      refine ⟨by linarith, ?_, by rw [rpow_natCast]; push_cast; rfl⟩
      rw [Nat.cast_pow, logb_pow, Nat.cast_ofNat, logb_self_eq_one (by norm_num), mul_one, logb, ← mul_div_assoc,
        div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_right (le_max_left K 1) (show 0 ≤ log (m : ℝ) by linarith)
      have : 0 ≤ m * log 2 := by positivity
      linarith
    · calc 10 * e ^ 2 * 4 ^ t ≤ 5 ^ 3 * e ^ 2 * e := by gcongr <;> omega
        _ = (5 * e) ^ 3 := by ring
        _ ≤ _ := by gcongr
  · intro hK e he
    have e1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have b6 : (t : ℝ) ≤ 4 ^ t := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
    have p : (0 : ℝ) ≤ 4 ^ t := by positivity
    rw [le_div_iff₀ (by push_cast; positivity)]
    push_cast
    have a := mul_le_mul (hK.trans b6) (show 2 * (e : ℝ) * (2 * e + 1) ≤ 10 * e ^ 2 by nlinarith) (by positivity) p
    linarith
end PlainSigFloors
#print axioms PlainSigFloors.main_instance
