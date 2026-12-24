-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.AdaptiveForger
import SignatureFloors.HonestLengthFloor
/-! The level form for adaptive verifiers: keep the messages that verify most often, then choose the parameters. -/
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner

/-- n elements whose mean is at least the mean of all -/
lemma exists_top {α : Type} (a : α → ℝ) {n : ℕ} (hn : 0 < n) : ∀ (d : ℕ) (U : Finset α), U.card = n + d →
    ∃ T : Finset α, T.card = n ∧ n * ∑ x ∈ U, a x ≤ U.card * ∑ x ∈ T, a x
  | 0, U, h => ⟨U, h, by rw [h]; rfl⟩
  | d + 1, U, h => by
      obtain ⟨x, h1, h2⟩ := exists_min_image U a (card_pos.1 (by omega))
      have c : (U.erase x).card = n + d := by rw [card_erase_of_mem h1, h]; rfl
      obtain ⟨T, t1, t2⟩ := exists_top a hn d _ c
      have s := card_nsmul_le_sum U a _ h2
      have e := add_sum_erase U a h1
      rw [nsmul_eq_mul, h] at s
      rw [c] at t2
      refine ⟨T, t1, le_of_mul_le_mul_left (a := ((n + d : ℕ) : ℝ)) ?_ (by positivity)⟩
      change _ ≤ ∑ x ∈ U, a x at s
      rw [← e] at s ⊢
      rw [h]; push_cast at *
      linarith [mul_le_mul_of_nonneg_left t2 (show (0 : ℝ) ≤ n + (d + 1) by positivity),
        mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) n)]

lemma Q.cut_sub {X Y α : Type} (d : α) (f : X → Y) {z : X} : ∀ (t : Q X Y α) n (c : X → Option Y),
    (∀ x y, c x = some y → f x = y) → z ∈ (t.cut d n c).calls f → z ∈ t.calls f
  | .ret _, _, _, _ => id
  | .ask x k, n, c, hc => by
      unfold Q.cut
      split
      · rename_i y hy
        exact fun h => List.mem_cons_of_mem _ (hc x y hy ▸ Q.cut_sub d f _ n c hc h)
      · split_ifs
        · simp [Q.calls]
        · refine fun h => List.mem_cons.2 ((List.mem_cons.1 h).imp_right (Q.cut_sub d f _ _ _ fun w y hw => ?_))
          by_cases e : w = x
          · subst e; simpa using hw
          · rw [Function.update_of_ne e] at hw; exact hc w y hw

lemma al_par (c0 : ℕ) {Q0 q : ℕ} {lam x y L : ℝ} (h2 : 2 ≤ q) (hL : (2 : ℝ) ^ L = q) (L1 : 1 ≤ L)
    (l1 : lam ≤ q) (l2 : (28800 * (c0 + 1) ^ 2 : ℕ) * L ≤ lam) (y0 : 0 ≤ y)
    (hy : 2 ^ y * ((1 + Q0) * (q : ℝ) ^ (28800 * (c0 + 1) ^ 2)) = 2 ^ x) (hx : x ≤ lam / 16) :
    ∃ k J : ℕ, 2 ≤ k ∧ 1 ≤ J ∧ 16 ≤ lam ∧ 120 * (k : ℝ) ≤ q ∧
      1 / (28800 * (c0 + 1) ^ 2 : ℕ) * lam ^ 2 * y / L ^ 2 ≤ J * k * (lam / 8) ∧
      (1 + Q0) * PL Q0 (3 * q * q ^ 5) k J (lam / 4) (1 / 4) (1 / 4) ^ (c0 * (J + 1)) ≤ 2 ^ x ∧
      PL Q0 (3 * q * q ^ 5) k J (lam / 4) (1 / 4) (1 / 4) ^ (c0 * k) ≤ 2 ^ (lam / 8) := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have q1 : (1 : ℝ) ≤ q := by linarith
  have c1 : (1 : ℝ) ≤ c0 + 1 := le_add_of_nonneg_left (by positivity)
  push_cast at l2 ⊢
  have cL : 1 ≤ ((c0 : ℝ) + 1) * L := by nlinarith
  have l3 : 28800 * ((c0 + 1) * L) ≤ lam := by nlinarith
  have Q1 : (1 : ℝ) ≤ 1 + Q0 := le_add_of_nonneg_right (by positivity)
  have y1 : (1 : ℝ) ≤ 2 ^ y := one_le_rpow (by norm_num) y0
  have w1 : (1 : ℝ) ≤ (q : ℝ) ^ (28800 * (c0 + 1) ^ 2) := one_le_pow₀ q1
  have yx : y ≤ x := (rpow_le_rpow_left_iff (x := 2) (by norm_num)).1 (by
    rw [← hy]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le Q1 w1))
  have lQ : log (1 + Q0) ≤ x := by
    have a : (1 + Q0 : ℝ) ≤ 2 ^ x := by
      rw [← hy]
      exact (le_mul_of_one_le_right (by positivity) w1).trans (le_mul_of_one_le_left (by positivity) y1)
    have b := log_le_log (by positivity) a
    rw [log_rpow two_pos] at b
    nlinarith [log_two_lt_d9]
  have lQ0 := log_nonneg Q1
  have k0' : 2 ≤ lam / (120 * ((c0 + 1) * L)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have k1 := Nat.floor_le (zero_le_two.trans k0')
  have k2 := Nat.lt_floor_add_one (lam / (120 * ((c0 + 1) * L)))
  have k3 : 2 ≤ ⌊lam / (120 * ((c0 + 1) * L))⌋₊ := Nat.le_floor (by exact_mod_cast k0')
  generalize ⌊lam / (120 * ((c0 + 1) * L))⌋₊ = k at k1 k2 k3
  have j1 := Nat.floor_le (show 0 ≤ y / (15 * ((c0 + 1) * L)) by positivity)
  have j2 := Nat.lt_floor_add_one (y / (15 * ((c0 + 1) * L)))
  generalize ⌊y / (15 * ((c0 + 1) * L))⌋₊ = j at j1 j2
  have k4 := (le_div_iff₀ (by positivity)).1 k1
  have kq : 120 * (k : ℝ) ≤ q := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have jq : ((j + 1 : ℕ) : ℝ) ≤ q := by
    have := div_le_self y0 (show 1 ≤ 15 * (((c0 : ℝ) + 1) * L) by linarith); push_cast; linarith
  have hP : PL Q0 (3 * q * q ^ 5) k (j + 1) (lam / 4) (1 / 4) (1 / 4) ≤ (q : ℝ) ^ 15 := by
    unfold PL
    calc _ ≤ ((3 * q * q ^ 5 : ℕ) : ℝ) * q * q * q / (1 / 4 * (1 / 4)) := by
          have z0 : 0 ≤ lam / 4 + log (1 + Q0) := by linarith
          gcongr _ * ?_ * ?_ * ?_ / _ <;> linarith
      _ = 48 * q ^ 9 := by push_cast; ring
      _ ≤ q ^ 6 * q ^ 9 := by gcongr; exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two q2 6)
      _ = _ := by ring
  have P0 : 0 ≤ PL Q0 (3 * q * q ^ 5) k (j + 1) (lam / 4) (1 / 4) (1 / 4) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have pw : ∀ (n : ℕ) (z : ℝ), L * n ≤ z → (q : ℝ) ^ n ≤ 2 ^ z := fun n z h => by
    rw [← hL, ← rpow_natCast, ← rpow_mul (by norm_num)]; exact rpow_le_rpow_of_exponent_le (by norm_num) h
  refine ⟨k, j + 1, k3, by omega, by linarith, kq, ?_, ?_, (pow_le_pow_left₀ P0 hP _).trans ?_⟩
  · calc _ = y / (15 * ((c0 + 1) * L)) * (lam / (120 * ((c0 + 1) * L)) / 2) * (lam / 8) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by push_cast; linarith) (by linarith) (by linarith)
          (by positivity)) (by linarith)
  · calc _ ≤ (1 + Q0) * ((q : ℝ) ^ 15) ^ (c0 * (j + 1 + 1)) := by gcongr
      _ = q ^ (15 * c0 * j) * ((1 + Q0) * (q : ℝ) ^ (30 * c0)) := by ring
      _ ≤ _ := by
          rw [← hy]
          refine mul_le_mul (pw _ _ ?_) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by nlinarith))
            (by positivity)) (by positivity) (by positivity)
          rw [le_div_iff₀ (by positivity)] at j1
          have : (0 : ℝ) ≤ j * L := by positivity
          push_cast; linarith
  · rw [← pow_mul]
    refine pw _ _ ?_
    have : (0 : ℝ) ≤ k * L := by positivity
    push_cast; linarith

theorem adaptiveLengthFloor : AdaptiveLengthFloor := by
  obtain ⟨c0, H⟩ := adaptiveFloorSingle
  refine ⟨28800 * (c0 + 1) ^ 2, by positivity, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc S0 Q0 q v qs l lam hb hY hs hS h2 h1 hα l1 l2 hM hL
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have L1 : 1 ≤ logb 2 q := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using q2
  have G0 : 0 < min (qs : ℝ) (2 ^ (lam / 16)) := lt_min (by exact_mod_cast h1) (by positivity)
  have G1 := min_le_left (qs : ℝ) (2 ^ (lam / 16))
  have G2 := (logb_le_iff_le_rpow one_lt_two G0).2 (min_le_right _ _)
  generalize min (qs : ℝ) (2 ^ (lam / 16)) = G at *
  have d1 : 1 ≤ (1 + Q0) * (q : ℝ) ^ (28800 * (c0 + 1) ^ 2) := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ (by linarith))
  have c8 : (8 : ℝ) ≤ (28800 * (c0 + 1) ^ 2 : ℕ) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) c0]
  have vL : 0 ≤ 6 * v * logb 2 q := by positivity
  have hy := rpow_logb two_pos (by norm_num) (div_pos G0 (one_pos.trans_le d1))
  have yx := logb_le_logb_of_le one_lt_two (div_pos G0 (one_pos.trans_le d1)) (div_le_self G0.le d1)
  generalize logb 2 (G / _) = y at *
  by_contra hc
  replace hc := not_le.1 hc
  have y0 : 0 ≤ y := le_of_not_gt fun h => by
    have a : 1 / ((28800 * (c0 + 1) ^ 2 : ℕ) : ℝ) * lam ^ 2 * y / logb 2 q ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨k, J, a1, a2, a3, a4, a5, a6, a7⟩ := al_par c0 (Q0 := Q0) h2
    (rpow_logb two_pos (by norm_num) (by linarith)) L1 l1 l2 y0 (x := logb 2 G) (by
      rw [hy, rpow_logb two_pos (by norm_num) G0, div_mul_cancel₀ _ (one_pos.trans_le d1).ne']) G2
  rw [rpow_logb two_pos (by norm_num) G0] at a6
  have lq : l ≤ q ^ 3 := by
    have a : 1 / ((28800 * (c0 + 1) ^ 2 : ℕ) : ℝ) * lam ^ 2 * y / logb 2 q ^ 2 ≤ 1 * q ^ 2 * q / 1 := by
      gcongr
      exacts [(div_le_one (by linarith)).2 (by linarith), by linarith, one_le_pow₀ L1]
    exact_mod_cast (show (l : ℝ) ≤ q ^ 3 by linarith)
  -- the messages that verify most often
  obtain ⟨f0⟩ := law_nonempty (Law.pi sc.μ)
  obtain ⟨r0⟩ := law_nonempty sc.coin0
  obtain ⟨r1⟩ := law_nonempty sc.coin
  have n0 : 0 < ⌈(2 : ℝ) ^ lam⌉₊ := Nat.ceil_pos.2 (by positivity)
  have n1 := Nat.le_ceil ((2 : ℝ) ^ lam)
  have n2 : ⌈(2 : ℝ) ^ lam⌉₊ ≤ 2 ^ q := Nat.ceil_le.2 (by
    rw [Nat.cast_pow, ← rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by norm_num) l1)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.ceil_le.2 hM)
  obtain ⟨M0, m1, m2⟩ := exists_top (fun m => sc.EW fun r f => sc.coin.E fun r' => ind (sc.Acc r f (m, r') f))
    n0 d univ hd
  generalize ⌈(2 : ℝ) ^ lam⌉₊ = n at *
  have : Nonempty M0 := (card_pos.1 (m1 ▸ n0)).to_subtype
  have cM : Fintype.card M0 = n := by simp [m1]
  let p : S → S0 := fun s => if h : s ∈ S0 then ⟨s, h⟩ else ⟨_, hs r0 f0 (Classical.arbitrary M) r1⟩
  have hv := Scheme.narrow_verT (sc := sc) (e := (Subtype.val : M0 → M)) (g := Subtype.val) (p := p) f0
    (Fintype.card X) (fun _ _ _ => card_le_univ _) fun r f m r' => by simp only [p, dif_pos (hs r f m r')]
  have hj := Scheme.narrow_joint f0 _ (v' := min v q) ⟨hb.gen, hb.run, fun r f ρ =>
    le_min (hb.ver r f ρ) ((card_le_card subset_union_right).trans (hb.run r f ρ))⟩ hv
  have hα' : 1 / 2 ≤ ((sc.narrow (Subtype.val : M0 → M) Subtype.val p f0 (Fintype.card X)).cut f0 Q0 q
      (min v q)).alpha := by
    have u : ∀ (Z : Type) [Fintype Z] [Nonempty Z] (g : Z → ℝ), (Law.unif Z).E g = (∑ z, g z) / Fintype.card Z :=
      fun Z _ _ g => by simp [Law.E, Law.unif, mul_sum, div_eq_inv_mul]
    simp only [Scheme.alpha, Scheme.cut_acc f0 hj]
    simp only [Scheme.Acc, hv]
    simp only [Scheme.alpha, Scheme.EW, Scheme.rho, Law.E_prod, Law.E_comm _ (Law.unif _)] at hα ⊢
    rw [u] at hα ⊢
    refine hα.trans ((div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)).2 ?_)
    rw [cM, mul_comm, mul_comm _ (Fintype.card M : ℝ)]
    exact m2.trans_eq (by rw [← sum_coe_sort M0]; rfl)
  -- the forger
  obtain ⟨-, -, -, -, P16, -⟩ := lf_setup (Q0 := Q0) (q := 3 * q * q ^ 5) (η := 1 / 4) (δ := 1 / 4) (γ := lam / 4)
    (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) a1 a2 (by linarith)
  have e7 : logb 2 (32 / (1 / 4)) = 7 := by
    rw [show (32 : ℝ) / (1 / 4) = 2 ^ 7 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]; norm_num
  have en : ∀ n : ℕ, ((2 : ℝ) ^ (lam / 16)) ^ n = 2 ^ (lam / 16 * n) := fun n => by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
  have u2 : (2 : ℝ) ≤ 2 ^ (lam / 16) := by
    simpa using rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 : ℝ) ≤ lam / 16 by linarith)
  have e2 : (2 : ℝ) ^ (lam / 8) = (2 ^ (lam / 16)) ^ 2 := by rw [en]; congr 1; push_cast; ring
  have e4 : (2 : ℝ) ^ (lam / 4) = (2 ^ (lam / 16)) ^ 4 := by rw [en]; congr 1; push_cast; ring
  have e16 : (2 : ℝ) ^ lam = (2 ^ (lam / 16)) ^ 16 := by rw [en]; congr 1; push_cast; ring
  have Gu := (logb_le_iff_le_rpow one_lt_two G0).1 G2
  have W0 := pow_pos (lt_of_lt_of_le (by norm_num) P16) (c0 * k)
  obtain ⟨N, T, A, b1, b2, b3, b4⟩ := H X Y M0 R0 R SK PK S0 ((sc.narrow (Subtype.val : M0 → M) Subtype.val p f0
    (Fintype.card X)).cut f0 Q0 q (min v q)) Q0 q (min v q) (3 * q) q (q ^ 5) k J l (1 / 4) (1 / 4)
    (lam / 4) _ _ (Scheme.cut_bounds ..)
    (fun k m s f hf x hx => by
      have := Q.cut_sub _ f _ _ _ (by simp) hx
      simp only [Scheme.narrow, if_pos (card_le_univ _)] at this
      exact hY k _ _ f hf x this)
    (by simpa using hS) (by omega) (by omega) (Nat.one_le_pow _ _ (by omega))
    (by
      refine (Nat.mul_le_mul (Nat.mul_le_mul (cM.le.trans n2) (show _ ≤ 2 ^ (l + 1) by simpa using hS))
        (Nat.pow_le_pow_right (by positivity) (show _ ≤ q + 1 by omega))).trans ?_
      rw [← pow_mul, ← pow_add, ← pow_add]
      refine Nat.pow_le_pow_right two_pos ?_
      nlinarith [Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) (le_refl (q ^ 3)), Nat.mul_le_mul h2 (le_refl (q ^ 2)),
        Nat.mul_le_mul h2 (le_refl q)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a1 a2 (by linarith) rfl rfl
    (by
      have k0 : (2 : ℝ) ≤ k := by exact_mod_cast a1
      have i1 : logb 2 (4 * (k : ℝ) ^ 2 * ((3 * q : ℕ) : ℝ) ^ 3) ≤ 6 * logb 2 q := by
        refine (logb_le_logb_of_le one_lt_two (by positivity) (y := (q : ℝ) ^ 6) ?_).trans_eq (by simp [logb_pow])
        calc _ = 108 * (k : ℝ) * k * q ^ 3 := by push_cast; ring
          _ ≤ q * q ^ 2 * q ^ 3 := by gcongr ?_ * ?_ * _ <;> nlinarith
          _ = _ := by ring
      have i2 := mul_le_mul (Nat.cast_le.2 (min_le_left v q)) i1 (logb_nonneg one_lt_two (by
        push_cast; nlinarith [one_le_pow₀ (n := 3) (show (1 : ℝ) ≤ 3 * q by linarith)])) (Nat.cast_nonneg v)
      have i3 := (logb_le_logb_of_le one_lt_two (by positivity) a6).trans G2
      have i4 := mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left i3 zero_le_two) (lam / 4))
        (show (0 : ℝ) ≤ J * k by positivity)
      rw [e7]; linarith)
    (by
      rw [cM]
      refine (mul_le_mul (a6.trans Gu) a7 W0.le (by positivity)).trans (le_trans ?_ n1)
      rw [e2, e16, ← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by norm_num))
    (by have := (sub_le_sub_right hα' _).trans (Scheme.lc_good _ (1 / 4)); linarith)
  have lv := ((Scheme.cut_adv f0 hj A).trans (sc.narrow_adv _ _ f0 _ Subtype.val_injective A)).trans
    (hL _ N (T + 1) (Nat.cast_le.1 ((b1.trans a6).trans G1)) (by omega) fun k =>
      Early.onSig_ok _ _ _ _ _ _ ⟨(b3 k).1, (b3 k).2.mono (by omega)⟩)
  have hN := (b1.trans a6).trans Gu
  have hT := b2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN 2)
    (by positivity)) a7 W0.le (by positivity))
  have z := ((one_div_le_one_div_of_le W0 a7).trans b4).trans lv
  rw [e2, e4] at hT
  rw [e2, e16] at z
  generalize (2 : ℝ) ^ (lam / 16) = u at *
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at z
  push_cast at z
  have u8 : u ≤ u ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have y1 := mul_le_mul_of_nonneg_right (show (N : ℝ) + (T + 1) ≤ 3 * u ^ 8 by linarith) (sq_nonneg u)
  have y2 := mul_lt_mul_of_pos_left (show 3 < u ^ 6 from lt_of_lt_of_le (by norm_num)
    (pow_le_pow_left₀ zero_le_two u2 6)) (pow_pos (show 0 < u by linarith) 10)
  linarith
end PlainSigFloors
#print axioms PlainSigFloors.adaptiveLengthFloor
