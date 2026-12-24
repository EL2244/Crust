import ConstantNoise.Compression.Biases

/-! # The digits of one register are nearly exact

A register is compared with a uniform fraction X / N, where N is divisible by all the bounds that are still to come. The
digits of such a fraction are exactly uniform. The register lags slightly behind it, and has the same digit unless the
fraction lies just above a multiple of 1 / b. -/

noncomputable section
namespace ConstantNoise.Compression
open Finset
variable {S e b q : ℕ}

/-- Round the fraction V / S down to a multiple of e / S and multiply it by b. This gives a digit and a new fraction. -/
def leadingDigit (S e b V : ℕ) : ℕ × ℕ := (b * (V / e * e) / S, b * (V / e * e) % S)

/-- The digit below `b` and the new content of a register, in draw `j` after a filling. -/
def drawDigit (j b : ℕ) : ℕ → ℕ × ℕ := leadingDigit (2 ^ 416) (2 ^ (16 * j)) b

/-- How far one digit of draw `j` may be from uniform. -/
def drawLoss (j : ℕ) : ℝ := 2 ^ 14 * 2 ^ (16 * j) / 2 ^ 416

/-- A register with the law `ν` is good for the draws from `j` to 15. Whatever the next bound is, the digit is nearly uniform,
and given the digit the register is good for the later draws. -/
def GoodRegister (j : ℕ) (ν : Law ℕ) : Prop :=
  if j < 16 then ∀ b, 0 < b → b ≤ 8192 → ∃ next : ℕ → Law ℕ, (∀ d < b, GoodRegister (j + 1) (next d)) ∧
    Close (drawLoss j) (ν.map (drawDigit j b)) ((digitBelow b).bind fun d => (next d).map (d, ·))
  else True
termination_by 16 - j

theorem goodRegister_empty (ν : Law ℕ) : GoodRegister 16 ν := by
  rw [GoodRegister]
  trivial

/-- The cell from X / N to (X + 1) / N lies between V / S and (V + lag) / S. -/
def Lags (S lag N X V : ℕ) : Prop := V * N ≤ X * S ∧ (X + 1) * S ≤ (V + lag) * N

theorem lags_div (lag : 0 < e) (pos : 0 < q) (X : ℕ) : Lags S e (S * q) X (X / q) := by
  constructor
  · nlinarith [Nat.mul_le_mul_right S (Nat.div_mul_le_self X q)]
  · nlinarith [Nat.mul_le_mul_right S (Nat.lt_div_mul_add (a := X) pos), Nat.mul_le_mul_right (S * q) lag]

/-- If the new fraction X / N is not too small, the register has the exact digit `d`. -/
theorem Lags.step {N d X V : ℕ} (h : Lags S e (b * N) (X + N * d) V) (pos : 0 < e) (small : b ≤ 8192) (lt : X < N)
    (large : 2 ^ 14 * e * N < (X + 1) * S) :
    (leadingDigit S e b V).1 = d ∧ Lags S (2 ^ 16 * e) N X (leadingDigit S e b V).2 := by
  obtain ⟨lo, hi⟩ := h
  have masked := Nat.div_mul_le_self V e
  have near : V ≤ V / e * e + e := (Nat.lt_div_mul_add pos).le
  simp only [leadingDigit]
  generalize V / e * e = M at masked near
  have lo' : b * M * N ≤ X * S + d * S * N := by nlinarith [Nat.mul_le_mul_right (b * N) masked]
  have hi' : (X + 1) * S + d * S * N ≤ b * M * N + 2 ^ 14 * e * N := by
    nlinarith [Nat.mul_le_mul_right (b * N) near, Nat.mul_le_mul_right (e * N) small]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_right (show d * S * N ≤ b * M * N by omega) (by omega))
  rw [hr] at lo' hi' ⊢
  rw [Nat.add_mul (d * S)] at lo' hi'
  have posS : 0 < S := Nat.pos_of_mul_pos_left (by omega : 0 < (X + 1) * S)
  have below : r < S := Nat.lt_of_mul_lt_mul_right (a := N) (by nlinarith [Nat.mul_lt_mul_of_pos_right lt posS])
  rw [Nat.mul_add_mod_of_lt below, Nat.add_comm, Nat.add_mul_div_right _ _ posS, Nat.div_eq_of_lt below]
  exact ⟨Nat.zero_add d, by omega, by nlinarith [Nat.zero_le (e * N)]⟩

theorem pr_val_lt (N c : ℕ) [NeZero N] : ((unif (Fin N)).pr fun X => X.val < c) ≤ c / N := by
  rw [pr_unif, Fin.card_filter_val_lt, Fintype.card_fin]
  gcongr
  exact min_le_right N c

/-- **One draw.** A register that lags behind a uniform fraction gives a nearly uniform digit, and then lags behind a new
uniform fraction. -/
theorem exists_next [NeZero S] [NeZero b] [NeZero q] (lag : 0 < e) (small : b ≤ 8192) {content : ℕ → ℕ}
    (lags : ∀ X < b * (S * q), Lags S e (b * (S * q)) X (content X)) :
    ∃ next : ℕ → ℕ → ℕ, (∀ d < b, ∀ X < S * q, Lags S (2 ^ 16 * e) (S * q) X (next d X)) ∧
      Close (2 ^ 14 * e / S) (law fun X : Fin (b * (S * q)) => leadingDigit S e b (content X))
        ((digitBelow b).bind fun d => law fun X : Fin (S * q) => (d, next d X)) := by
  have agrees {d X} (hd : d < b) (hX : X < S * q) (large : ¬ X < 2 ^ 14 * e * q) :=
    (lags (X + S * q * d) (by generalize S * q = N at hX; nlinarith)).step lag small hX <|
      calc _ = 2 ^ 14 * e * q * S := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_neZero S)
  -- Where the new fraction is too small, we start again from it.
  let next (d X : ℕ) := if X < 2 ^ 14 * e * q then X / q else (leadingDigit S e b (content (X + S * q * d))).2
  refine ⟨next, fun d hd X hX => ?_, ?_⟩
  · simp only [next]
    split_ifs with bad
    · exact lags_div (by omega) (Nat.pos_of_neZero q) X
    · exact (agrees hd hX bad).2
  have close := close_map_map (unif (Fin b × Fin (S * q))) (fun p => leadingDigit S e b (content (finProdFinEquiv p)))
    fun p => (p.1.val, next p.1 p.2)
  rw [unif_map, unif_map, law_equiv finProdFinEquiv fun X => leadingDigit S e b (content X), law_prod] at close
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne b)
  refine close.mono ?_
  calc _ ≤ (unif (Fin (b + 1) × Fin (S * q))).pr fun p => p.2.val < 2 ^ 14 * e * q := by
        refine Law.pr_mono _ fun p differ => by_contra fun large => ?_
        exact differ (Prod.ext (agrees p.1.2 p.2.2 large).1 (ite_eq_right large).symm)
    _ ≤ (2 ^ 14 * e * q : ℕ) / (S * q : ℕ) := by
        rw [pr_unif_snd fun X : Fin (S * q) => X.val < 2 ^ 14 * e * q]
        exact pr_val_lt _ _
    _ = _ := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (NeZero.ne q))

/-- The number `D` is a multiple of all bounds, and `N` has a factor `D` for each draw that is left. -/
theorem goodRegister_of_lags {D : ℕ} (multiple : ∀ b, 0 < b → b ≤ 8192 → b ∣ D) (left : ℕ) {j N : ℕ} [NeZero N]
    (sum : j + left = 16) (divides : 2 ^ 416 * D ^ left ∣ N) {content : ℕ → ℕ}
    (lags : ∀ X < N, Lags (2 ^ 416) (2 ^ (16 * j)) N X (content X)) : GoodRegister j (law fun X : Fin N => content X) := by
  induction left generalizing j N content with
  | zero => exact (show j = 16 from sum) ▸ goodRegister_empty _
  | succ left ih =>
    rw [GoodRegister, ite_eq_left (by omega)]
    intro b pos small
    obtain ⟨q, rfl, later⟩ : ∃ q, N = b * (2 ^ 416 * q) ∧ D ^ left ∣ q := by
      obtain ⟨c, rfl⟩ := divides
      obtain ⟨c', e⟩ := multiple b pos small
      exact ⟨D ^ left * (c' * c), by generalize 2 ^ 416 = S; rw [pow_succ]; nth_rw 2 [e]; ring, Dvd.intro _ rfl⟩
    have : NeZero b := ⟨pos.ne'⟩
    have : NeZero q := ⟨right_ne_zero_of_mul (right_ne_zero_of_mul (NeZero.ne (b * (2 ^ 416 * q))))⟩
    obtain ⟨next, lags', close⟩ := exists_next (Nat.two_pow_pos _) small lags
    refine ⟨fun d => law fun X : Fin (2 ^ 416 * q) => next d X, fun d hd => ?_, close.mono ?_⟩
    · refine ih (by omega) (mul_dvd_mul_left _ later) ?_
      rw [Nat.mul_succ, Nat.add_comm _ 16, pow_add 2 16]
      exact lags' d hd
    · rw [drawLoss, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- The first bits of a uniform fraction are uniform. -/
theorem law_div (bits : ℕ) [NeZero q] : (law fun X : Fin (2 ^ bits * q) => X.val / q) = law (num : Str bits → ℕ) := by
  rw [← law_equiv finProdFinEquiv, ← law_equiv (Complexity.binEquiv bits),
    ← law_fst (Ξ := Fin q) fun x => num (Complexity.binEquiv bits x)]
  refine law_congr fun p => Eq.trans ?_ (Complexity.num_bin p.1.2).symm
  exact (Nat.add_mul_div_left _ _ (Nat.pos_of_neZero _)).trans (by rw [Nat.div_eq_of_lt p.2.2, Nat.zero_add])

/-- **A freshly filled register is good for 16 draws.** -/
theorem goodRegister_fresh : GoodRegister 0 (law (num : Str 416 → ℕ)) := by
  obtain ⟨D, pos, multiple⟩ : ∃ D, 0 < D ∧ ∀ b, 0 < b → b ≤ 8192 → b ∣ D :=
    ⟨_, Nat.factorial_pos 8192, fun _ => Nat.dvd_factorial⟩
  have : NeZero (D ^ 16) := ⟨(Nat.pow_pos pos).ne'⟩
  rw [← law_div (q := D ^ 16) 416]
  exact goodRegister_of_lags multiple 16 rfl dvd_rfl (content := (· / D ^ 16)) fun X _ =>
    lags_div (Nat.two_pow_pos _) (Nat.pos_of_neZero _) X

end ConstantNoise.Compression
