import Theorems.Rfc9380.Field
import Theorems.Sp800186.Auxiliary
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-! I.1 to I.4 and F.2.1: the procedures for square roots. -/
namespace Standards.Rfc9380
variable {p m : ℕ} [NeZero p] [GF.OddPrime p] {F : Type} [Field F] [Basis F p m] [Basis.Lawful F]

/-- 4. -/
theorem CMOV_decide {α : Type} (a b : α) (c : Prop) [Decidable c] : CMOV a b c = if c then b else a := by
  by_cases c <;> simp [CMOV, *]

omit [GF.OddPrime p] in
/-- I.2, G.2.5. -/
theorem isSquare_neg_one_iff : IsSquare (-1 : F) ↔ q F % 4 ≠ 3 := by
  have := finite (F := F); have := Fintype.ofFinite F
  rw [← card_eq, Nat.card_eq_fintype_card]; exact FiniteField.isSquare_neg_one_iff

omit [GF.OddPrime p] in
/-- G.2.6. -/
theorem isSquare_two_iff : IsSquare (2 : F) ↔ q F % 8 ≠ 3 ∧ q F % 8 ≠ 5 := by
  have := finite (F := F); have := Fintype.ofFinite F
  rw [← card_eq, Nat.card_eq_fintype_card]; exact FiniteField.isSquare_two_iff

/-- Euler's criterion in a form that holds for zero. -/
private theorem half (x : F) {k : ℕ} (hk : q F = 2 * k + 1) :
    IsSquare x ∧ x ^ k * x = x ∨ ¬IsSquare x ∧ x ^ k = -1 := by
  obtain rfl : k = (q F - 1) / 2 := by omega
  by_cases hx : x = 0
  · simp [hx]
  · have := pow_half hx; grind

private theorem isSquare_mul_pow (u : F) {v : F} (hv : v ≠ 0) (k : ℕ) : IsSquare (u * v ^ (2 * k + 1)) ↔ IsSquare (u / v) :=
  ⟨fun ⟨r, e⟩ => ⟨r / v ^ (k + 1), by field_simp; linear_combination v * e⟩,
   fun ⟨r, e⟩ => ⟨r * v ^ (k + 1), by rw [(div_eq_iff hv).1 e]; ring⟩⟩

/-- F.2.1.2, steps 1 to 5. -/
theorem ratio_3mod4 (h : q F % 4 = 3) (u : F) {v y : F} (hv : v ≠ 0)
    (hy : y = (v ^ 2 * (u * v)) ^ ((q F - 3) / 4) * (u * v)) :
    IsSquare (u / v) ∧ y ^ 2 * v = u ∨ ¬IsSquare (u / v) ∧ u ≠ 0 ∧ y ^ 2 * v = -u := by
  have : ¬IsSquare (u / v) → u ≠ 0 := fun n e => n (by simp [e])
  have e : y ^ 2 * v = (u * v ^ 3) ^ (2 * ((q F - 3) / 4) + 1) * u := by rw [hy]; ring
  have := half (u * v ^ 3) (k := 2 * ((q F - 3) / 4) + 1) (by omega)
  rw [isSquare_mul_pow u hv 1] at this
  grind

/-- F.2.1.3, steps 1 to 7. -/
theorem ratio_5mod8 (h : q F % 8 = 5) (u : F) {v y i : F} (hv : v ≠ 0) (hi : i ^ 2 = -1)
    (hy : y = ((v ^ 2) ^ 2 * (v ^ 2 * v * u)) ^ ((q F - 5) / 8) * (v ^ 2 * v * u)) :
    IsSquare (u / v) ∧ (y ^ 2 * v = u ∨ y ^ 2 * v = -u) ∨
      ¬IsSquare (u / v) ∧ u ≠ 0 ∧ (y ^ 2 * v = i * u ∨ y ^ 2 * v = -(i * u)) := by
  have : ¬IsSquare (u / v) → u ≠ 0 := fun n e => n (by simp [e])
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← sq_eq_sq_iff_eq_or_eq_neg]
  have e : (y ^ 2 * v) ^ 2 = (u * v ^ 7) ^ (4 * ((q F - 5) / 8) + 2) * u ^ 2 := by rw [hy]; ring
  have := half (u * v ^ 7) (k := 4 * ((q F - 5) / 8) + 2) (by omega)
  rw [isSquare_mul_pow u hv 3] at this
  grind

variable [DecidableEq F] {sqrt : F → F}

/-- I.1. -/
theorem isSqrt_3mod4 (h : q F % 4 = 3) : IsSqrt fun x : F => sqrt_3mod4 x h := fun x hx => by
  have := (half x (k := 2 * ((q F + 1) / 4) - 1) (by omega)).resolve_right fun n => n.1 (is_square_iff.1 hx)
  beta_reduce; rw [sqrt_3mod4, ← pow_mul, show (q F + 1) / 4 * 2 = 2 * ((q F + 1) / 4) - 1 + 1 by omega, pow_succ, this.2]

/-- I.2. -/
theorem isSqrt_5mod8 (s : IsSqrt sqrt) (h : q F % 8 = 5) : IsSqrt fun x => sqrt_5mod8 sqrt x h := fun x hx => by
  have c1 := s.sq (isSquare_neg_one_iff.2 (by omega))
  obtain ⟨k, hk⟩ : ∃ k, q F = 8 * k + 5 := ⟨q F / 8, by omega⟩
  have := ((half x (k := 4 * k + 2) (by omega)).resolve_right fun n => n.1 (is_square_iff.1 hx)).2
  have : (x ^ (k + 1)) ^ 2 = x ∨ (x ^ (k + 1)) ^ 2 = -x := sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination x * this)
  simp only [sqrt_5mod8, CMOV_decide, show (q F + 3) / 8 = k + 1 by omega]
  grind

/-- I.3. -/
theorem isSqrt_9mod16 (s : IsSqrt sqrt) (h : q F % 16 = 9) : IsSqrt fun x => sqrt_9mod16 sqrt x h := fun x hx => by
  have c1 := s.sq (isSquare_neg_one_iff.2 (by omega))
  obtain ⟨k, hk⟩ : ∃ k, q F = 16 * k + 9 := ⟨q F / 16, by omega⟩
  have root {c : F} (hc : c ^ 2 = -1) : sqrt c ^ 2 = c := s.sq <| by
    have : c ^ (4 * (2 * k + 1)) = 1 := by rw [pow_mul, show c ^ 4 = 1 by linear_combination (c ^ 2 - 1) * hc, one_pow]
    have := half c (k := 4 * (2 * k + 1)) (by omega)
    have := neg_one_ne_one (F := F)
    grind
  have c2 := root c1
  have c3 := root (neg_sq (sqrt (-1)) ▸ c1)
  have := ((half x (k := 8 * k + 4) (by omega)).resolve_right fun n => n.1 (is_square_iff.1 hx)).2
  have : ((x ^ (k + 1)) ^ 2) ^ 4 = x ^ 4 := by linear_combination x ^ 3 * this
  simp only [sqrt_9mod16, CMOV_decide, show (q F + 7) / 16 = k + 1 by omega]
  generalize x ^ (k + 1) = t at *
  have : (t ^ 2 - x) * (t ^ 2 + x) * (t ^ 2 - sqrt (-1) * x) * (t ^ 2 + sqrt (-1) * x) = 0 := by grind
  clear * - this c1 c2 c3
  split_ifs <;> grind

/-! ## The loop of I.4 and F.2.1.1 -/

/-- The state before the pass for `i + 1`. -/
private def Invariant (x : F) (i : ℕ) (z t c : F) : Prop := z ^ 2 = x * t ∧ x * t ^ 2 ^ i = x ∧ c ^ 2 ^ i = -1

omit [NeZero p] [GF.OddPrime p] [Basis F p m] [Basis.Lawful F] in
private theorem Invariant.step {x z t c : F} {i : ℕ} (h : Invariant x (i + 1) z t c) :
    Invariant x i (CMOV (z * c) z (t ^ 2 ^ i = 1)) (CMOV (t * (c * c)) t (t ^ 2 ^ i = 1)) (c * c) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [pow_succ, pow_mul] at h2 h3
  simp only [Invariant, CMOV_decide]
  split <;> simp only [mul_pow] <;> grind

omit [NeZero p] [GF.OddPrime p] [Basis F p m] [Basis.Lawful F] [DecidableEq F] in
private theorem Invariant.sq {x z t c : F} (h : Invariant x 0 z t c) : z ^ 2 = x := by simpa [h.1] using h.2.1

private theorem countdown {α : Type} {n : ℕ} (P : ℕ → α → Prop) (f : α → {i // 2 ≤ i ∧ i ≤ n + 1} → α) {s : α}
    (start : P n s) (step : ∀ i h s, P (i + 1) s → P i (f s ⟨i + 2, h⟩)) :
    P 0 ((between 2 (n + 1)).reverse.foldl f s) := by
  have (k : ℕ) (hk : k ≤ n) : P (n - k) (((between 2 (n + 1)).reverse.take k).foldl f s) := by
    induction k with
    | zero => exact start
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by simp [between]; omega), List.foldl_append]
      have := step (n - (k + 1)) (by omega) _ (by rw [show n - (k + 1) + 1 = n - k by omega]; exact ih (by omega))
      simp only [List.foldl_cons, List.foldl_nil]
      convert this
      simp [between]; omega
  simpa [List.take_of_length_le, between] using this n le_rfl

omit [DecidableEq F] in
private theorem constants : ∃ n k, (Sp800186.factorTwos (q F - 1)).2 = n + 1 ∧
    (q F - 1) / 2 ^ (n + 1) = 2 * k + 1 ∧ q F = 2 * ((2 * k + 1) * 2 ^ n) + 1 := by
  have := q_odd (F := F)
  obtain ⟨e, o⟩ := Sp800186.factorTwos_spec (k := q F - 1) (by omega)
  generalize Sp800186.factorTwos (q F - 1) = f at *
  obtain ⟨r, _ | n⟩ := f
  · simp at e o; omega
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by simp at o; omega⟩
  refine ⟨n, k, rfl, by rw [e]; simp, ?_⟩
  rw [pow_succ, ← mul_assoc] at e; simp only at e; omega

omit [NeZero p] [GF.OddPrime p] [Basis F p m] [Basis.Lawful F] [DecidableEq F] in
private theorem squarings (b : F) (i : ℕ) : (between 1 i).foldl (fun b _ => b * b) b = b ^ 2 ^ i :=
  foldl_between (fun j c => c = b ^ 2 ^ (j - 1)) _ (by omega) (by simp) fun j h c e => by
    rw [e, ← sq, ← pow_mul, ← pow_succ]; congr 2; omega

/-- I.4. -/
theorem isSqrt_ts_ct {c4 : F} (h : ¬is_square c4) : IsSqrt fun x => sqrt_ts_ct c4 x h := fun x hx => by
  obtain ⟨n, k, c1, c2, e⟩ := constants (F := F)
  have hx := ((half x e).resolve_right fun n => n.1 (is_square_iff.1 hx)).2
  have hc := ((half c4 e).resolve_left fun n => h (is_square_iff.2 n.1)).2
  rw [pow_mul] at hx hc
  simp only [sqrt_ts_ct, bind_pure_comp, map_pure, List.forIn_pure_yield_eq_foldl, Id.run_pure, squarings]
  rw [c1, c2, show (2 * k + 1 - 1) / 2 = k by omega, show x ^ k * x ^ k * x = x ^ (2 * k + 1) by ring]
  refine Invariant.sq (countdown (fun i (t, z, b, c) => b = t ∧ Invariant x i z t c) _ ?_ ?_).2
  · exact ⟨rfl, by ring, (mul_comm ..).trans hx, hc⟩
  · rintro i _ ⟨t, z, _, c⟩ ⟨rfl, h⟩; exact ⟨rfl, h.step⟩

/-- F.2.1.1. The description of the output holds if `u ≠ 0`. -/
theorem isSqrtRatio {Z u v : F} (hZ : ¬IsSquare Z) (hu : u ≠ 0) (hv : v ≠ 0) : IsSqrtRatio Z u v (sqrt_ratio Z u v) := by
  obtain ⟨n, k, c1, c2, e⟩ := constants (F := F)
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ (n + 1) = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  have hw := half (u * v ^ (2 * j + 1)) e
  have hc := ((half Z e).resolve_left fun n => hZ n.1).2
  rw [isSquare_mul_pow u hv, mul_eq_right₀ (by simp [hu, hv])] at hw
  rw [pow_mul] at hw hc
  simp only [sqrt_ratio, bind_pure_comp, map_pure, List.forIn_pure_yield_eq_foldl, Id.run_pure]
  rw [c1, c2, hj, show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.add_sub_cancel,
    Nat.add_sub_cancel]
  generalize ha : (u * ((v ^ j) ^ 2 * v)) ^ k * v ^ j = a
  rw [show (u * v ^ (2 * j + 1)) ^ (2 * k + 1) = a * u * (a * v) by rw [← ha]; ring] at hw
  have := neg_one_ne_one (F := F)
  rw [← is_square_iff] at hw
  obtain ⟨s, hw⟩ | ⟨s, hw⟩ := hw <;> simp only [IsSqrtRatio, s, hw, this, ite_true, decide_true, decide_false, true_and]
  all_goals refine Invariant.sq (countdown (fun i (s : F × F × F) => Invariant _ i s.2.1 s.2.2 s.1) _ ?_ fun _ _ _ => .step)
  · exact ⟨by simp [CMOV]; field_simp, by simp [CMOV, hw], hc⟩
  · exact ⟨by simp only [CMOV, ite_true]; field_simp; ring, by simp only [CMOV, ite_true]; rw [mul_pow, hw, hc]; ring, hc⟩

omit [NeZero p] [GF.OddPrime p] [Basis.Lawful F] in
/-- F.2.1.1: for `u = 0` the procedure returns False, though 0 is a square. -/
theorem sqrt_ratio_zero (Z v : F) : sqrt_ratio Z 0 v = (false, 0) := by
  simp only [sqrt_ratio, bind_pure_comp, map_pure, List.forIn_pure_yield_eq_foldl, Id.run_pure]
  refine Prod.ext (by simp) (List.foldlRecOn (motive := fun s : F × F × F => s.2.1 = 0) _ _ (by simp [CMOV]) ?_)
  rintro ⟨c, _, t⟩ rfl i _; simp [CMOV]

/-- F.2.1.2. -/
theorem isSqrtRatio_3mod4 (s : IsSqrt sqrt) (h : q F % 4 = 3) {Z v : F} (hZ : ¬IsSquare Z) (u : F) (hv : v ≠ 0) :
    IsSqrtRatio Z u v (sqrt_ratio_3mod4 sqrt Z u v h) := by
  have c2 := s.sq (isSquare_mul (mt isSquare_neg_one_iff.1 (not_not.2 h)) hZ)
  have := ratio_3mod4 h u hv rfl
  rw [← is_square_iff] at this
  have := two_ne_zero (F := F)
  simp only [sqrt_ratio_3mod4, IsSqrtRatio, CMOV_decide, neg_one_mul] at c2 ⊢
  generalize (v ^ 2 * (u * v)) ^ ((q F - 3) / 4) * (u * v) = y at *
  grind

/-- F.2.1.3. -/
theorem isSqrtRatio_5mod8 (s : IsSqrt sqrt) (h : q F % 8 = 5) {Z v : F} (hZ : ¬IsSquare Z) (u : F) (hv : v ≠ 0) :
    IsSqrtRatio Z u v (sqrt_ratio_5mod8 sqrt Z u v h) := by
  have c2 := s.sq (isSquare_neg_one_iff.2 (by omega))
  have n2 : ¬IsSquare (sqrt (-1)) := by
    have := half (sqrt (-1)) (k := 2 * (2 * (q F / 8) + 1)) (by omega)
    rw [pow_mul, c2, Odd.neg_one_pow ⟨_, rfl⟩] at this
    have := two_ne_zero (F := F)
    grind
  have c3 := s.sq (x := Z / sqrt (-1)) (div_eq_mul_inv Z _ ▸ isSquare_mul hZ (by simpa using n2))
  have := ratio_5mod8 h u hv c2 rfl
  rw [← is_square_iff] at this
  have := two_ne_zero (F := F)
  simp only [sqrt_ratio_5mod8, IsSqrtRatio, CMOV_decide]
  generalize ((v ^ 2) ^ 2 * (v ^ 2 * v * u)) ^ ((q F - 5) / 8) * (v ^ 2 * v * u) = y, sqrt (Z / sqrt (-1)) = c at *
  generalize sqrt (-1) = i at *
  split_ifs <;> grind

end Standards.Rfc9380
