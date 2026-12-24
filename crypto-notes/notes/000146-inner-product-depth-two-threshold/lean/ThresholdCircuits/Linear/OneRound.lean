import ThresholdCircuits.Linear.Near

/-!
# From being near a span back to an expansion

If every multiple `T / 2 ^ j` is close to the span plus an integer function `Z j`, then the differences
`Z j - 2 Z (j + 1)` are binary digits of `T`, and each of them is close to the span. This is an expansion with one
round, whose remainders are heavy.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Counters

variable {Ω O : Type} [Fintype O] {T : Ω → ℤ} {G : O → Ω → ℤ} {P B : ℕ}

/-- The counters of a term of one round. -/
def Counters.single (place exponent weight : ℤ) : Counters
  | _, .place => place
  | _, .exponent => exponent
  | _, .weight => weight

/-- Binary digits `D j`, each split into parts with the denominator `2 ^ P`, are an expansion with one round. -/
theorem Expands.one_round {n : ℕ} {a : ℤ} (weight : O → ℤ) {val : Fin n → O → ℤ} {D : Fin n → ℤ}
    (digits : ∑ j, 2 ^ j.1 * D j = a) (parts : ∀ j, ∑ s, val j s = 2 ^ P * D j)
    (mass : ∑ j, ∑ s, (2 : ℝ) ^ weight s * |(val j s : ℝ)| ≤ 2 ^ P) :
    Expands 1 a (fun p : Fin n × O => .single p.1.1 (p.1.1 - P) (weight p.2)) (fun p => val p.1 p.2) 1 := by
  have digit (j : Fin n) : ∑ s, (val j s : ℝ) = 2 ^ P * D j := mod_cast parts j
  have unfolded (φ : Counters → ℝ) :
      digitSum 1 0 (fun p : Fin n × O => .single p.1.1 (p.1.1 - P) (weight p.2)) (fun p => val p.1 p.2) φ =
        ∑ j : Fin n, ∑ s, φ (.single j.1 (j.1 - P) (weight s)) * (2 ^ P)⁻¹ * val j s := by
    simp [digitSum, exponent, Fintype.sum_prod_type, Counters.single]
  refine ⟨zero_le_one, ?_, fun r hr φ known => ?_, fun r hr φ _ c bound => ?_⟩
  · rw [← digits, Fintype.sum_prod_type, Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [exponent, sum_range_one, le_rfl, ite_true, Counters.single, ← mul_sum, digit,
      zpow_sub₀ (two_ne_zero (α := ℝ)), zpow_natCast]
    push_cast
    field_simp
  · obtain rfl := Nat.lt_one_iff.1 hr
    refine ⟨∑ j : Fin n, φ (.single j.1 0 0) * D j, ?_⟩
    rw [unfolded, Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    have same (s : O) : φ (.single j.1 (j.1 - P) (weight s)) = φ (.single j.1 0 0) :=
      known _ _ (by simp) (by simp [Counters.single])
    simp only [same, ← mul_sum, digit]
    push_cast
    field_simp
  · obtain rfl := Nat.lt_one_iff.1 hr
    have c0 : 0 ≤ c := by simpa using (abs_nonneg _).trans (bound 0)
    rw [unfolded]
    calc _ ≤ ∑ j, ∑ s, c * (2 ^ P)⁻¹ * ((2 : ℝ) ^ weight s * |(val j s : ℝ)|) := ?_
      _ ≤ c * (2 ^ P)⁻¹ * 2 ^ P := by simp only [← mul_sum]; gcongr
      _ = c * 1 := by field_simp
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_))
    have : |φ (.single j.1 (j.1 - P) (weight s))| ≤ c * 2 ^ weight s := bound _
    rw [abs_mul, abs_mul, abs_of_pos (a := (2 ^ P)⁻¹) (by positivity), ← mul_assoc, mul_right_comm c]
    gcongr

/-- Real coefficients can be taken modulo 1 and rounded to multiples of `2 ^ (-P)`. -/
theorem exists_dyadic (hG : ∀ ω, ∑ o, |(G o ω : ℝ)| ≤ B) (a : O → ℝ) :
    ∃ (b : O → ℤ) (z : Ω → ℤ), (∀ o, 0 ≤ b o ∧ b o ≤ 2 ^ P) ∧
      ∀ ω, |2 ^ P * (∑ o, a o * G o ω - z ω) - ∑ o, (b o * G o ω : ℝ)| ≤ B := by
  have fract (o : O) := Int.fract_nonneg (a o)
  refine ⟨fun o => ⌊2 ^ P * Int.fract (a o)⌋, fun ω => ∑ o, ⌊a o⌋ * G o ω, fun o => ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact Int.floor_nonneg.2 (mul_nonneg (by positivity) (fract o))
  · exact_mod_cast (Int.floor_le _).trans (mul_le_of_le_one_right (a := (2 : ℝ) ^ P) (by positivity)
      (Int.fract_lt_one (a o)).le)
  simp only [Int.cast_sum, Int.cast_mul, ← sum_sub_distrib, mul_sum, ← sub_mul, ← mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun o _ => ?_).trans (hG ω))
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((abs_of_nonneg (Int.fract_nonneg (2 ^ P * Int.fract (a o)))).trans_le (Int.fract_lt_one _).le)

/-- If all multiples of `T` are near the span, then `T` has binary digits that are near the span. -/
theorem exists_digits_near (P0 : 0 < P) (hT : ∀ ω, |T ω| ≤ 1) (hG : ∀ ω, ∑ o, |(G o ω : ℝ)| ≤ B)
    (near : ∀ r : ℝ, ∃ (a : O → ℝ) (z : Ω → ℤ), ∀ ω, |r * T ω - ∑ o, a o * G o ω - z ω| ≤ (2 ^ P)⁻¹) :
    ∃ (D : ℕ → Ω → ℤ) (b : ℕ → O → ℤ), (∀ ω, ∑ j ∈ range P, 2 ^ j * D j ω = T ω) ∧ (∀ j o, |b j o| ≤ 2 * 2 ^ P) ∧
      ∀ j ω, |((2 ^ P * D j ω - ∑ o, b j o * G o ω : ℤ) : ℝ)| ≤ 3 * (B + 1) := by
  have shifted (j : ℕ) : ∃ (b : O → ℤ) (Z : Ω → ℤ), (j = 0 → Z = T) ∧ (j = P → Z = 0) ∧ (∀ o, 0 ≤ b o ∧ b o ≤ 2 ^ P) ∧
      ∀ ω, |2 ^ P * ((2 ^ j)⁻¹ * T ω - Z ω) - ∑ o, (b o * G o ω : ℝ)| ≤ B + 1 := by
    obtain rfl | first := eq_or_ne j 0
    · exact ⟨0, T, fun _ => rfl, fun _ => by omega, by simp, fun ω => by simp; positivity⟩
    obtain rfl | last := eq_or_ne j P
    · refine ⟨0, 0, fun _ => by omega, fun _ => rfl, by simp, fun ω => le_add_of_nonneg_of_le B.cast_nonneg ?_⟩
      simpa using (mod_cast hT ω : |(T ω : ℝ)| ≤ 1)
    obtain ⟨a, z, near⟩ := near (2 ^ j)⁻¹
    obtain ⟨b, z', range, rounded⟩ := exists_dyadic (P := P) hG a
    refine ⟨b, fun ω => z ω + z' ω, fun _ => by omega, fun _ => by omega, range, fun ω => ?_⟩
    have error : |2 ^ P * ((2 ^ j)⁻¹ * T ω - ∑ o, a o * G o ω - z ω)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (a := 2 ^ P) (by positivity), ← le_inv_mul_iff₀ (by positivity), mul_one]
      exact near ω
    exact le_of_eq_of_le (congrArg _ (by push_cast; ring)) ((abs_add_le ..).trans (add_le_add (rounded ω) error))
  choose b Z first last range near using shifted
  refine ⟨fun j ω => Z j ω - 2 * Z (j + 1) ω, fun j o => 2 * b (j + 1) o - b j o, fun ω => ?_,
    fun j o => abs_le.2 (by have := range j o; have := range (j + 1) o; dsimp only; omega), fun j ω => ?_⟩
  · simp only [mul_sub, ← mul_assoc, ← pow_succ]
    rw [sum_range_sub' fun j => 2 ^ j * Z j ω, first 0 rfl, last P rfl]
    simp
  · have here := abs_le.1 (near j ω)
    have next := abs_le.1 (near (j + 1) ω)
    rw [pow_succ, mul_inv] at next
    push_cast
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    exact abs_le.2 ⟨by linarith only [here.2, next.1], by linarith only [here.1, next.2]⟩

/-- **Being near a span gives an expansion with one round.** The precision `w + w'` is divided between the multiples of
the spanning functions, which have weight `-w`, and the remainders, which have weight `w'`. -/
theorem Near.expandsInto {c w w' H : ℕ} {Q} (h : Near (2 ^ (w + w'))⁻¹ T c Q) (w0 : 0 < w) (hT : ∀ ω, |T ω| ≤ 1)
    (hG : ∀ G, Q G → ∀ ω, |G ω| ≤ 2 ^ H) (room : (w + w') * (5 * (c * 2 ^ H) + 3) ≤ 2 ^ w) :
    ExpandsInto 1 T 1 ((w + w') * (c + 1)) fun κ F => κ.Bounded (w + w') ∧
      (κ 0 .weight = w' ∨ κ 0 .weight = -w ∧ ∃ G b, Q G ∧ F = fun ω => b * G ω) := by
  obtain ⟨O, _, G, card, q, near⟩ := h
  have total (ω : Ω) : ∑ o, |(G o ω : ℝ)| ≤ (c * 2 ^ H : ℕ) := by
    refine (sum_le_sum fun o _ => (mod_cast hG _ (q o) ω : |(G o ω : ℝ)| ≤ 2 ^ H)).trans ?_
    simpa using card
  generalize c * 2 ^ H = B at total room
  obtain ⟨D, b, digits, coefficient, remainder⟩ := exists_digits_near (by omega) hT total near
  let weight (s : Option O) : ℤ := s.elim w' fun _ => -w
  let val (ω : Ω) (j : Fin (w + w')) (s : Option O) : ℤ :=
    s.elim (2 ^ (w + w') * D j ω - ∑ o, b j o * G o ω) fun o => b j o * G o ω
  refine ⟨Fin (w + w') × Option O, inferInstance, _, fun p ω => val ω p.1 p.2,
    by simpa using Nat.mul_le_mul_left _ (Nat.succ_le_succ card),
    fun ω => .one_round (P := w + w') (D := (D · ω)) weight ((Finset.sum_range _).symm.trans (digits ω))
      (fun j => by simp [Fintype.sum_option, val]) ?_, ?_⟩
  · have each (j : Fin (w + w')) : ∑ s, (2 : ℝ) ^ weight s * |(val ω j s : ℝ)| ≤ 2 ^ w' * (5 * B + 3) := by
      have multiple (o : O) : (2 : ℝ) ^ weight (some o) * |(val ω j (some o) : ℝ)| ≤ 2 * 2 ^ w' * |(G o ω : ℝ)| := by
        have : |(b j o : ℝ)| ≤ 2 * 2 ^ (w + w') := mod_cast coefficient j o
        simp only [weight, val, Option.elim, zpow_neg, zpow_natCast, Int.cast_mul, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ (by positivity)).2 (this.trans_eq (by ring))) (abs_nonneg _)
      calc _ ≤ (2 : ℝ) ^ w' * (3 * (B + 1)) + 2 * 2 ^ w' * ∑ o, |(G o ω : ℝ)| := by
            rw [Fintype.sum_option, mul_sum]
            exact add_le_add (mul_le_mul (zpow_natCast 2 w').le (remainder j ω) (abs_nonneg _) (by positivity))
              (sum_le_sum fun o _ => multiple o)
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (total ω) (by positivity : (0 : ℝ) ≤ 2 ^ w')]
    refine (sum_le_sum fun j _ => each j).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (mod_cast room) (by positivity)
  · rintro ⟨j, s⟩
    refine ⟨fun r k => abs_le.2 ?_, ?_⟩
    · cases k <;> cases s <;> simp only [Counters.single, weight, Option.elim] <;> omega
    · obtain _ | o := s
      exacts [.inl rfl, .inr ⟨rfl, _, _, q o, rfl⟩]

end ThresholdCircuits
