import ParityThreshold.Threshold
import Shared.Probability.Concentration.Hoeffding
import Shared.LinearAlgebra.Numerical

/-!
# The counting circuit (Section 4)

A layer of `q - 1` gates finds the leading digit of a weighted sum in base `q`. Subtracting that digit leaves another weighted
sum, of the inputs and the new gates, with the same parity and one digit fewer.
-/

noncomputable section

namespace ParityThreshold

open Finset Complexity

theorem smallWeights.threshold {W : ℕ} (g : Gate) (h : smallWeights W g) : GateSet.threshold g :=
  let ⟨k, w, θ, _, eq⟩ := h
  ⟨k, w, θ, eq⟩

/-- One gate tests a sum with small integer weights. -/
theorem inSizeDepth_smallWeights {ι : Type} [Fintype ι] {W : ℕ} {w : ι → ℤ} (small : ∑ i, |w i| ≤ W) (c : ℝ) :
    InSizeDepth (smallWeights W) (fun x => decide (c ≤ weightedSum (w ·) x)) 1 1 := by
  let e := (Fintype.equivFin ι).symm
  refine ((InSizeDepth.gate (g := .threshold (fun i => w (e i)) ⌈c⌉)
    ⟨_, _, _, (e.sum_comp fun i => |w i|).trans_le small, rfl⟩).rename e).congr fun x => decide_eq_decide.2 ?_
  rw [List.sum_ofFn, e.sum_comp fun i => if x i then w i else 0, Int.ceil_le, weightedSum]
  push_cast
  rfl

section
variable {ι : Type} [Fintype ι] (q b : ℕ) (w : ι → ℝ) (c : ℝ)

/-- The input bits, followed by the tests whether the weighted sum exceeds `c` by at least `b`, `2 b`, …, `(q - 1) b`. -/
def withTests (x : ι → Bool) : ι ⊕ Fin (q - 1) → Bool :=
  Sum.elim x fun t => decide (c + ((t + 1) * b : ℕ) ≤ weightedSum w x)

/-- The tests are one layer of `q - 1` gates. -/
theorem withTests_layer {W : ℕ} {w : ι → ℤ} (small : ∑ i, |w i| ≤ W) :
    MapInSizeDepth (smallWeights W) (withTests q b (w ·) c) (q - 1) 1 :=
  ((MapInSizeDepth.wiring (s := 0) Sum.inl).sumElim (.pi fun _ => inSizeDepth_smallWeights small _)).mono (by simp) le_rfl

variable {q b w c}

/-- The number of tests that succeed is the leading digit `s / b`. -/
theorem weightedSum_withTests {x : ι → Bool} {s : ℕ} (sum : weightedSum w x = c + s) (lt : s < b * q) (w' : ι → ℤ)
    (F : ℕ → ℤ) : weightedSum (fun i => (Sum.elim w' (fun t : Fin (q - 1) => F t) i : ℤ)) (withTests q b w c x) =
      weightedSum (w' ·) x + ∑ t ∈ range (s / b), (F t : ℝ) := by
  have digit : s / b < q := Nat.div_lt_of_lt_mul lt
  have test (t : ℕ) : decide (c + ((t + 1) * b : ℕ) ≤ weightedSum w x) = true ↔ t < s / b := by
    rw [decide_eq_true_iff, sum, add_le_add_iff_left, Nat.cast_le]
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_lt_mul_right lt)).symm
  have succeed : range (s / b) = {t ∈ range (q - 1) | t < s / b} := by ext t; simp only [mem_filter, mem_range]; omega
  rw [weightedSum, Fintype.sum_sum_type, succeed, sum_filter, sum_range]
  exact congrArg₂ _ rfl (sum_congr rfl fun t _ => if_congr (test t) rfl rfl)

end

/-- With `e` layers of `q - 1` gates and an output gate, we find the parity of any weighted sum that has `e` digits. -/
theorem digit_by_digit {q e W : ℕ} (even : Even q) (he : 1 ≤ e) {ι : Type} [Fintype ι] (w : ι → ℤ) (c : ℝ)
    (small : ∑ i, |w i| + q ^ e ≤ W) : ∃ f, InSizeDepth (smallWeights W) f (e * (q - 1) + 1) (e + 1) ∧
      ∀ x (s : ℕ), weightedSum (w ·) x = c + s → s < q ^ e → f x = decide (Odd s) := by
  induction e, he using Nat.le_induction generalizing ι with
  | base =>
    -- The parity of the last digit is the alternating sum of its tests.
    have tests := withTests_layer q 1 c ((le_add_of_nonneg_right (by positivity)).trans small)
    have last : ∑ i, |Sum.elim (0 : ι → ℤ) (fun t : Fin (q - 1) => (-1) ^ t.val) i| ≤ W := by
      have : 0 ≤ ∑ i, |w i| := by positivity
      rw [pow_one] at small
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, abs_zero, sum_const_zero, abs_pow, abs_neg,
        abs_one, one_pow, sum_const, card_fin, nsmul_eq_mul]
      omega
    refine ⟨_, ((inSizeDepth_smallWeights last 1).comp tests).mono (by omega) le_rfl,
      fun x s sum lt => decide_eq_decide.2 ?_⟩
    rw [weightedSum_withTests sum (by simpa using lt) 0 ((-1) ^ ·), Nat.div_one]
    push_cast
    rw [neg_one_geom_sum, ← Nat.not_even_iff_odd]
    split_ifs with h <;> simp [weightedSum, h]
  | succ e he ih =>
    -- Subtract the leading digit, which is worth an even number.
    have next : ∑ i, |Sum.elim w (fun _ : Fin (q - 1) => -(q ^ e : ℕ)) i| + q ^ e ≤ W := by
      have : (q - 1) * q ^ e + q ^ e ≤ q ^ (e + 1) := by
        cases q with
        | zero => simp [Nat.zero_pow he]
        | succ q => exact le_of_eq (by rw [Nat.add_sub_cancel]; ring)
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, abs_neg, Nat.abs_cast, sum_const, card_fin, nsmul_eq_mul]
      zify at this ⊢
      linarith
    obtain ⟨f, circuit, correct⟩ := ih _ next
    have tests := withTests_layer q (q ^ e) c ((le_add_of_nonneg_right (by positivity)).trans small)
    refine ⟨_, (circuit.comp tests).mono (le_of_eq (by ring)) (by omega), fun x s sum lt => ?_⟩
    rw [pow_succ] at lt
    refine (correct _ (s % q ^ e) ?_ (Nat.mod_lt _ (Nat.pos_of_lt_mul_right lt))).trans (decide_eq_decide.2 ?_)
    · have split : ((q ^ e : ℕ) * (s / q ^ e : ℕ) + (s % q ^ e : ℕ) : ℝ) = s := by exact_mod_cast Nat.div_add_mod s (q ^ e)
      rw [weightedSum_withTests sum lt w fun _ => -(q ^ e : ℕ), sum_const, card_range, nsmul_eq_mul, Int.cast_neg,
        Int.cast_natCast]
      linarith
    · rw [Nat.odd_iff, Nat.odd_iff, Nat.mod_mod_of_dvd s (dvd_pow even.two_dvd (by omega))]

/-- The counting circuit can search any range of `q ^ (d - 1)` counts that starts at an even number. -/
theorem counting_from (n a : ℕ) {d q : ℕ} (hd : 2 ≤ d) (even : Even q) :
    ∃ f, InSizeDepth (smallWeights (n + q ^ (d - 1))) f ((d - 1) * (q - 1) + 1) d ∧
      ∀ x : Fin n → Bool, 2 * a ≤ #{i | x i} → #{i | x i} < 2 * a + q ^ (d - 1) → f x = parity n x := by
  obtain ⟨f, circuit, correct⟩ :=
    digit_by_digit (e := d - 1) (W := n + q ^ (d - 1)) even (by omega) (fun _ : Fin n => 1) (2 * a : ℕ) (by simp)
  refine ⟨f, circuit.mono le_rfl (by omega), fun x above below => ?_⟩
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le above
  rw [correct x s (by rw [Int.cast_one, weightedSum_one, hs, Nat.cast_add]) (by omega), parity, parityOf, hs, decide_eq_decide]
  grind

/-- **The counting circuit.** -/
theorem counting_circuit : CountingCircuit := by
  intro n d q hd even digits
  obtain ⟨f, circuit, correct⟩ := counting_from n 0 hd even
  exact circuit.congr fun x => (correct x (Nat.zero_le _) (by have := card_finset_fin_le {i | x i}; omega)).symm

/-- To search a range of length `R`, take the least even base above `R ^ (1 / (d - 1))`. -/
theorem counting_in_range (n a : ℕ) {d : ℕ} {R : ℝ} (hd : 2 ≤ d) (hR : 1 ≤ R) :
    ∃ f s W, InSizeDepth (smallWeights W) f s d ∧ s ≤ 2 * d * R ^ (1 / (d - 1) : ℝ) ∧ W ≤ n + 3 ^ (d - 1) * R ∧
      ∀ x : Fin n → Bool, 2 * a ≤ #{i | x i} → #{i | x i} ≤ 2 * a + R → f x = parity n x := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.cast_succ, add_sub_cancel_right, one_div, Nat.add_sub_cancel]
  have root := Real.rpow_inv_natCast_pow (n := e) (zero_le_one.trans hR) (by omega)
  have one_le := Real.one_le_rpow (z := (e : ℝ)⁻¹) hR (by positivity)
  generalize R ^ (e : ℝ)⁻¹ = ρ at *
  obtain ⟨q, even, above, below⟩ : ∃ q : ℕ, Even q ∧ ρ < q ∧ (q - 1 : ℕ) ≤ ρ + 1 := by
    refine ⟨2 * ⌊ρ / 2⌋₊ + 1 + 1, ⟨⌊ρ / 2⌋₊ + 1, by omega⟩, ?_, ?_⟩
    · push_cast; linarith [Nat.lt_floor_add_one (ρ / 2)]
    · rw [Nat.add_sub_cancel]; push_cast; linarith [Nat.floor_le (a := ρ / 2) (by linarith)]
  obtain ⟨f, circuit, correct⟩ := counting_from n a hd even
  rw [Nat.add_sub_cancel] at circuit correct
  refine ⟨f, _, _, circuit, ?_, ?_, fun x low high => correct x low ?_⟩
  · rw [Nat.cast_succ, Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (q - 1 : ℕ) ≤ 2 * ρ) e.cast_nonneg]
  · have base : (q : ℝ) ≤ (q - 1 : ℕ) + 1 := by exact_mod_cast (by omega : q ≤ q - 1 + 1)
    rw [Nat.cast_add, Nat.cast_pow, ← root, ← mul_pow]
    exact add_le_add_right (pow_le_pow_left₀ q.cast_nonneg (by linarith) e) _
  · have : R < q ^ e := root ▸ pow_lt_pow_left₀ above (by linarith) (by omega)
    exact_mod_cast (by linarith : (#{i | x i} : ℝ) < 2 * a + q ^ e)

/-- On 99% of the inputs, the count is within `2 √n` of `n / 2`. -/
theorem count_concentrated {n : ℕ} (hn : 1 ≤ n) :
    99 / 100 ≤ (unif (Fin n → Bool)).pr fun x => |(#{i | x i} : ℝ) - n / 2| < 2 * √n := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hoeffding := Law.hoeffding_abs (fun _ : Fin n => unif Bool) univ (fun _ b => if b then 1 else 0) (l := fun _ => 0)
    (u := fun _ => 1) (t := 2 * √n) (fun _ _ b _ => by cases b <;> simp) (by positivity)
  have count (x : Fin n → Bool) : (∑ i, if x i then 1 else 0 : ℝ) = #{i | x i} := weightedSum_one x
  have mean : (∑ _i : Fin n, (unif Bool).ex fun b => if b then 1 else 0) = n / 2 := by simp [ex_unif_bool, div_eq_mul_inv]
  have exponent : 2 * (2 * √n) ^ 2 / ∑ _i : Fin n, (1 - 0 : ℝ) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt pos.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  simp only [count, mean, exponent, ← unif_pi] at hoeffding
  have tail : 2 * Real.exp (-8) ≤ 1 / 100 := by numerical
  simp only [← not_le, Law.pr_not]
  linarith

/-- **A circuit that may err on 1% of the inputs saves a square root.** It searches only the likely counts. -/
theorem most_inputs_need_fewer_gates : MostInputsNeedFewerGates := by
  intro d hd
  refine ⟨2 * d * 6 ^ (1 / (d - 1) : ℝ), fun n hn => ?_⟩
  have root : 1 ≤ √n := Real.one_le_sqrt.2 (mod_cast hn)
  obtain ⟨f, s, W, circuit, size, -, correct⟩ := counting_in_range n ⌊n / 4 - √n⌋₊ (R := 6 * √n) hd (by linarith)
  refine ⟨f, s, circuit.mono_gates smallWeights.threshold, size.trans_eq ?_,
    (count_concentrated hn).trans (Law.pr_mono _ fun x near => ?_)⟩
  · rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul n.cast_nonneg,
      div_mul_div_comm, one_mul, ← mul_assoc]
  · obtain ⟨low, high⟩ := abs_lt.1 near
    refine correct x ?_ (by linarith [Nat.lt_floor_add_one (n / 4 - √n)])
    rcases le_total (n / 4 - √n) 0 with neg | nonneg
    · simp [Nat.floor_of_nonpos neg]
    · exact_mod_cast (by linarith [Nat.floor_le nonneg] : 2 * ⌊n / 4 - √n⌋₊ ≤ (#{i | x i} : ℝ))

end ParityThreshold
